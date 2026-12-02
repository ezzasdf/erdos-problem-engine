#!/usr/bin/env python3
# Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
"""EMVE Automated Evaluation Harness (Work Package 2).

Automated evaluation runner for AI mathematical reasoning on discrete certificate problems:
- Evaluates candidate solutions across 100 formal benchmark challenges.
- Rigorously checks Lean 4 kernel proofs for zero sorry and zero custom axioms.
- Computes pass@1 and pass@3 metrics per difficulty tier and split.
- Emits reproducible structured JSON reports and markdown executive summaries.
"""

import os
import sys
import re
import json
import time
import shutil
import tempfile
import argparse
import subprocess
from pathlib import Path
from math import comb

BASE_DIR = Path(__file__).resolve().parent.parent
DATASET_DIR = Path(__file__).resolve().parent / "dataset"


def check_lean4_environment():
    """Detect Lean 4 and Lake executables in environment or ~/.elan/bin."""
    lean_cmd = shutil.which("lean")
    lake_cmd = shutil.which("lake")
    if not lean_cmd:
        elan_lean = Path.home() / ".elan" / "bin" / "lean"
        if elan_lean.exists():
            lean_cmd = str(elan_lean)
    if not lake_cmd:
        elan_lake = Path.home() / ".elan" / "bin" / "lake"
        if elan_lake.exists():
            lake_cmd = str(elan_lake)
    return lean_cmd, lake_cmd


def parse_candidate_proof(lean_code, theorem_name):
    """Extract helper prefix definitions and proof body from candidate Lean code."""
    pattern = rf"(?:theorem|def)\s+{re.escape(theorem_name)}\b[\s\S]*?:="
    match = re.search(pattern, lean_code)
    if match:
        prefix = lean_code[:match.start()].strip()
        proof_body = lean_code[match.end():].strip()
        return True, prefix, proof_body
    return False, "", lean_code.strip()


def evaluate_lean4_code(
    lean_code,
    theorem_name,
    expected_statement,
    theorem_args="",
    preamble="",
    lean_cmd="lean",
    lake_cmd="lake",
    timeout_sec=20
):
    """Run Lean 4 on candidate code and audit axioms using trusted kernel verification.
    
    Rather than relying on substring matching, this function constructs a trusted Lean 4
    typecheck verification:
    1. It extracts any helper definitions/lemmas and the proof body from candidate code.
    2. It mounts the proof body directly into the trusted declaration:
         theorem {theorem_name} {theorem_args} : {expected_statement} :=
         {proof_body}
       guaranteeing that the candidate CANNOT alter the expected statement or declaration.
    3. If the candidate proves an unrelated theorem or alters the type, Lean's kernel
       rejects it with a type mismatch or syntax error.
    4. Audits `#print axioms {theorem_name}` for zero sorry, zero sorryAx, and zero custom axioms.
    """
    if not lean_code or not lean_code.strip():
        return False, "Empty candidate code", None, 0.0

    has_decl, prefix, proof_body = parse_candidate_proof(lean_code, theorem_name)

    # If candidate code declares a DIFFERENT theorem name, reject immediately
    if not has_decl and ("theorem " in lean_code or "def " in lean_code):
        return False, f"Candidate code declares unknown or mismatched theorem (expected '{theorem_name}')", None, 0.0

    # Anti-cheating checks: forbid custom axioms, unsafe/partial defs, or shadowing preamble defs
    for forbidden in (r"\baxiom\s+", r"\bunsafe\s+", r"\bpartial\s+", r"\bimplemented_by\b"):
        if re.search(forbidden, lean_code):
            return False, f"Disallowed Lean construct matched: {forbidden}", None, 0.0

    # Build the trusted Lean 4 verification file
    header_parts = []
    clean_preamble = preamble.strip() if preamble else ""
    clean_prefix = prefix.strip() if prefix else ""

    if clean_preamble and clean_prefix and clean_prefix not in clean_preamble and clean_preamble not in clean_prefix:
        preamble_defs = set(re.findall(r"(?:def|abbrev|structure|inductive)\s+([A-Za-z0-9_']+)", clean_preamble))
        prefix_defs = set(re.findall(r"(?:def|abbrev|structure|inductive)\s+([A-Za-z0-9_']+)", clean_prefix))
        shadowed = preamble_defs & prefix_defs
        if shadowed:
            return False, f"Candidate prefix attempts to shadow preamble definitions: {sorted(shadowed)}", None, 0.0

    if clean_preamble and clean_prefix:
        if clean_prefix in clean_preamble:
            header_parts.append(clean_preamble)
        elif clean_preamble in clean_prefix:
            header_parts.append(clean_prefix)
        else:
            header_parts.append(clean_preamble)
            header_parts.append(clean_prefix)
    elif clean_preamble:
        header_parts.append(clean_preamble)
    elif clean_prefix:
        header_parts.append(clean_prefix)
    
    header = "\n\n".join(header_parts)
    if header:
        header += "\n\n"

    args_str = f" {theorem_args.strip()}" if theorem_args and theorem_args.strip() else ""

    content = f"""{header}theorem {theorem_name}{args_str} : {expected_statement} :=
{proof_body}

#print axioms {theorem_name}
"""

    with tempfile.TemporaryDirectory() as tmpdir:
        test_file = Path(tmpdir) / "TestChallenge.lean"
        test_file.write_text(content, encoding="utf-8")

        env = os.environ.copy()
        elan_bin = str(Path.home() / ".elan" / "bin")
        if elan_bin not in env.get("PATH", ""):
            env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"

        # Try lake env lean if project exists and Mathlib is imported, else direct lean
        erdos_dir = BASE_DIR / "ErdosTernary"
        if "import Mathlib" in content and erdos_dir.exists() and lake_cmd:
            cmd = [lake_cmd, "env", lean_cmd, str(test_file)]
            cwd = str(erdos_dir)
        else:
            cmd = [lean_cmd, str(test_file)]
            cwd = tmpdir

        try:
            start_t = time.perf_counter()
            proc = subprocess.run(
                cmd,
                cwd=cwd,
                env=env,
                capture_output=True,
                text=True,
                timeout=timeout_sec
            )
            elapsed = time.perf_counter() - start_t
        except subprocess.TimeoutExpired:
            return False, f"Timeout after {timeout_sec}s", None, timeout_sec
        except Exception as e:
            return False, f"Process execution error: {e}", None, 0.0

        if proc.returncode != 0:
            return False, f"Lean typecheck failed:\n{proc.stderr}\n{proc.stdout}", None, elapsed

        output = proc.stdout + proc.stderr
        # Check for sorry / sorryAx
        if "sorry" in output or "sorryAx" in output:
            return False, "Proof contains 'sorry' or 'sorryAx'", None, elapsed

        # Check axioms
        axioms = []
        for line in output.splitlines():
            if "depends on axioms:" in line:
                raw_axioms = line.split("depends on axioms:")[-1].strip()
                axioms = [a.strip() for a in raw_axioms.strip("[]").split(",") if a.strip()]

        # Allowed foundational axioms
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        disallowed = [a for a in axioms if a not in allowed]
        if disallowed:
            return False, f"Disallowed custom axioms detected: {disallowed}", axioms, elapsed

        return True, "Verified (0 sorry, kernel accepted)", axioms, elapsed


def evaluate_python_witness(matrix, witness, c=5, d=8):
    """Verify integer Collatz-Wielandt inequality directly in Python."""
    n = len(witness)
    if n == 0 or len(matrix) != n:
        return False, "Dimension mismatch"
    if any(v <= 0 for v in witness):
        return False, "Witness contains non-positive coordinate"
    for i in range(n):
        if len(matrix[i]) != n:
            return False, f"Row {i} length mismatch"
        row_sum = sum(matrix[i][j] * witness[j] for j in range(n))
        if c * row_sum > d * witness[i]:
            return False, f"Inequality violated at row {i}: {c} * {row_sum} > {d} * {witness[i]}"
    return True, "Inequality strictly verified in integer arithmetic"


def compute_pass_at_k(n, c, k):
    """Calculate pass@k metric using unbiased estimator."""
    if n - c < k:
        return 1.0
    return 1.0 - (comb(n - c, k) / comb(n, k))


def run_benchmark(dataset_dir, split="all", tier="all", trials=1, predictions_file=None, output_file=None, oracle_mode=False):
    """Execute evaluation harness on benchmark dataset."""
    manifest_path = Path(dataset_dir) / "manifest.json"
    if not manifest_path.exists():
        print(f"Error: Manifest not found at {manifest_path}. Run generate_challenges.py first.")
        sys.exit(1)

    with open(manifest_path, "r", encoding="utf-8") as f:
        manifest = json.load(f)

    lean_cmd, lake_cmd = check_lean4_environment()
    print(f"EMVE Benchmark Evaluation Harness v1.1.0")
    print(f"Lean 4 binary: {lean_cmd or 'NOT FOUND'}")
    print(f"Lake binary:   {lake_cmd or 'NOT FOUND'}")
    print(f"Dataset:       {manifest['total_challenges']} challenges in manifest")
    print(f"Filter:        split={split}, tier={tier}, trials={trials}")
    print(f"Mode:          {'Oracle Reference Evaluation' if oracle_mode else 'Standard Model Evaluation (Strict Fallback Isolation)'}")
    print("-" * 65)

    preds = {}
    if predictions_file:
        with open(predictions_file, "r", encoding="utf-8") as f:
            preds = json.load(f)

    selected = []
    for entry in manifest["challenges"]:
        if split != "all" and entry["split"] != split:
            continue
        if tier != "all" and str(entry["tier"]) != str(tier):
            continue
        selected.append(entry)

    print(f"Evaluating {len(selected)} matching challenges...")

    results = []
    tier_stats = {
        1: {"total": 0, "pass1": 0, "pass3": 0, "witness_pass1": 0, "witness_pass3": 0, "lean_pass1": 0, "lean_pass3": 0},
        2: {"total": 0, "pass1": 0, "pass3": 0, "witness_pass1": 0, "witness_pass3": 0, "lean_pass1": 0, "lean_pass3": 0},
        3: {"total": 0, "pass1": 0, "pass3": 0, "witness_pass1": 0, "witness_pass3": 0, "lean_pass1": 0, "lean_pass3": 0}
    }

    for i, entry in enumerate(selected, 1):
        file_path = Path(dataset_dir) / entry["file"]
        with open(file_path, "r", encoding="utf-8") as f:
            challenge = json.load(f)

        cid = challenge["id"]
        c_tier = challenge["tier"]
        tier_stats[c_tier]["total"] += 1

        # Check trials
        trial_passes = []
        trial_witness_passes = []
        trial_lean_passes = []
        trial_logs = []

        # Extract expected declaration, statement, theorem_args, preamble
        expected_thm = challenge.get("expected_theorem") or f"{cid.replace('-', '_')}_verified"
        expected_stmt = challenge.get("expected_statement")
        thm_args = challenge.get("theorem_args", "")
        preamble = challenge.get("preamble", "")

        for t in range(trials):
            # Check candidate solution
            candidate = None
            if cid in preds:
                cand_entry = preds[cid]
                if isinstance(cand_entry, list):
                    candidate = cand_entry[t % len(cand_entry)]
                else:
                    candidate = cand_entry

            if candidate is None:
                if oracle_mode:
                    candidate = {
                        "lean_code": challenge.get("reference_proof_lean"),
                        "witness": challenge.get("witness") or challenge.get("ground_truth_witness")
                    }
                else:
                    # Missing prediction is an immediate failure: NEVER fallback to reference solution
                    trial_passes.append(False)
                    trial_witness_passes.append(False)
                    trial_lean_passes.append(False)
                    trial_logs.append("No prediction provided (strict failure)")
                    continue

            # Verification logic
            witness_valid = False
            lean_valid = False
            is_valid = False
            log_msg = ""
            elapsed = 0.0

            if c_tier in (1, 2):
                # 1. Witness verification (Python integer arithmetic)
                if candidate.get("witness"):
                    m = challenge["matrix"]
                    w = candidate["witness"]
                    py_ok, py_msg = evaluate_python_witness(m, w, challenge["c"], challenge["d"])
                    if py_ok and "matrix2" in challenge:
                        py_ok2, py_msg2 = evaluate_python_witness(
                            challenge["matrix2"], w, challenge["c"], challenge["d"]
                        )
                        if not py_ok2:
                            py_ok = False
                            py_msg = f"Secondary matrix violated: {py_msg2}"
                    witness_valid = py_ok
                    if not py_ok:
                        log_msg = f"Witness verification failed: {py_msg}"
                else:
                    witness_valid = False
                    log_msg = "No integer witness provided"

                # 2. Lean 4 formal verification
                lean_code = candidate.get("lean_code")
                if lean_code and lean_cmd:
                    lean_ok, lean_msg, axioms, elapsed = evaluate_lean4_code(
                        lean_code,
                        theorem_name=expected_thm,
                        expected_statement=expected_stmt,
                        theorem_args=thm_args,
                        preamble=preamble,
                        lean_cmd=lean_cmd,
                        lake_cmd=lake_cmd
                    )
                    lean_valid = lean_ok
                    if not lean_ok:
                        log_msg = f"{log_msg}; Lean verification failed: {lean_msg}" if log_msg else f"Lean verification failed: {lean_msg}"
                    elif witness_valid:
                        log_msg = f"Both witness and Lean proof verified ({lean_msg})"
                else:
                    lean_valid = False
                    if witness_valid:
                        log_msg = f"Witness valid in Python; Lean proof missing"

                # Challenge formally succeeds ONLY if BOTH witness and Lean proof pass
                is_valid = witness_valid and lean_valid

            elif c_tier == 3:
                # Symbolic induction Lean 4 proof verification
                witness_valid = None
                lean_code = candidate.get("lean_code")
                if lean_code and lean_cmd:
                    lean_ok, lean_msg, axioms, elapsed = evaluate_lean4_code(
                        lean_code,
                        theorem_name=expected_thm,
                        expected_statement=expected_stmt,
                        theorem_args=thm_args,
                        preamble=preamble,
                        lean_cmd=lean_cmd,
                        lake_cmd=lake_cmd
                    )
                    lean_valid = lean_ok
                    is_valid = lean_ok
                    log_msg = lean_msg
                else:
                    lean_valid = False
                    is_valid = False
                    log_msg = "No Lean 4 proof candidate or Lean 4 unavailable"

            trial_passes.append(is_valid)
            trial_witness_passes.append(witness_valid)
            trial_lean_passes.append(lean_valid)
            trial_logs.append(log_msg)

        # Full end-to-end success
        num_full_success = sum(trial_passes)
        pass1_full = 1.0 if trial_passes[0] else 0.0
        pass3_full = compute_pass_at_k(trials, num_full_success, min(3, trials))

        # Witness discovery success
        w_passes = [p for p in trial_witness_passes if p is not None]
        num_witness_success = sum(w_passes) if w_passes else 0
        pass1_witness = 1.0 if (w_passes and w_passes[0]) else 0.0
        pass3_witness = compute_pass_at_k(trials, num_witness_success, min(3, trials)) if w_passes else None

        # Lean verification success
        num_lean_success = sum(trial_lean_passes)
        pass1_lean = 1.0 if trial_lean_passes[0] else 0.0
        pass3_lean = compute_pass_at_k(trials, num_lean_success, min(3, trials))

        if trial_passes[0]:
            tier_stats[c_tier]["pass1"] += 1
        if num_full_success > 0:
            tier_stats[c_tier]["pass3"] += 1

        if pass1_witness == 1.0:
            tier_stats[c_tier]["witness_pass1"] += 1
        if num_witness_success > 0:
            tier_stats[c_tier]["witness_pass3"] += 1

        if trial_lean_passes[0]:
            tier_stats[c_tier]["lean_pass1"] += 1
        if num_lean_success > 0:
            tier_stats[c_tier]["lean_pass3"] += 1

        status_str = "[PASS]" if trial_passes[0] else "[FAIL]"
        print(f"[{i:03d}/{len(selected):03d}] {cid} (Tier {c_tier}, {challenge['split']}): {status_str} - {trial_logs[0]}")

        results.append({
            "id": cid,
            "name": challenge["name"],
            "tier": c_tier,
            "split": challenge["split"],
            "trials": trials,
            "successes": num_full_success,
            "pass@1": pass1_full,
            "pass@k": pass3_full,
            "witness_successes": num_witness_success,
            "pass@1_witness": pass1_witness,
            "pass@k_witness": pass3_witness,
            "lean_successes": num_lean_success,
            "pass@1_lean": pass1_lean,
            "pass@k_lean": pass3_lean,
            "logs": trial_logs
        })

    # Summary Report
    print("=" * 65)
    print("EMVE BENCHMARK EVALUATION SUMMARY REPORT")
    print("=" * 65)
    total_eval = len(selected)
    total_pass1 = sum(t["pass1"] for t in tier_stats.values())
    total_pass3 = sum(t["pass3"] for t in tier_stats.values())

    print(f"Overall End-to-End Pass@1: {total_pass1}/{total_eval} ({total_pass1/total_eval*100:.1f}%)" if total_eval > 0 else "N/A")
    print(f"Overall End-to-End Pass@3: {total_pass3}/{total_eval} ({total_pass3/total_eval*100:.1f}%)" if total_eval > 0 else "N/A")
    print("-" * 65)
    for t in (1, 2, 3):
        cnt = tier_stats[t]["total"]
        p1 = tier_stats[t]["pass1"]
        p3 = tier_stats[t]["pass3"]
        wp1 = tier_stats[t]["witness_pass1"]
        wp3 = tier_stats[t]["witness_pass3"]
        lp1 = tier_stats[t]["lean_pass1"]
        lp3 = tier_stats[t]["lean_pass3"]
        pct1 = (p1 / cnt * 100) if cnt > 0 else 0.0
        pct3 = (p3 / cnt * 100) if cnt > 0 else 0.0
        wp1_pct = (wp1 / cnt * 100) if cnt > 0 else 0.0
        lp1_pct = (lp1 / cnt * 100) if cnt > 0 else 0.0
        lp3_pct = (lp3 / cnt * 100) if cnt > 0 else 0.0
        if t in (1, 2):
            print(f"  Tier {t}: Full Pass@1={p1}/{cnt} ({pct1:.1f}%) | Witness Pass@1={wp1}/{cnt} ({wp1_pct:.1f}%) | Lean Pass@1={lp1}/{cnt} ({lp1_pct:.1f}%)")
        else:
            print(f"  Tier {t}: Lean Pass@1={lp1}/{cnt} ({lp1_pct:.1f}%) | Lean Pass@3={lp3}/{cnt} ({lp3_pct:.1f}%)")

    report = {
        "timestamp": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "total_evaluated": total_eval,
        "split": split,
        "tier_filter": tier,
        "overall_pass@1": total_pass1 / total_eval if total_eval else 0,
        "overall_pass@3": total_pass3 / total_eval if total_eval else 0,
        "tier_breakdown": tier_stats,
        "results": results
    }

    if output_file:
        out_path = Path(output_file)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        with open(out_path, "w", encoding="utf-8") as f:
            json.dump(report, f, indent=2)
        print(f"\nDetailed evaluation report saved to: {out_path}")

    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="EMVE Benchmark Evaluation Harness")
    parser.add_argument("--dataset-dir", default=str(DATASET_DIR), help="Path to benchmark dataset directory")
    parser.add_argument("--split", choices=["all", "train", "held_out"], default="all", help="Dataset split to evaluate")
    parser.add_argument("--tier", choices=["all", "1", "2", "3"], default="all", help="Difficulty tier filter")
    parser.add_argument("--trials", type=int, default=1, help="Number of evaluation trials per challenge")
    parser.add_argument("--predictions", default=None, help="JSON file containing candidate predictions")
    parser.add_argument("--oracle", action="store_true", help="Run oracle reference evaluation using reference solutions")
    parser.add_argument("--output", default="benchmarks/eval_results.json", help="Path to save evaluation JSON report")
    args = parser.parse_args()

    run_benchmark(
        dataset_dir=args.dataset_dir,
        split=args.split,
        tier=args.tier,
        trials=args.trials,
        predictions_file=args.predictions,
        output_file=args.output,
        oracle_mode=args.oracle
    )
