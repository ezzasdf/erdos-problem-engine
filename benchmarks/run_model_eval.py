#!/usr/bin/env python3
# Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
"""EMVE Multi-Model API & Open-Prover Evaluation Runner (Work Package 2).

Supports reproducible evaluation across:
1. Open-weights formal theorem provers via any OpenAI-compatible endpoint (vLLM, Ollama, HF TGI).
2. Frontier reasoning APIs (OpenAI-compatible / Anthropic / Gemini) via environment API keys.
3. Offline dry-run mode (`--provider dry-run`) for zero-cost pipeline testing on the train split.

Logs full reproducibility metadata:
- Exact model snapshot ID, provider, evaluation date (UTC), prompt template SHA-256
- Decoding parameters (temperature, top_p, max_tokens, trials)
- Per-trial token usage, latency, raw model outputs, extracted Lean 4 proofs, and kernel results
"""

import os
import re
import sys
import json
import time
import hashlib
import argparse
import urllib.request
import urllib.error
from datetime import datetime, timezone
from pathlib import Path

BENCHMARKS_DIR = Path(__file__).resolve().parent
sys.path.insert(0, str(BENCHMARKS_DIR))

from eval_harness import run_benchmark

DATASET_DIR = BENCHMARKS_DIR / "dataset"
TRACES_DIR = BENCHMARKS_DIR / "traces"

SYSTEM_PROMPT = (
    "You are an expert Lean 4 formal mathematics prover. "
    "Return a complete, self-contained Lean 4 proof with zero `sorry` and zero custom axioms. "
    "Wrap your Lean 4 code in a single ```lean ... ``` fenced block. "
    "For Tier 1 and Tier 2 challenges, also include the witness vector on a line starting with `WITNESS: [...]`."
)


def build_user_prompt(challenge):
    """Construct deterministic user prompt from a benchmark challenge JSON."""
    parts = [
        f"Challenge ID: {challenge['id']}",
        f"Tier: {challenge['tier']} ({challenge['tier_name']})",
        f"Task: {challenge['prompt']}",
        f"Required theorem name: `{challenge['expected_theorem']}`",
    ]
    if challenge.get("theorem_args"):
        parts.append(f"Required theorem binders: `{challenge['theorem_args']}`")
    parts.append(f"Required theorem statement: `{challenge['expected_statement']}`")
    if challenge.get("preamble"):
        parts.append(f"Provided preamble definitions:\n```lean\n{challenge['preamble']}\n```")
    if "matrix" in challenge:
        parts.append(f"matrix = {challenge['matrix']}")
    if "matrix2" in challenge:
        parts.append(f"matrix2 = {challenge['matrix2']}")
    if "witness" in challenge:
        parts.append(f"witness = {challenge['witness']}")
    return "\n\n".join(parts)


def extract_lean_and_witness(raw_text):
    """Extract fenced Lean 4 code block and optional WITNESS vector from model output."""
    lean_code = None
    m = re.search(r"```(?:lean4?|lean)\s*\n([\s\S]*?)```", raw_text, re.IGNORECASE)
    if m:
        lean_code = m.group(1).strip()
    else:
        m2 = re.search(r"```\s*\n([\s\S]*?)```", raw_text)
        if m2:
            lean_code = m2.group(1).strip()

    witness = None
    wm = re.search(r"WITNESS:\s*(\[[0-9,\s]+\])", raw_text)
    if wm:
        try:
            witness = json.loads(wm.group(1))
        except Exception:
            witness = None
    elif lean_code:
        wm2 = re.search(r"def\s+witness\s*:\s*List\s+Nat\s*:=\s*(\[[0-9,\s]+\])", lean_code)
        if wm2:
            try:
                witness = json.loads(wm2.group(1))
            except Exception:
                witness = None

    return lean_code, witness


def call_openai_compatible(base_url, api_key, model, system_prompt, user_prompt, temperature, top_p, max_tokens, timeout=120):
    """Call an OpenAI-compatible /chat/completions endpoint using stdlib urllib."""
    url = base_url.rstrip("/") + "/chat/completions"
    payload = {
        "model": model,
        "messages": [
            {"role": "system", "content": system_prompt},
            {"role": "user", "content": user_prompt},
        ],
        "temperature": temperature,
        "top_p": top_p,
        "max_tokens": max_tokens,
    }
    headers = {
        "Content-Type": "application/json",
        "Authorization": f"Bearer {api_key}",
    }
    req = urllib.request.Request(url, data=json.dumps(payload).encode("utf-8"), headers=headers, method="POST")
    t0 = time.perf_counter()
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        data = json.loads(resp.read().decode("utf-8"))
    elapsed = time.perf_counter() - t0
    content = data["choices"][0]["message"]["content"]
    usage = data.get("usage", {})
    snapshot = data.get("model", model)
    return content, usage, snapshot, elapsed


def main():
    parser = argparse.ArgumentParser(description="EMVE Multi-Model Evaluation Runner (WP2)")
    parser.add_argument("--provider", choices=["openai-compatible", "dry-run"], default="dry-run")
    parser.add_argument("--base-url", default=os.environ.get("EMVE_API_BASE_URL", "https://api.openai.com/v1"))
    parser.add_argument("--api-key-env", default="OPENAI_API_KEY")
    parser.add_argument("--model", default="dry-run-stub")
    parser.add_argument("--split", choices=["train", "held_out", "all"], default="train")
    parser.add_argument("--tier", choices=["1", "2", "3", "all"], default="all")
    parser.add_argument("--limit", type=int, default=0, help="Max challenges (0 = all matching)")
    parser.add_argument("--trials", type=int, default=3)
    parser.add_argument("--temperature", type=float, default=0.2)
    parser.add_argument("--top-p", type=float, default=0.95)
    parser.add_argument("--max-tokens", type=int, default=2048)
    parser.add_argument("--output-prefix", default=None)
    args = parser.parse_args()

    manifest = json.loads((DATASET_DIR / "manifest.json").read_text(encoding="utf-8"))
    selected = [
        e for e in manifest["challenges"]
        if (args.split == "all" or e["split"] == args.split)
        and (args.tier == "all" or str(e["tier"]) == args.tier)
    ]
    if args.limit > 0:
        selected = selected[:args.limit]

    api_key = os.environ.get(args.api_key_env, "")
    if args.provider == "openai-compatible" and not api_key:
        print(f"Error: environment variable {args.api_key_env} is not set.", file=sys.stderr)
        sys.exit(1)

    TRACES_DIR.mkdir(parents=True, exist_ok=True)
    ts = datetime.now(timezone.utc).strftime("%Y%m%dT%H%M%SZ")
    safe_model = re.sub(r"[^A-Za-z0-9._-]+", "_", args.model)
    prefix = args.output_prefix or f"{safe_model}_{args.split}_{ts}"

    prompt_hash = hashlib.sha256(SYSTEM_PROMPT.encode("utf-8")).hexdigest()[:16]
    predictions = {}
    traces = []
    observed_snapshot = args.model
    total_prompt_tokens = 0
    total_completion_tokens = 0

    for entry in selected:
        challenge = json.loads((DATASET_DIR / entry["file"]).read_text(encoding="utf-8"))
        cid = challenge["id"]
        user_prompt = build_user_prompt(challenge)
        cand_trials = []

        for t in range(args.trials):
            if args.provider == "dry-run":
                raw = f"```lean\ntheorem {challenge['expected_theorem']} {challenge.get('theorem_args', '')} : {challenge['expected_statement']} := by\n  sorry\n```"
                usage, snapshot, elapsed = {"prompt_tokens": 0, "completion_tokens": 0}, "dry-run-stub", 0.0
            else:
                raw, usage, snapshot, elapsed = call_openai_compatible(
                    args.base_url, api_key, args.model, SYSTEM_PROMPT, user_prompt,
                    args.temperature, args.top_p, args.max_tokens
                )
            observed_snapshot = snapshot
            total_prompt_tokens += int(usage.get("prompt_tokens", 0))
            total_completion_tokens += int(usage.get("completion_tokens", 0))
            lean_code, witness = extract_lean_and_witness(raw)
            cand_trials.append({"lean_code": lean_code, "witness": witness})
            traces.append({
                "id": cid,
                "tier": challenge["tier"],
                "split": challenge["split"],
                "trial": t + 1,
                "model_snapshot": snapshot,
                "latency_sec": round(elapsed, 3),
                "usage": usage,
                "raw_response": raw,
                "extracted_witness": witness,
                "extracted_lean_code": lean_code,
            })
        predictions[cid] = cand_trials

    preds_path = TRACES_DIR / f"{prefix}_predictions.json"
    traces_path = TRACES_DIR / f"{prefix}_traces.json"
    eval_path = TRACES_DIR / f"{prefix}_eval.json"

    preds_path.write_text(json.dumps(predictions, indent=2), encoding="utf-8")
    run_meta = {
        "evaluated_at_utc": ts,
        "provider": args.provider,
        "requested_model": args.model,
        "observed_model_snapshot": observed_snapshot,
        "dataset_version": manifest.get("version"),
        "split": args.split,
        "tier": args.tier,
        "num_challenges": len(selected),
        "trials": args.trials,
        "decoding": {"temperature": args.temperature, "top_p": args.top_p, "max_tokens": args.max_tokens},
        "system_prompt_sha256_16": prompt_hash,
        "total_prompt_tokens": total_prompt_tokens,
        "total_completion_tokens": total_completion_tokens,
        "traces": traces,
    }
    traces_path.write_text(json.dumps(run_meta, indent=2), encoding="utf-8")

    # Run trusted Lean 4 kernel evaluation on the generated predictions
    run_benchmark(
        dataset_dir=DATASET_DIR,
        split=args.split,
        tier=args.tier,
        trials=args.trials,
        predictions_file=str(preds_path),
        output_file=str(eval_path),
        oracle_mode=False,
    )
    print(f"Saved traces to: {traces_path}")
    print(f"Saved kernel eval report to: {eval_path}")


if __name__ == "__main__":
    main()
