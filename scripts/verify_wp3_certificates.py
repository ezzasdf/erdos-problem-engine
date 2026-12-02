#!/usr/bin/env python3
"""Independent zero-dependency verifier for WP3 fractional Collatz-Wielandt certificates.

Constructs the fractional carry automaton (`ValidFractionalTransition`:
`u + c' = d + 3 * c`) from scratch for M = 4 (digits [1, 1]) and M = 7 (digits [1, 2]),
verifies the exact integer Collatz-Wielandt inequalities

    c * (A v)_s <= d * v_s    for all bounded states s

checked by `by decide` in `ErdosTernary/WP3_Automata/UnconditionalHausdorffBound.lean`,
and prints the resulting Hausdorff dimension upper bound log_3(d / c).

Note: This script verifies the finite integer certificate inequalities independently
in Python stdlib (no external packages). The Lean 4 kernel proof connecting these
certificates to `MeasureTheory.dimH (CantorMultiplierSet M) <= ENNReal.ofReal (log_3(5/3))`
is in `ErdosTernary/ErdosTernary/WP3_Automata/UnconditionalHausdorffBound.lean`.
"""

from __future__ import annotations

import itertools
import math
import sys
from fractions import Fraction
from typing import Dict, List, Tuple

State = Tuple[int, Tuple[int, ...]]


def raw_sum_bound(digits: List[int]) -> int:
    """Maximum convolution sum sum(digits) for binary inputs z_k in {0, 1}."""
    return sum(digits)


def carry_bound(digits: List[int]) -> int:
    """Upper bound on fractional carry: floor(sum(digits) / 2)."""
    return raw_sum_bound(digits) // 2


def all_bounded_states(digits: List[int]) -> List[State]:
    """Enumerate all bounded states (carry, buf) matching Lean's `allBoundedStates`."""
    u_star = carry_bound(digits)
    buf_len = len(digits) - 1
    buffers = list(itertools.product([0, 1], repeat=buf_len))
    return [(c, b) for c in range(u_star + 1) for b in buffers]


def valid_fractional_transition(
    digits: List[int], s: State, z: int, d: int, s_next: State
) -> bool:
    """Matches `ValidFractionalTransition` in CarryAutomaton.lean:
        u + c' = d + 3 * c,   buf' = buf.tail ++ [z],   z in {0,1}, d in {0,1}
    where u = dotProduct(digits, buf ++ [z]).
    """
    c, buf = s
    c_next, buf_next = s_next
    if z not in (0, 1) or d not in (0, 1):
        return False
    window = list(buf) + [z]
    if len(window) != len(digits):
        return False
    u = sum(m * x for m, x in zip(digits, window))
    shifted_buf = buf[1:] + (z,)
    return (u + c_next == d + 3 * c) and (buf_next == shifted_buf)


def build_fractional_transfer_matrix(
    digits: List[int], states: List[State]
) -> List[List[int]]:
    """Build the integer matrix A[i][j] = #{(z, d) in {0,1}^2 : valid(s_i, z, d, s_j)}."""
    n = len(states)
    mat = [[0] * n for _ in range(n)]
    for i, s in enumerate(states):
        for j, s_next in enumerate(states):
            count = 0
            for z in (0, 1):
                for d in (0, 1):
                    if valid_fractional_transition(digits, s, z, d, s_next):
                        count += 1
            mat[i][j] = count
    return mat


def verify_certificate(
    name: str,
    digits: List[int],
    c_denom: int,
    d_numer: int,
    witness: Dict[State, int],
) -> bool:
    """Verify positivity and integer Collatz-Wielandt inequality for every bounded state."""
    M_val = sum(dig * (3**k) for k, dig in enumerate(digits))
    states = all_bounded_states(digits)
    mat = build_fractional_transfer_matrix(digits, states)

    print(f"=== {name} (M = {M_val}, digits = {digits}) ===")
    print(f"Bounded states ({len(states)}): {states}")
    print("Fractional transfer matrix A:")
    for s, row in zip(states, mat):
        print(f"  {str(s):>10s} -> {row}")

    assert c_denom > 0 and d_numer > c_denom, "Certificate must satisfy 0 < c < d"
    v_vec = []
    for s in states:
        val = witness.get(s, 0)
        assert val >= 1, f"Witness non-positive at state {s}: {val}"
        v_vec.append(val)

    all_ok = True
    max_ratio = Fraction(0, 1)
    for i, s in enumerate(states):
        av_s = sum(mat[i][j] * v_vec[j] for j in range(len(states)))
        lhs = c_denom * av_s
        rhs = d_numer * v_vec[i]
        ratio = Fraction(av_s, v_vec[i])
        if ratio > max_ratio:
            max_ratio = ratio
        ok = lhs <= rhs
        all_ok = all_ok and ok
        status = "PASS" if ok else "FAIL"
        print(
            f"  state {s}: v={v_vec[i]:2d}, (Av)={av_s:3d} | "
            f"{c_denom}*(Av)={lhs:3d} <= {d_numer}*v={rhs:3d}  "
            f"(Av/v = {float(ratio):.6f}) [{status}]"
        )

    mu = d_numer / c_denom
    dim_upper = math.log(mu) / math.log(3.0)
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    dim_phi = math.log(phi) / math.log(3.0)
    print(f"  Max Collatz-Wielandt quotient max_s (Av)_s / v_s = {max_ratio} ({float(max_ratio):.6f})")
    print(f"  Certified upper bound: mu = {d_numer}/{c_denom} = {mu:.6f}  =>  dim_H <= log_3({d_numer}/{c_denom}) = {dim_upper:.8f}")
    print(f"  (Reference: Golden ratio phi = {phi:.8f} => log_3(phi) = {dim_phi:.8f}; upper bound only, no lower bound claimed.)")
    print()
    return all_ok


def main() -> int:
    certs = [
        (
            "multiplierFour (Golden Mean Shift)",
            [1, 1],
            3,
            5,
            {
                (0, (0,)): 55,
                (0, (1,)): 34,
                (1, (0,)): 1,
                (1, (1,)): 2,
            },
        ),
        (
            "multiplierSeven",
            [1, 2],
            3,
            5,
            {
                (0, (0,)): 3,
                (0, (1,)): 2,
                (1, (0,)): 2,
                (1, (1,)): 3,
            },
        ),
        (
            "multiplierNineteen (width 3, 8 states)",
            [1, 0, 2],
            17,
            25,
            {
                (0, (0, 0)): 68,
                (0, (0, 1)): 100,
                (0, (1, 0)): 47,
                (0, (1, 1)): 32,
                (1, (0, 0)): 32,
                (1, (0, 1)): 47,
                (1, (1, 0)): 100,
                (1, (1, 1)): 68,
            },
        ),
    ]

    ok = True
    for name, digits, c_denom, d_numer, witness in certs:
        ok = verify_certificate(name, digits, c_denom, d_numer, witness) and ok

    if not ok:
        print("ERROR: One or more WP3 integer certificates failed verification.", file=sys.stderr)
        return 1

    print("ALL WP3 INTEGER COLLATZ-WIELANDT CERTIFICATES VERIFIED (M=4, M=7, M=19).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
