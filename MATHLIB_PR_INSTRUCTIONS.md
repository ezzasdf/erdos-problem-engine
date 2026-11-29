# Upstream Mathlib4 PR Submission Guide

**Feature Branch:** [`feat/zmod-units-order-mod-two-pow`](https://github.com/ezzasdf/mathlib4/tree/feat/zmod-units-order-mod-two-pow)  
**Fork:** [`ezzasdf/mathlib4`](https://github.com/ezzasdf/mathlib4)  
**Upstream Target:** `leanprover-community/mathlib4:master`  
**PR Creation URL:** [Open Pull Request on GitHub](https://github.com/leanprover-community/mathlib4/compare/master...ezzasdf:mathlib4:feat/zmod-units-order-mod-two-pow)  
**Scheduled Submission Window:** **November 29, 2026 after 14:04 UTC (~16:04 local time)** (cooldown expiration).

---

## ⚠️ Critical Submission Policy Reminder

> **STRICT ZERO-AI TEXT POLICY:**  
> The Lean / Mathlib community strictly enforces human authorship on Zulip and GitHub PR threads.  
> **Do NOT use AI-generated text or copy-paste LLM responses into PR comments, issue descriptions, or Zulip chats.**  
> Always communicate in your own concise, direct, natural human words.

---

## 1. Suggested Pull Request Fields

### PR Title
```text
feat(Data/ZMod/Units): universal order bound and exponent for units mod 2^n
```

### PR Body (Type/Adapt in Your Own Natural Words)
```markdown
### Summary
This PR adds the universal order bound on the unit group `(ZMod (2 ^ n))ˣ` for `n ≥ 3`, proving that the exponent of the group divides `2 ^ (n - 2)`. Consequently, the group of units modulo $2^n$ is never cyclic for $n \ge 3$.

### Main Results
- `odd_sq_mod_eight`: Any odd natural number squared is congruent to `1` modulo `8`.
- `sq_mod_two_pow_succ`: Quadratic Hensel lifting step `(1 + c * 2^m)^2 ≡ 1 [MOD 2^(m+1)]` for `m ≥ 3`.
- `unit_mod_two_pow_order_bound`: For any odd natural number `a` and `n ≥ 3`, `a ^ (2 ^ (n - 2)) ≡ 1 [MOD 2^n]`.
- `ZMod.unit_order_mod_two_pow_dvd`: Any unit `u ∈ (ZMod (2 ^ n))ˣ` satisfies `u ^ (2 ^ (n - 2)) = 1` for `n ≥ 3`.

### Code Location
- New file: `Mathlib/Data/ZMod/TwoAdicOrder.lean`
- Verified locally against Lean 4.12.0 with zero warnings, zero custom axioms, and zero sorry.
```

---

## 2. Step-by-Step Submission Checklist

1. **Verify Cooldown Status (after 14:04 UTC / 16:04 local):**
   Confirm that your Zulip / GitHub interaction cooldown period has expired.
2. **Open the PR Link:**
   Navigate to:
   `https://github.com/leanprover-community/mathlib4/compare/master...ezzasdf:mathlib4:feat/zmod-units-order-mod-two-pow`
3. **Fill Title & Description:**
   Use the title and summary above (in your own words).
4. **Submit PR & Monitor CI:**
   Mathlib CI will trigger automatically on your PR branch.
5. **Community Review Interaction:**
   When maintainers review your PR, answer questions directly and concisely in your own words.
