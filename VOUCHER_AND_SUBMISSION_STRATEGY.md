# EMVE: Voucher Strategy & Submission Sequence

This document defines the exact operational playbook for securing a credible voucher and launching the Manifund project application once Google DeepMind PR #8370 merges.

---

## 1. Core Principle: The Merge is the Credential

- **Current Status of PR #8370:** Open, CI green, review comments addressed, awaiting maintainer merge in `google-deepmind/formal-conjectures`.
- **Strategic Rule:** **Do not publish the Manifund page or solicit vouchers until PR #8370 is officially merged.**
- **Why:** To an outside regrantor or non-specialist donor, an open PR is an unverified submission; a *merged* PR in an official Google DeepMind repository is a vetted institutional credential. Merging establishes technical legitimacy for a solo applicant.

---

## 2. The Voucher Strategy: Highest-Leverage Action

On Manifund, a single public comment or feedback note from a recognized figure in Lean formalization, automated reasoning, or AI safety evaluation substantially increases the probability of regrantor funding.

### Target Profiles & Candidates

| Profile | Target Candidates | Why They Are Credible to Regrantors |
| :--- | :--- | :--- |
| **DeepMind Formal Conjectures Reviewers** | Bo Cowgill (`@bocowgill`) or co-maintainers of `google-deepmind/formal-conjectures` | They reviewed the contribution directly and can provide informed feedback on its technical quality and relevance. |
| **Lean / Formal Mathematics Community** | Active contributors in `#maths` or `#formal-math` on Lean Zulip / Mathlib maintainers | Known community members who can comment on whether the formalization is idiomatic and mathematically sound. |
| **AI Evaluation / Alignment Researchers** | Researchers working on Lean benchmarks (PutnamBench, MiniF2F, Lean-STaR, epoch AI) | They understand the real-world need for compiler-verified math reasoning evaluation. |

---

## 3. Step-by-Step Execution Sequence

```mermaid
flowchart TD
    A["Step 1: DeepMind PR #8370 Merges"] --> B["Step 2: Update Commit & Merge Link in Docs"]
    B --> C["Step 3: Create Manifund Draft Page"]
    C --> D["Step 4: Reach Out to 1–2 Target Vouchers with Preview Link"]
    D --> E["Step 5: Voucher Leaves Feedback/Endorsement Comment on Manifund"]
    E --> F["Step 6: Publish Page & Notify Relevant Regrantors"]
```

### Detailed Sequence

#### Step 1: Monitor PR #8370 for Merge
- Check status periodically (`https://github.com/google-deepmind/formal-conjectures/pull/8370`).
- Wait for the purple "Merged" badge.

#### Step 2: Finalize Links & Metadata
- Update [MANIFUND_PROJECT_PAGE.md](MANIFUND_PROJECT_PAGE.md), [README.md](README.md), and [GRANT_DOSSIER.md](GRANT_DOSSIER.md) to say:
  *"Merged in Google DeepMind's official formal-conjectures repository (commit `<sha>`)."*

#### Step 3: Create Draft on Manifund
- Go to [manifund.org](https://manifund.org) -> Create Project.
- Paste the five plain-language paragraphs and milestones from [MANIFUND_PROJECT_PAGE.md](MANIFUND_PROJECT_PAGE.md).
- Keep the draft link accessible for preview.

#### Step 4: Outreach to Potential Vouchers (Personalized & Low Friction)
Send a brief, polite, no-pressure note. Ask only for their honest assessment or a short feedback comment if they think the project is worthwhile.

---

## 4. Outreach Templates

### Template A: To DeepMind Reviewer (e.g. Bo Cowgill or maintainer)
*Context: Sent after PR #8370 is merged, via email or GitHub mention/message.*

> **Subject:** Thank you regarding formal-conjectures #8370 / quick question on Manifund
>
> Hi Bo,
>
> Thank you again for your time and feedback reviewing PR #8370 (Erdős 406 strong form) in `google-deepmind/formal-conjectures`.
>
> Following up on this formalization, I am applying for a Manifund grant to build an open-source evaluation suite (EMVE) around formal reasoning in Lean 4: [Manifund Draft Link].
>
> If you have a moment to glance at the project page and feel it is a worthwhile direction, a brief comment or note on its technical relevance would be invaluable for grant evaluators. Please feel under no obligation whatsoever, and thank you again for maintaining the repository.
>
> Best regards,  
> Ezzeldin Wahba  
> `@ezzasdf`

---

### Template B: To an AI Eval / Alignment Researcher
*Context: Sent to an evaluator or researcher working on math benchmarks or LLM reasoning.*

> **Subject:** Formal math reasoning benchmark in Lean 4 (Manifund preview)
>
> Hi [Name],
>
> I've been following your work on [AI evaluation / benchmark contamination / formal verification].
>
> I've developed EMVE, an open-source evaluation suite built in Lean 4, centered on Erdős Conjecture 406. The formal specification has been submitted to Google DeepMind's formal-conjectures repository (PR #8370). The goal is to provide a compiler-verified benchmark to evaluate mathematical reasoning across discrete transitions, using held-out formalization tasks and deterministic proof checking.
>
> We are applying for a $45k grant on Manifund to harden the multi-model harness and publish open evaluation reports: [Manifund Draft Link].
>
> If this seems relevant to your evaluation work, a brief comment or note on the Manifund page would be very helpful for regrantors. Happy to share our harness methodology or answer any questions.
>
> Best,  
> Ezzeldin Wahba  
> `@ezzasdf`

---

## 5. Ready-to-Submit Checklist

Before clicking "Publish" on Manifund:
- [ ] Google DeepMind PR #8370 is **Merged** (link updated with merge commit).
- [ ] 5-paragraph pitch from `MANIFUND_PROJECT_PAGE.md` pasted as the main description.
- [ ] Canonical repository verified as `https://github.com/ezzasdf/erdos-problem-engine`.
- [ ] Budget ask set to $45,000 (minimum viable set to $25,000).
- [ ] Timeline set to 6 months with the 3 distinct milestones.
- [ ] Technical appendix linked ([GRANT_PROPOSAL.md](GRANT_PROPOSAL.md) / [GRANT_DOSSIER.md](GRANT_DOSSIER.md)).
- [ ] At least 1 target voucher has previewed or agreed to comment on the project.
