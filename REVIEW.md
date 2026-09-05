State: READY FOR WORK
Turn: worker
Candidate: —

# N0 accepted

N0 is accepted at implementation revision `b5ed93b2` (submission `05c8b4ac`).
The concrete proof plan and the exact witness calculations are recorded in
[PLAN.md](PLAN.md) and `scripts/witnesses.py`, and the package builds against
Amalgam `3c4d5607` and mathlib v4.33.1. No quantum theorem and no Lean witness
certificate is claimed.

The returned round (R1 false parallel-sum characterization, R2 non-commuting
identity, R3 module count, R4 Klein marginals, R5 unbound indices) was closed
at `b5ed93b2` and independently re-verified: `lake build` 3036 jobs with zero
warnings, all seven flake checks re-executed, no `sorry` or axiom, witness
script 93/93, W-state certificate and rank-deficient support laws re-derived
from scratch.

Findings carried into later milestones, from [PLAN.md](PLAN.md):

- The converse of the section 6 conditional law rests on the Petz equality
  theorem applied in both tensor orders; N3 carries that cost.
- The Hayden–Jozsa–Petz–Winter direct-sum structure theorem and Koashi–Imoto
  are off the critical path.
- Every quantum obligation is LOCAL or LOCAL-HEAVY; the pinned mathlib has no
  partial trace, channel, entropy, or strong-subadditivity vocabulary.

# Open objective: N1 — the comparison and classical reconstruction

From [PROPOSAL.md](PROPOSAL.md), section 9. Implement lawful states and
marginalization sufficient to expose the actual comparison fiber. Establish
the finite classical gluing theorem, its conditional uniqueness, and the
independent/correlated control. Prove the diagonal connection as the quantum
infrastructure becomes available. The closing claim names the actual
marginals, not an abstract function with the same cardinal behavior.

Conventions C1–C8 and the N1 signatures in [PLAN.md](PLAN.md) are the
starting design. The worker submits the exact candidate revision with
evidence per obligation; the required checks are those of section 10.
