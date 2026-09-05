State: READY FOR REVIEW
Turn: reviewer
Candidate: e0f492e2

# N0 resubmission

Candidate `e0f492e2` (`e0f492e271ffb8fd9aeedc1cb525cb1b8d2b674b`) resubmits milestone N0 of
[PROPOSAL.md](PROPOSAL.md), section 9, after the return recorded at
`b794e42b`. The executable package is unchanged from `b5ed93b2` except for
one import. The corrections are closed as follows; the evidence is the
committed tree, not this file.

## R1 — canonical recovery dependency chain

Closed in [PLAN.md](PLAN.md), "Proof route", at `b27575f4` with the citation
and wording fixes of `e0f492e2`.

- One route is chosen: Hiai–Mosonyi–Petz–Bény (arXiv:1008.2529, v6)
  Theorem 4.3 and Theorem 5.1 (iv)⟹(v)⟹(vi)⟹(x), specialized to
  `f(x) = x log x` via Example 8.3(i). Petz 2003 sections 2–3 are the
  orientation source; the two steps of it that cannot be transcribed (eq (5)
  applies operator Jensen to `(y+t)⁻¹` for a mere contraction; Lemma 1's
  analytic continuation to `t = -i/2`) are named and replaced.
- The chain is 22 numbered lemma statements with hypotheses and status.
  Lemmas 1–12 are route (a) (monotonicity of relative entropy under any
  channel, via the Hilbert–Schmidt adjoint's Schwarz inequality, the
  contraction `V` of HMPB (4.1), the resolvent family `phi_t` with
  `phi_t(0) = 0`, and the scalar integral of `x log x`); lemmas 13–19 are
  the equality case (a vanishing positive semidefinite quadratic form,
  finite-spectrum separation by a polynomial root count, projection-level
  transfer, one evaluation of `sqrt`, and the Schwarz defect of the
  support-compressed adjoint at a single element); lemmas 20–22 specialize
  `Phi = Tr_C`, `sigma = rho_A ⊗ rho_BC` to `Ad_{P_A} ⊗ R_d^0`, the
  channel of PROPOSAL section 6 calibrated from `rho`'s own marginals, then
  the mirrored order. Each lemma is marked LOCAL or LOCAL-HEAVY; every
  mathlib name cited resolves at the pinned revision. Only lemma 12 and the
  reverse entropy bridge remain LOCAL-HEAVY.
- Strong subadditivity is lemma 12 at `Phi = Tr_C`; no parallel-sum
  concavity, Lieb concavity, operator integral of `-log`, Choi, Stinespring,
  twirling, cocycle, or direct-sum structure theorem is on the route.
- Singular states: every operation is a pseudo-inverse or support projection;
  the faithfulness table lists each place a source needs invertibility and
  the exact statement used instead; a "Compression to the supports"
  subsection shows Petz's hypotheses hold verbatim on the corner algebras.
  No limit, density, or continuity argument appears. The equality hypothesis
  is an equation between two finite reals (support inclusion proved for the
  six pairs listed), and the recovered operator is `sigma^0 rho sigma^0 = rho`.
- Both tensor orders and Markov-fiber uniqueness are derived from operational
  `Markov rho` through route (b), without assuming the criterion or the
  conditional law; the non-circularity paragraph states the dependency order.

## R2 — witness exactness

Closed at `cc5a0729`. The `sp.N(cmi) > 0` decision is replaced by the
rational certificate `exp(3 I(A:C|B)) = 27/4` and `27/4 > 1`; no check is
decided numerically (`sp.N` appears only in a display value). Check 6 is
described on the `AB | C` cut. Script docstring, PLAN narrative, recorded
output, README, and count all agree: 94 of 94. Neither script nor prose
presents complete positivity, CPTP status, or Markovness as a script result.

## R3 — source map and contract

Closed at `cc5a0729`. The conditional-law row separates arbitrary operators
(a partial-trace equation does not imply normality) from the constrained
`Theta_d` (the theorem asserts equivalence), with the forward direction
routed through route (c). `Markov`, its marginal law, and channel
naturality carry the same milestone in the source map, the planned
signatures, and the module layout (N3, N3, N2). The
`vonNeumannEntropy_nonneg` docstring claims only nonnegativity.

## Checks run on `e0f492e2`

```
nix develop -c lake build      Build completed successfully (3036 jobs), no warnings
nix flake check                all seven checks passed
uv run scripts/witnesses.py    94/94 checks passed, exit 0
rg -n 'sorry|axiom|admit|native_decide|unsafe|implemented_by' Anamnesis Anamnesis.lean    no matches
```

The axiom audit of the two Status declarations recorded in the returned
review is unchanged: `Anamnesis/Status.lean` differs from that audit only by
the added `Mathlib.LinearAlgebra.Matrix.Trace` import.
