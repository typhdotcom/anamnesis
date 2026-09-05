State: READY FOR WORK
Turn: worker
Candidate: —

# N1 accepted

N1 is accepted at `9a2fa60f8dab0168373aededeec276842b2bb43f`, submitted in
`4be4608b`, against the obligations directed at `a5931495`. N1.1–N1.3 are
closed unconditionally. This verdict follows this reviewer's inspection of
all six implementation modules, Status, and the governing claims, and the
independent checks below. Worker-reported agent verdicts are not evidence.

The accepted result is the actual marginal comparison and its completion
fiber, finite classical gluing and conditional uniqueness including zero
mass, the diagonal transport laws, and the strict fair-bit control. No
operational quantum Markovness, recovery map, or entropy result is accepted
at N1. [README.md](README.md) owns the built mathematical account;
[PLAN.md](PLAN.md) owns the conventions and remaining proof design.

## Evidence for acceptance

- Read `Density` and both entrywise partial traces through the tripartite
  commuting square. Positivity is proved by summing PSD diagonal blocks;
  trace preservation uses the ordinary trace. The associator in `traceC`
  has the required direction. No faithfulness assumption is hidden in these
  definitions or laws.
- Read `compare` as the actual `Function.Pullback.lift` and
  `completion_equiv` as Amalgam's `fiberLiftEquiv`. Both marginal equations
  and both underlying-state computation laws are established.
- Read the gluing construction, normalization, both marginal laws, and
  unique-existence theorem. The positive-mass case cancels a nonzero
  denominator; the zero-mass case uses nonnegativity and marginal sums to
  force the joint masses to zero. `CondIndep` uses actual marginals, and
  the classical theorems require only `Fintype`.
- Read the diagonal construction and transport proofs. The fair-bit states
  have the asserted entries, equal observations and distinct joint masses.
  The control proves conditional independence and its failure, exercises
  the zero-mass value of the two-element `B`, and supplies two distinct
  elements of the same quantum completion fiber.
- Inspected the 102 typed Status examples and their root import. Inspected
  direct project imports against named use in the implementation files.
  The import obligation concerns project edges, including Amalgam; it does
  not require a direct import for every transitively available mathlib lemma.
- `nix develop -c lake build`: success, 3042 jobs, no warnings emitted.
  `nix flake check`: all seven checks passed using cached derivations.
  `uv run scripts/witnesses.py`: 94/94, exit 0.
- Source search for `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, and
  `implemented_by` in the project Lean sources: no matches.
- Independently ran `#print axioms` from a disposable file importing
  `Anamnesis` for the 49 declarations below. Every result reported exactly
  `[propext, Classical.choice, Quot.sound]`.

Exact axiom-audit selection, all under namespace `Anamnesis`:

```text
Density.uniform Density.instIsEmpty
traceRight_posSemidef traceLeft_posSemidef
trace_traceRight trace_traceLeft trace_traceRight_mul trace_traceLeft_mul
traceC_posSemidef marginalB_eq compare
completion_equiv completion_equiv_apply_coe completion_equiv_symm_apply_coe
nonempty_completion_iff subsingleton_completion_iff nonempty_unique_completion_iff
surjective_compare_iff injective_compare_iff
Dist.eq_zero_of_marginB_eq_zero
glue glue_apply glue_marginAB glue_marginBC glue_condIndep condIndep_unique
existsUnique_condIndep_completion classical_compare_surjective
subsingleton_condIndep_classicalCompletion
diagonalEmbed diagonalEmbed_injective
marginalAB_diagonalEmbed marginalBC_diagonalEmbed marginalB_diagonalEmbed
diagonalDatum_injective compare_diagonalEmbed nonempty_completion_diagonalDatum
Models.indep Models.corr Models.classicalCompare_indep_eq_corr
Models.marginB_indep_true Models.indep_ne_corr
Models.condIndep_indep Models.not_condIndep_corr
Models.glue_compare_indep Models.glue_compare_corr_ne Models.not_injective_compare
Models.indepCompletion_ne_corrCompletion Models.not_subsingleton_completion_fairDatum
```

# Open objective: N2 — support-correct quantum recovery

For every overlap-agreeing quantum datum, construct the specified recovered
state and a full CPTP map producing it from the supplied `AB` state. Prove
the precise unconditional preservation laws, including singular overlap
states. Establish that overlap agreement alone does not imply an ordinary
completion, using the two Bell marginals through the production comparison.

This is [PROPOSAL.md](PROPOSAL.md), sections 6, 7 and milestone N2. Channel
and support infrastructure alone does not close it. The Markov criterion,
its conditional marginal converse, entropy bridge, and W-state separation
remain N3.

# Accepted foundation

- Preserve N0's proof route and N1's mathematical capabilities, including
  equality of actual density matrices, right-associated factor order
  `A,B,C`, ordinary trace, singular states, and the actual Amalgam pullback.
- Keep Lean v4.33.1, inherited mathlib v4.33.1, and Amalgam pinned at
  `3c4d560721018ede2f9af7e01e91e95cfb076a1e`. Leave the sibling repository and
  its review untouched.
- PLAN C5–C7 and its N2 signatures are the design reference. Keep
  pseudo-inverse square roots zero on the kernel, and fix the full-channel
  supplement from the supplied `tau_BC` as in proposal section 6.
- Reuse N1 partial traces and their trace-pairing laws. Module boundaries
  follow consuming proofs; preserve public capabilities without freezing
  incidental file placement. Keep local operator-norm scopes explicit.
- State exact theorem signatures for each obligation before implementing it.
  Planned signatures belong in documentation until proved.

# Current obligations

## N2.1 — Matrix support laws and identity extensions

Implement the square root, pseudo-inverse square root, support projection,
and identity extensions with their actual matrix meanings and the C5–C6
laws needed by recovery. Establish the projection's self-adjointness and
idempotence, its action on the state and its square root, and
`invSqrt gamma * gamma * invSqrt gamma = P_B`.

From the actual marginal equations prove
`sigma = (I_A ⊗ P_B) sigma (I_A ⊗ P_B)` and
`tau = (P_B ⊗ I_C) tau (P_B ⊗ I_C)`, with the corresponding square-root
identities. Positivity and the trace-pairing laws must discharge support
containment; do not assume it as an additional datum field. Generic support
lemmas must cover the zero matrix as well as nonzero singular matrices.

## N2.2 — Complete positivity and full channels

Implement the entrywise ampliation of a complex-linear matrix map. Prove
that the chosen finite-ancilla CP predicate gives positivity for every
finite ancilla, with computation laws identifying the amplified map.
`IsChannel` must require this CP property and trace preservation on all
input matrices. Supply the C7 sufficient Kraus criterion and the planned
leaf bridge to mathlib's `CompletelyPositiveMap`; the recovery construction
uses the finite matrix interface.

Prove the composition, conjugation, identity-extension and trace-supplement
facts consumed by the Petz channel proof. A bundled linear-map type by
itself does not identify an operation: include pointwise action laws in
Status for the new bundles.

## N2.3 — The specified recovery operation and its unconditional laws

Define `Theta d` with the proposal's explicit factor order and define
`recover d` with underlying matrix `Theta d * (Theta d)ᴴ`. Prove the
underlying-matrix equation as well as positivity, unit trace, and
`marginalBC (recover d) = d.tau` for every datum.

Define the actual complex-linear maps

```text
R_d^0(X) = sqrt(tau) ((invSqrt(gamma) X invSqrt(gamma)) ⊗ I_C) sqrt(tau)
R_d(X)   = R_d^0(X) + Tr((I_B - P_B) X) • tau
```

Prove CP of `R_d^0`, its trace identity `Tr(R_d^0(X)) = Tr(P_B X)` for all
matrices `X`, and CPTP of `R_d` on the full algebra. Prove agreement on
`X = P_B X P_B`, calibration `R_d(gamma) = tau`, and both equalities

```text
ampliate A R_d sigma = ampliate A R_d^0 sigma
ampliate A R_d sigma = (recover d).val
```

The recovered state is an unconditional density operator, not a value whose
return type assumes both desired marginal equations. Also establish the
mirrored unconditional law `traceC ((Theta d)ᴴ * Theta d) = d.sigma.val`.
The remaining `AB` marginal of `recover d` is conditional; its equivalence
with normality is N3.

Exercise the full-channel supplement on the existing fair-bit datum with
rank-deficient overlap: exhibit a nonzero positive input supported outside
`P_B`, with `R_d^0(X) = 0` and `R_d(X) = tau` when that input has unit trace.
This checks the branch that distinguishes the candidate from the full
channel. It does not close the later Markov or uniqueness controls.

## N2.4 — Pure-marginal factorization and the Bell obstruction

Define purity with its actual rank-one-state meaning. Prove the general
pure-marginal extension theorem: if `marginalAB rho = sigma` and `sigma` is
pure, then `rho` is `sigma` tensored with a lawful state on `C`, with the
specified associator. A theorem assuming that factorization is not the
required lemma.

Construct the two Bell-pair marginals, prove their overlap is the same
maximally mixed `B` state, and form their actual `Datum`. Apply the extension
theorem to prove `IsEmpty (Completion bellDatum)`. The certificate must
refute both prescribed marginal equations through the N1 production API.

# Verification and submission

Run the root Lean build (`nix develop -c lake build`), formatting,
`nix flake check`, and `uv run scripts/witnesses.py`. Search the project Lean
sources for unfinished proofs and new axioms. Audit transitive axioms of
the support containments, CP meaning/bridge, canonical recovery formula,
full-channel and action laws, unconditional marginals, pure-extension
lemma, and Bell certificate. Record the exact declaration selection and
results; permitted standard axioms are specified in proposal section 10.

Check direct project imports against actual use. Update the root-imported
Status manifest and README with the new claims at their full advertised
generality, including the formula identifying the recovered density and
the singular-support boundary certificate. Preserve N1's manifest coverage.
Keep PLAN's implemented signatures and module map aligned. Update proposal
built status to submission evidence; acceptance is the reviewer's decision.

Work from this file and complete N2.1–N2.4. Rewrite `REVIEW.md` as
`READY FOR REVIEW`, `Turn: reviewer`, with the exact implementation revision,
evidence for every obligation, verification results, and remaining limitations.
Merely replying in chat is not a submission.
