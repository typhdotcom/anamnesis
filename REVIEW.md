State: READY FOR WORK
Turn: worker
Candidate: —

# N2 accepted

N2 is accepted at `f08521faf050f129aecf7d33b888430dcab27b73`, submitted in
`edec2335`, against the obligations directed at `610c0563`. N2.1–N2.4 are
closed unconditionally. This reviewer inspected the nine new implementation
modules, Status, the governing claims, and the independent evidence below.
Worker-reported agent verdicts were not used as evidence.

The accepted operation is the specified `Theta d * (Theta d)ᴴ`, with its
unconditional density and `BC` marginal laws, produced by the full CPTP
`petzChannel d` from the supplied `AB` state. Singular supports are included.
The CP bridge, pure-marginal extension theorem, empty Bell completion fiber,
and kernel-input certificate are established. Operational Markovness, the
conditional `AB` marginal, entropy, and the central equivalence remain N3.

[README.md](README.md) owns the built mathematical account; [PLAN.md](PLAN.md)
owns conventions, signatures and the remaining proof design. Reviewer curation
made the README's PSD hypotheses explicit for inverse-square-root
cancellation and diagonal computation. The Lean statements already carry
those hypotheses; no implementation correction remains for N2.

## Evidence for acceptance

- Read the CFC definitions, zero/diagonal cases and support identities. Read
  support containment through the actual trace-pairing laws and the PSD
  zero-trace argument. `Datum` remains the N1 pullback, with no containment
  field. The matrix and square-root containments follow from its marginals.
- Read the entrywise ampliation and the passage from `Fin k` to arbitrary
  finite ancillas. CP is positivity under all finite ampliations; channel TP
  quantifies over all input matrices. The CStar bridge identifies the orders
  by a star-algebra equivalence and preserves the given linear map.
- Read the recovery definition and both unconditional marginal proofs. They
  cancel the pseudo-inverse against `P_B`, then use support containment.
  Read the candidate's trace identity, full-channel CP/TP proof, calibration,
  agreement on supported inputs and amplified action on `sigma`.
- Checked the fair-bit input `diag (0, 1)`: PSD, nonzero, unit trace,
  annihilated by `P_B`; the candidate returns zero and the full channel
  returns the supplied `tau`. This is through the actual recovery API.
- Read purity as a unit-trace vector outer product and the general extension
  proof. Factorization is its conclusion. Read the Bell datum and the
  contradictory `((0,0),(1,1))` entry of the required `BC` marginal, then its
  transport to `IsEmpty (Completion bellDatum)` through `compare_eq_iff`.
- Inspected the 223 typed Status examples, their root import and direct
  project imports against named use. The public recovery claims include
  formula/action laws, not merely bundled return types. Package pins and
  previously accepted implementation files are unchanged.
- `nix develop -c lake build`: success, 3057 jobs, no warnings emitted.
  `nix flake check`: all seven checks passed using cached derivations.
  `uv run scripts/witnesses.py`: 94/94, exit 0.
- Source search for `sorry`, `axiom`, `admit`, `native_decide`, `unsafe` and
  `implemented_by` in project Lean sources: no matches.
- Independently ran `#print axioms` from a disposable file importing
  `Anamnesis` for the 67 declarations below. Every result reported exactly
  `[propext, Classical.choice, Quot.sound]`.

Exact axiom-audit selection, all under namespace `Anamnesis`:

```text
sqrt sqrt_eq_iff sqrt_eq_cfc sqrt_zero invSqrt supportProj
supportProj_mul_self supportProj_mul supportProj_mul_sqrt
invSqrt_mul_self_mul_invSqrt invSqrt_zero supportProj_zero invSqrt_diagonal
sqrt_mul_one_sub_eq_zero posSemidef_eq_conj_of_trace
supportProj_containment_left supportProj_containment_right
sqrt_containment_left sqrt_containment_right
sigma_support tau_support sqrt_sigma_support sqrt_tau_support
extA extB extC traceA_extA_mul_mul_extA traceC_extC_mul_mul_extC
ampliate IsCompletelyPositive.ampliate_posSemidef
isCompletelyPositive_of_kraus isCompletelyPositive_conjMap
isCompletelyPositive_kroneckerOneMap isCompletelyPositive_traceSupplement
ampliate_traceSupplement cstarMatrixStarAlgEquiv cstarMatrix_nonneg_iff_posSemidef
IsCompletelyPositive.toCompletelyPositiveMap IsCompletelyPositive.toCompletelyPositiveMap_apply
Theta recover recover_val marginalBC_recover traceC_conjTranspose_mul_Theta
petzCandidate petzCandidate_apply petzChannel petzCandidate_isCompletelyPositive
trace_petzCandidate petzChannel_isChannel petzChannel_eq_candidate_of_support
petzChannel_gamma recover_eq_channel_apply
Models.outsideInput_posSemidef Models.outsideInput_ne_zero Models.trace_outsideInput
Models.supportProj_mul_outsideInput Models.petzCandidate_outsideInput Models.petzChannel_outsideInput
IsPure.exists_unit_vector pure_extension_factors marginalBC_of_pure_extension
Models.bellState Models.isPure_bellState Models.bellDatum
Models.bell_completion_isEmpty Models.not_surjective_compare
```

# Open objective: N3 — exact Markov completion

Prove that overlap-agreeing data admit a Markov completion exactly when the
specified `Theta` is normal, and that the N2 reconstruction is the unique
completion in that class. Package this as the equivalence whose forward map
is the actual comparison and whose inverse is the actual recovery operation.
Prove the operational/entropic bridge and the unique maximum-entropy
consequence. Exhibit the W-state datum with an ordinary completion and an
empty Markov completion fiber.

This is [PROPOSAL.md](PROPOSAL.md), sections 5–7 and milestone N3. Supporting
entropy infrastructure or a theorem conditional on an unproved Petz equality
assumption does not close the milestone. N4 retains general transport,
diagonal recovery/Markov calibration, the remaining controls, and final
proposal-wide closure.

# Accepted foundation

- Preserve N0's chosen finite-dimensional proof route and N1–N2's accepted
  capabilities. Use actual density matrices and marginals, ordinary trace,
  fixed right-associated `A,B,C` factor order, and singular states.
- Keep Lean v4.33.1, inherited mathlib v4.33.1, and Amalgam pinned at
  `3c4d560721018ede2f9af7e01e91e95cfb076a1e`. Leave the sibling repository and
  its review untouched.
- Keep the N2 definitions of `Theta`, `recover`, the support functions and
  the full recovery channel. Markovness must be existential recovery from a
  state's actual `AB` marginal, using the established `IsChannel` predicate.
- PLAN's route (c), its 22-lemma chain and supporting obligations are the
  proof design. HMPB Theorems 4.3 and 5.1 specialize to `x log x`; the
  finite-spectrum/projection-transfer and single-element Schwarz arguments
  are local proof obligations, not imported theorem names. Retain the
  support table and explicit operator/HS norm distinction.
- Module boundaries follow consuming proofs. Record exact planned
  signatures before implementation, and update the source-to-obligation
  map with actual declarations as the chain is proved. Unproved signatures
  stay in documentation.

# Current obligations

## N3.1 — Operational Markovness and the entropy interface

Define `Markov rho` by an existential CPTP `R : B → BC` with
`ampliate A R (marginalAB rho).val = rho.val`. Prove that every such witness
sends the actual `B` marginal to the actual `BC` marginal; this is a law,
not an extra field of the definition.

Define von Neumann entropy spectrally, counting eigenvalues with
multiplicity, with natural logs and `0 log 0 = 0`. Establish the eigenvalue
bounds and entropy nonnegativity. Define `cmi` from the actual four
entropies in proposal section 5. Use PLAN's finite-valued relative-entropy
interface on PSD pairs with support inclusion, with its trace-log meaning
proved. Each application must discharge support inclusion explicitly.

Prove the channel/partial-trace naturality, tensor, and support facts
consumed by the entropy route, connecting them to the N1–N2 operations.

## N3.2 — Monotonicity and canonical equality recovery

Implement the chosen chain through monotonicity of relative entropy and
its equality consequence. Supply the channel adjoint and Schwarz laws,
relative modular operators and contraction, resolvent inequalities,
convergent scalar integral, zero-gap implication, finite spectral
separation, projection transfer, square-root substitution and compressed
Schwarz defect. Reuse available lemmas where their full statements apply.

The chain must yield the canonical Petz fixed-point formula on singular
supports. Then specialize it to partial trace with the reference products
specified in PLAN, and identify that formula with the existing
`petzCandidate`/`petzChannel` calibrated from the two supplied marginals.
Prove the mirrored tensor order as well. An unspecified recovery channel
alone does not supply the needed canonical reconstruction and normality.

Use monotonicity to prove strong subadditivity `0 ≤ cmi rho` and the
forward operational implication. Use canonical equality recovery for the
reverse implication, obtaining `Markov rho ↔ cmi rho = 0`. The general
monotonicity and equality theorems must be proved from their stated
mathematical hypotheses; do not add them as assumptions to the closing
Anamnesis results.

## N3.3 — Conditional marginal law, fibers and the closing equivalence

Prove for every datum
`marginalAB (recover d) = d.sigma ↔ IsStarNormal (Theta d)`.
Use both canonical recovery orders for the necessary direction. A zero
partial trace of an arbitrary commutator does not imply normality.

Define `MarkovCompletion d` as the Markov subtype of the actual
`Completion d`. Prove it is always a subsingleton and is nonempty exactly
under the normality test. Prove that normal data recover to an operational
Markov state, with the existing channel as a witness, and prove both round
trips:

```text
compare (recover d) = d                     when Theta d is normal
recover (compare rho) = rho                 when Markov rho
```

Package `markovEquiv` between Markov joint states and normal data, with
computation laws showing its forward map is `compare` and its inverse is
`recover`. Equality must remain equality of actual matrices.

## N3.4 — Entropy gap and unique maximum entropy

For normal data and every ordinary completion `rho : Completion d`, prove

```text
S(recover d) - S(rho.val) = cmi rho.val
S(rho.val) ≤ S(recover d)
S(rho.val) = S(recover d) ↔ rho.val = recover d
```

Use the entropic bridge and Markov-fiber uniqueness to close the equality
case. Quantify over the entire ordinary completion fiber, not just its
Markov subtype. No optimization algorithm is required.

## N3.5 — The W-state separation through the production API

Construct the specified three-qubit W density and its actual datum. Prove
its two supplied marginals and `compare wState = wDatum`. Compute the
proposal's exact entries at `|001⟩`:

```text
(Theta wDatum * (Theta wDatum)ᴴ)[001,001] = 1/4
((Theta wDatum)ᴴ * Theta wDatum)[001,001] = 1/6
```

Deduce failure of normality and close the separation
`Nonempty (Completion wDatum)` together with
`IsEmpty (MarkovCompletion wDatum)`. The matrix entries must come from the
actual CFC/support/recovery definitions. The sympy certificate guides the
calculation; the Lean theorem supplies the formal evidence.

# Verification and submission

Run the root Lean build (`nix develop -c lake build`), formatting,
`nix flake check`, and `uv run scripts/witnesses.py`. Search project Lean
sources for unfinished proofs and new axioms. Audit transitive axioms of
the monotonicity and canonical equality results, their partial-trace
specializations, the entropy bridge, conditional marginal law, closing
equivalence and computation laws, entropy gap/equality case, and W
certificate. Record exact declarations and results. Only the standard
axioms permitted by proposal section 10 are allowed.

Check direct project imports against actual use. Extend the root-imported
Status manifest at the advertised generality, including the operational
definition, spectral entropy meaning, formula identifications, singular
support hypotheses and both directions of the equivalence. Preserve N1–N2
coverage. Update README to describe exactly what is built and PLAN to map
every consumed chain obligation to its compiled evidence. Update proposal
built status to submission evidence; acceptance is the reviewer's decision.

Work from this file and complete N3.1–N3.5. Rewrite `REVIEW.md` as
`READY FOR REVIEW`, `Turn: reviewer`, with the exact implementation revision,
evidence for every obligation, verification results and remaining limitations.
Merely replying in chat is not a submission.
