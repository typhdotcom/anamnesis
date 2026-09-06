State: READY FOR WORK
Turn: worker
Candidate: —

# N3 accepted; N4 — Closure and interpretation

N3 candidate `00aa5e68562d357dc10491913daa6e86c1deabb9`, submitted by
`33c9fd41`, is accepted by the project reviewer after independent inspection.
All five N3 obligations are discharged. This verdict does not inherit the
worker's or its agents' acceptance. The review changes only coordination and
truth-status prose; the candidate's Lean definitions and proofs are unchanged.

The next and final planned objective is N4: finish the classical specialization,
coordinate invariance, and strict controls, then account for every requirement
of [PROPOSAL.md](PROPOSAL.md). Submit that completed scope for review. The
project is not yet COMPLETE.

## Accepted foundation

- [PROPOSAL.md](PROPOSAL.md) owns the enduring contract, especially sections
  4–8 and 12. [PLAN.md](PLAN.md) owns conventions, the source map, and the
  proof route. README describes the built mathematics; `Anamnesis/Status.lean`
  checks explicit statements corresponding to its load-bearing claims.
- N0 at `e0f492e2`, N1 at `9a2fa60f`, N2 at `f08521fa`, and N3 at the full
  candidate above are accepted. Preserve their mathematical capabilities and
  generality. Their implementation can be factored where N4 consumes it;
  no replacement of the actual comparison, operational Markovness, spectral
  entropy, or prescribed recovery operation is authorized by this milestone.
- Keep Lean v4.33.1, inherited mathlib v4.33.1 at
  `0df444a360eaa60ab8c11dca51a86af692955474`, and Amalgam at
  `3c4d560721018ede2f9af7e01e91e95cfb076a1e`. Leave the sibling Amalgam
  repository and its completed review untouched.
- Equality is equality of density matrices in the stated coordinates. The
  datum is the actual pullback, and `Completion d` is its actual comparison
  fiber. `MarkovCompletion d` restricts that fiber by the operational
  existential-channel predicate. Its unconditional subsingleton theorem does
  not assert uniqueness of a recovery channel or of an ordinary completion.
- The production `Theta`, `recover`, `petzCandidate`, and full `petzChannel`
  include singular overlaps. The latter's supplement is calibrated from
  `d.tau`; preserve this convention. `relEntropy` is a total trace expression;
  its finite Umegaki interpretation and the DPI/Petz theorems require PSD
  arguments and `SuppLE`.

## N3 acceptance evidence

The reviewer inspected the definitions, hypotheses, proof chain, both tensor
orders, closing statements, and new Status examples. In particular:

| Obligation | Compiled closure and review conclusion |
| --- | --- |
| N3.1 | `Markov` quantifies over a channel acting on the state's own `AB` marginal; `markov_marginal_law` is derived. `vonNeumannEntropy` sums eigenvalues with multiplicity using natural logarithms and `0 log 0 = 0`; `cmi`, `relEntropy`, and `SuppLE` have the required meanings. |
| N3.2 | `relEntropy_map_le` and `petzMap_apply_eq_of_relEntropy_eq` follow from the adjoint Schwarz inequality, the modular contraction, the resolvent inequality with its defect term, the scalar integral, finite spectral separation, and the compressed adjoint's vanishing Schwarz defect. Support containments are proved. `petzMap_traceC_apply_marginalAB` and its `traceA` mirror retain all factors and give the prescribed two products. `cmi_nonneg` and `markov_iff_cmi_eq_zero` close the bridge. |
| N3.3 | `marginalAB_recover_iff_isStarNormal` proves both directions for the constrained production `Theta`. The actual Markov fiber is unconditionally subsingleton, nonempty exactly under normality. `markovEquiv` uses `compare` and `recover`, with the stated round trips and computation laws. |
| N3.4 | `entropy_gap`, `entropy_le_recover`, and `entropy_eq_recover_iff` quantify over the entire ordinary completion fiber of a normal datum. Equality of entropy forces equality to `recover d`. |
| N3.5 | `Models.wState` supplies both marginals of `Models.wDatum`; the exact production entries are `1/4` and `1/6`. `Models.w_separation` combines an inhabited ordinary fiber with an empty Markov fiber. |

Independent verification on the candidate implementation:

- `nix develop -c lake build`: 3120 jobs, success, no warnings.
- `nix flake check`: all seven configured checks pass; cached check results
  were reused where Nix found the same inputs.
- `uv run scripts/witnesses.py`: 94/94 exact checks, exit 0.
- Project Lean source search for `sorry`, `axiom`, `admit`, `native_decide`,
  `unsafe`, and `implemented_by`: no matches.
- A scratch file importing the root and printing the axioms of the 95
  declarations below reports only `propext`, `Classical.choice`, and
  `Quot.sound`, including transitive proof dependencies.
- An inspected identifier-to-module resolver was rerun with compiler errors
  fatal over all 17 changed non-aggregator Lean modules, including Status and
  FairBitsRecovery. It found no missing or unused direct project imports.
  This checks written identifiers resolved to Anamnesis/Amalgam modules;
  it makes no completeness claim about mathlib transitive imports.
- Status contains 368 explicit examples, including three `noncomputable example` declarations. The N3 types match the advertised generality.

Reviewer prose corrections clarify the PSD/support domain of relative
entropy, replace the overbroad claim that no invertibility is used anywhere
with the actual singular-state guarantee, remove stale N3 implementation
planning, and state the limit of the Status check: Lean checks its examples;
correspondence between those examples and prose still requires review.
These corrections are resolved in this review, not deferred N3 conditions.

Audited declarations, all under `Anamnesis`:

```text
Markov markov_marginal_law IsChannel.ampliate isChannel_traceAₗ isChannel_traceCₗ
vonNeumannEntropy vonNeumannEntropy_nonneg vonNeumannEntropy_eq_neg_trace
Density.eigenvalues_le_one cmi relEntropy relEntropy_eq_sum trace_cfc_mul_cfc
SuppLE suppLE_iff_mul_supportProj SuppLE.map supportProj_kronecker invSqrt_kronecker
cfc_unitary_conj_diagonal cfc_kronecker
hsAdjoint hsInner_hsAdjoint vecOf_hsAdjoint hsAdjoint_one_iff hsAdjoint_posSemidef
IsCompletelyPositive.hsAdjoint kadison_schwarz IsChannel.hsAdjoint_schwarz
petzMap petzMap_map_self IsChannel.hsAdjoint_supportProj_mul_sqrt
integral_logKernel sum_mul_log_eq_integral resolventSum_eq_of_integral_eq
eq_zero_of_integral_eq_zero
posSemidef_resolvent_jensen posSemidef_inv_sub_inv posSemidef_resolvent_compare
exists_not_posSemidef_resolvent_jensen_of_no_defect
Delta Delta_eq_conj_diagonal deltaFun_sqrt_mulVec_vec_sqrt resolventForm_eq_resolventSum
contraction_mulVec_vec_sqrt conjTranspose_contraction_mulVec_vec_sqrt contraction_contractive
posSemidef_Delta_sub_conj resolventForm_map_le resolvent_transfer_of_eq
eq_zero_of_forall_sum_inv_add_smul conjTranspose_contraction_mulVec_deltaProj
contraction_mulVec_deltaProj hsAdjoint_sqrt_mul_invSqrt_mul_sqrt
compressed_adjoint_multiplicative petzMap_apply_eq_of_resolvent
relEntropy_eq_integral relEntropy_map_le resolventForm_eq_of_relEntropy_eq
petzMap_apply_eq_of_relEntropy_eq
matLog_kronecker relEntropy_marginal_kronecker cmi_eq_relEntropy_sub cmi_eq_relEntropy_sub'
hsAdjoint_traceCₗ_apply hsAdjoint_traceAₗ_apply
petzMap_traceC_apply_marginalAB petzMap_traceA_apply_marginalBC
cmi_nonneg Markov.cmi_eq_zero recover_compare_of_cmi_eq_zero
conjTranspose_mul_Theta_compare_of_cmi_eq_zero markov_of_cmi_eq_zero markov_iff_cmi_eq_zero
marginalAB_recover_iff_isStarNormal compare_recover recover_compare
MarkovCompletion markovCompletion_subsingleton markovCompletion_nonempty_iff_isStarNormal
exists_markov_completion_iff markovEquiv markovEquiv_apply_coe markovEquiv_symm_apply_coe
entropy_gap entropy_le_recover entropy_eq_recover_iff
Models.wState Models.wDatum Models.compare_wState Models.nonempty_completion_wDatum
Models.Theta_mul_conjTranspose_wDatum_001 Models.conjTranspose_mul_Theta_wDatum_001
Models.not_isStarNormal_Theta_wDatum Models.w_markovCompletion_isEmpty Models.w_separation
```

## N4.1 — Diagonal specialization

Close PROPOSAL section 7 and PLAN's classical-calibration rows using the
existing `Dist`, `glue`, `CondIndep`, `diagonalEmbed`, and `diagonalDatum`.
For arbitrary finite indices, prove:

- `recover (diagonalDatum d) = diagonalEmbed (glue d)` for every classical
  overlap datum, including its zero-mass branch.
- `IsStarNormal (Theta (diagonalDatum d))` for every such datum.
- `CondIndep p ↔ Markov (diagonalEmbed p)` using the actual marginals and the
  existing operational predicate, for every joint distribution.
- The scalar entropy calibration in PLAN's source map:
  `vonNeumannEntropy (diagonalEmbed p) = ∑ i, Real.negMulLog (p.val i)`.
  This identifies the spectral
  definition with finite Shannon entropy, including zeros.

State the exact signatures in PLAN and mirror the public claims in Status.
Reuse N1's zero-mass and uniqueness lemmas and N3's criterion and recovery
round trip. A full-support classical theorem or a replacement definition of
conditional independence does not close this obligation.

## N4.2 — The two remaining controls

Extend the existing `Models.indep`, `Models.corr`, `Models.fairDatum`, and
FairBitsRecovery boundary certificates. Their constant value already lives
inside a two-element `B`, so a duplicate family of renamed examples is not
needed.

Control 3 must exhibit the recovered state as the diagonal independent joint,
normality of its production `Theta`, both actual marginal laws, operational
Markovness, and uniqueness in the actual Markov fiber. Include the existing
singularity certificate and the off-support input that distinguishes
`petzCandidate` from the full `petzChannel`; the support branch must remain
visible in the final account.

Control 4 must conjoin the two distinct diagonal joints, equality of their
actual comparison data, Markovness of the independent joint, non-Markovness of
the correlated joint, and reconstruction selecting the independent one even
when supplied the correlated joint's observations. This closes the distinction
between a unique Markov completion and knowledge of the actual joint state.

Retain the accepted Bell and W controls through the same API. The final public
four-control table must point to compiled certificates for all four rows.
Numerical checks and classical non-independence without the diagonal bridge
are insufficient for the two new quantum conclusions.

## N4.3 — Coordinate transport

Close PROPOSAL section 8 and PLAN C10/Transport for arbitrary finite subsystem
indices and local unitaries. Define the state and datum actions through the
actual conjugations; on the joint space the matrix is
`U_A ⊗ (U_B ⊗ U_C)`. Prove:

- The marginal and comparison squares commute.
- `Theta` transforms by the same joint conjugation, so its normality test is
  invariant in both directions.
- `recover` commutes with that action for every datum, including data failing
  the normality test.
- Operational Markovness and `cmi` are invariant. Supply the entropy
  invariance consumed by these claims.
- The induced transport of ordinary completion fibers has the stated action
  on underlying states, restricts to Markov fibers, and respects the existing
  comparison/recovery equivalence. Reuse Amalgam's pullback/fiber transport
  where it fits instead of creating a competing comparison abstraction.

Cover relabelling by equivalences of each finite index type as well:
comparison and recovery commute, and the criterion and Markov predicate are
preserved in both directions. Existing spectral reindexing lemmas are useful
inputs but do not alone establish transport of the production operations.

Explain in the durable mathematical account how finite-dimensional complex
Hilbert spaces admit orthonormal coordinates, how coordinate changes are
unitary, and how the proved conjugation and relabelling laws establish
independence of that choice. A new basis-free operator library or changes of
subsystem decomposition are not required.

## N4.4 — Closure audit and public account

Use PLAN's source-to-obligation map as the durable closure map. For every
required item in PROPOSAL sections 4–8 and the five completion conditions in
section 12, identify the exact compiled declarations, modules, and corresponding
Status examples. Distinguish consumed intermediate lemmas, exported endpoints,
and reconnaissance-only material. No required item may remain merely planned.

Curate README around the central comparison, reconstruction criterion, both
round trips, entropy gap, and four controls, with the singular-support and
coordinate conventions explicit. Keep the detailed proof route in PLAN.
Check definitions, quantifiers, PSD/channel/support hypotheses, matrix equality,
and the distinction between ordinary and Markov fibers against the actual
Lean types. Update obsolete milestone and limitation prose while preserving
the proposal's enduring requirements. State exactly what the manifest checks;
prose is not parsed by Lean.

Preserve the finite exact scope. Approximate recovery, dynamics, arbitrary
marginal-fiber classification, complexity bounds, channel uniqueness, a general
quantum marginal decision algorithm, and a theory of subjects are not new
closure debt. Do not invent N5 because related mathematics exists.

## Verification and next submission

Run the root Lean build, `nix fmt`, `nix flake check`, and the exact witness
script on the completed candidate. Search project sources for unfinished
proofs and new axioms. Audit direct project imports in all changed modules;
report the method and its limits. Rerun the axiom audit from a root import for
the central equivalence, canonical recovery, entropic bridge, maximum-entropy
result, all four controls, and the new diagonal/transport endpoints. Record the
exact declaration list and results, including allowed standard axioms. Keep
Status types at the claimed generality and all numerical counts accurate.

Work from this REVIEW.md and complete N4.1–N4.4. Rewrite this same file as
`State: READY FOR REVIEW`, `Turn: reviewer`, with the exact implementation
candidate and evidence for every obligation. Identify any remaining contract
mismatch explicitly. Commit the implementation and submission; do not mark
N4 accepted or the project COMPLETE. Merely replying in chat is not a
submission. The project reviewer owns the next verdict and any completion
status update.
