State: READY FOR REVIEW
Turn: reviewer
Candidate: 00aa5e68562d357dc10491913daa6e86c1deabb9

# N3 submitted for review

N3 is submitted at `00aa5e68562d357dc10491913daa6e86c1deabb9`, against the obligations directed at
`68eefc77`. The implementation is the revision chain `2a04b7fd`, `313aa53a`,
`b9d021a5`, `a5f85d0d`, `ba677d5d`, `7de53b22`, `a3bbc91d`, `91fc3b07`,
`c2cbb899`, `32b30d5c`, `5980687f`, `4c5a4efd`, followed by the documentation
mirror `8b321948` and the import trim `f8a2f8f0`, and `00aa5e68`, which drops an unused import from
`Anamnesis/Models/FairBitsRecovery.lean` after the independent review below. Fifteen new modules,
about 5400 lines, and no accepted file was changed except the root aggregator
`Anamnesis.lean`, `Anamnesis/Status.lean`, `README.md`, `PLAN.md`, and
PROPOSAL's built-status line.

The proof route is PLAN's route (c) as stated: the Hilbert–Schmidt
representation, the channel adjoint and its Schwarz inequality, the relative
modular operator as a Kronecker matrix with the spectral pseudo-inverse, the
contraction `V`, the resolvent Jensen inequality with its `φ_t(0) = 0` defect
term, the scalar integral of `x log x`, monotonicity, and the equality chain
through finite spectral separation to the Petz fixed point. No invertibility
hypothesis, limit of faithful states, Kraus or Stinespring decomposition,
operator-valued integral, or analytic continuation appears anywhere, and
`Matrix.Norms.L2Operator` is not opened on the route.

## N3.1 — Operational Markovness and the entropy interface

`Anamnesis/Markov.lean`. `Markov ρ` is
`∃ R, IsChannel R ∧ ampliate ιA R (marginalAB ρ).val = ρ.val` with the state's
actual `AB` marginal and the established `IsChannel`. `markov_marginal_law`
proves `R (marginalB ρ).val = (marginalBC ρ).val` from the recovery equation
alone, through the naturality `traceLeft_ampliate`. The partial traces are
bundled as `traceAₗ`, `traceCₗ` and shown to be channels
(`isChannel_traceAₗ`, `isChannel_traceCₗ`), and `IsChannel.ampliate` makes
`id_A ⊗ R` a channel; `ampliate_kronecker` is the tensor law route (b) needs.

`Anamnesis/Entropy.lean`. `vonNeumannEntropy ρ = ∑ i, Real.negMulLog (ρ.isHermitian.eigenvalues i)`: spectral, natural logarithm, `0 log 0 = 0`,
multiplicity by the index. `Density.eigenvalues_nonneg`, `Density.eigenvalues_le_one`,
`Density.sum_eigenvalues`, `vonNeumannEntropy_nonneg`, and the trace form
`vonNeumannEntropy_eq_neg_trace : S ρ = −Re Tr(ρ log ρ)` with
`matLog := cfc Real.log`. `cmi ρ` is the four-entropy expression of proposal
section 5 on the actual marginals. `relEntropy ρ σ := Re Tr(ρ (log ρ − log σ))`
is the finite-valued interface; `relEntropy_eq_sum` is its spectral form
`Σ w_ij a_i (log a_i − log b_j)` through the pairing formula
`trace_cfc_mul_cfc`, with `overlapWeight` the transition weights
`|⟨u_i, v_j⟩|²` (`sum_overlapWeight_left/right`), and `overlapWeight_eq_zero`
is where support inclusion kills the `a_i ≠ 0, b_j = 0` terms.

`Anamnesis/Spectral.lean`. Support inclusion is `SuppLE ρ σ := ∀ v, σ v = 0 → ρ v = 0`,
with the projection characterization `suppLE_iff_mul_supportProj`, the
square-root forms, the Loewner domination `SuppLE.exists_le_smul`, transfer
along positive maps `SuppLE.map` (route (c) lemma 05), and the Kronecker and
reindexing laws `supportProj_kronecker`, `invSqrt_kronecker`,
`supportProj_submatrix_equiv`, `invSqrt_submatrix_equiv`, `suppLE_kronecker`,
`suppLE_kronecker_marginals` (singular supports 09). `cfc_unitary_conj_diagonal`
is the functional calculus through any unitary diagonalization, and
`cfc_kronecker` its Kronecker corollary.

`Anamnesis/Entropy/Product.lean` supplies the naturality, tensor and support
facts the route consumes: `matLog_kronecker`, `trace_mul_matLog_kronecker`,
the four support inclusions `suppLE_marginalA_kronecker_marginalBC`,
`suppLE_marginalAB`, `suppLE_reindex_marginalAB_kronecker_marginalC`,
`suppLE_marginalBC`, the HJPW identities `relEntropy_marginalA_kronecker_marginalBC`
and `relEntropy_marginalAB` with their mirrors, and `cmi_eq_relEntropy_sub`,
`cmi_eq_relEntropy_sub'` (HJPW (6) in both orders). Every application of
`relEntropy` on the route carries an explicit `SuppLE` hypothesis; the
monotonicity theorem takes it as an argument and the bridge discharges it by
the four lemmas above.

## N3.2 — Monotonicity and canonical equality recovery

`Anamnesis/Adjoint.lean` (lemmas 01–04): `hsAdjoint` with `hsInner_hsAdjoint`,
`vecOf_hsAdjoint` (adjoint = conjugate transpose of the vectorized matrix),
`hsAdjoint_one_iff` (unital ⇔ trace preserving), `hsAdjoint_posSemidef` and
`IsCompletelyPositive.hsAdjoint` (positivity transfers, no Choi matrix),
`kadison_schwarz` for unital 2-positive maps, `IsChannel.hsAdjoint_schwarz`.
`petzMap Φ σ` is HMPB (3.2) with `invSqrt`, and `petzMap_map_self` is the
unconditional fixed reference state through
`IsChannel.hsAdjoint_supportProj_mul_sqrt` (singular supports 11).

`Anamnesis/Petz/Resolvent.lean` (lemmas 09, 10): `posSemidef_resolvent_jensen`,
`posSemidef_inv_sub_inv`, `posSemidef_resolvent_compare`, from Cauchy–Schwarz
for positive semidefinite forms. `exists_not_posSemidef_resolvent_jensen_of_no_defect`
is a theorem that the `1 − VᴴV` term cannot be dropped.

`Anamnesis/Petz/Modular.lean` (lemmas 08, 11, 12(c), 14): `Delta hσ ρ := ρ ⊗ₖ (pinv hσ)ᵀ`,
its diagonalization `Delta_eq_conj_diagonal`, the resolvent
`resolvent_eq_deltaFun`, the action on `vec (sqrt σ)` and its quadratic form
`form_deltaFun_vec_sqrt`, `deltaFun_sqrt_mulVec_vec_sqrt` (`Δ^{1/2} σ^{1/2} = ρ^{1/2}`
on the support), the spectral projections `deltaProj`, the resolvent form
`resolventForm` with `resolventForm_eq_resolventSum`; the contraction with
`contraction_mulVec_vec_sqrt` (HMPB Lemma 4.1, from trace preservation),
`conjTranspose_contraction_mulVec_vec_sqrt`, `contraction_contractive`;
`posSemidef_Delta_sub_conj` (`VᴴΔV ≤ Δ'`); `resolventForm_map_le`;
`resolvent_transfer_of_eq`.

`Anamnesis/Entropy/Integral.lean` (lemmas 12(a), 12(b), 13): `integral_logKernel`
gives `a (log a − log b) = ∫_0^∞ a(a−b)/((1+t)(a+bt)) dt` for `a, b ≥ 0`,
`a ≠ 0 → b ≠ 0`; `sum_mul_log_eq_integral`, `sum_logKernel_eq`,
`eq_zero_of_integral_eq_zero`, `resolventSum_eq_of_integral_eq`. Two
hypotheses in the original brief were shown false by counterexample and
corrected: the kernel is not integrable when `a ≠ 0 = b`, and the comparison
lemma needs the vanishing-weight condition; both are what support inclusion
supplies.

`Anamnesis/Petz/Monotone.lean` (lemmas 12, 13): `relEntropy_eq_integral`, and

```lean
theorem relEntropy_map_le (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : SuppLE ρ σ) : relEntropy (Φ ρ) (Φ σ) ≤ relEntropy ρ σ
theorem petzMap_apply_eq_of_relEntropy_eq (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (h : SuppLE ρ σ) (heq : relEntropy (Φ ρ) (Φ σ) = relEntropy ρ σ) :
    petzMap Φ σ (hΦ.cp.posSemidef hσ).1 (Φ ρ) = ρ
```

`Anamnesis/Petz/Transfer.lean` (lemmas 15–19): `eq_zero_of_forall_sum_inv_add_smul`
(finite spectral separation by a polynomial with infinitely many roots),
`conjTranspose_contraction_mulVec_deltaProj` and `contraction_mulVec_deltaProj`
(projection transfer, both directions, by the norm argument),
`hsAdjoint_sqrt_mul_invSqrt_mul_sqrt` and `supportProj_mul_hsAdjoint_invSqrt_mul_sqrt`
(the square-root identity, one real function on the finite spectral set),
`compressed_adjoint_multiplicative` (single-element Schwarz defect killed by a
trace identity), `petzMap_apply_eq_of_resolvent`.

`Anamnesis/Petz/Marginal.lean` (lemmas 20, 22): `hsAdjoint_traceCₗ_apply : Φ† = extC`,
`hsAdjoint_traceAₗ_apply : Φ'† = extA`, and

```lean
theorem petzMap_traceC_apply_marginalAB (ρ) :
    petzMap traceCₗ ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val) _ (marginalAB ρ).val
      = (recover (compare ρ)).val
theorem petzMap_traceA_apply_marginalBC (ρ) :
    petzMap traceAₗ (reindex prodAssoc prodAssoc ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val)) _
      (marginalBC ρ).val = (Theta (compare ρ))ᴴ * Theta (compare ρ)
```

so the canonical map at the product reference is the existing
`petzCandidate`/`Θ_d Θ_dᴴ` calibrated from `ρ_B` and `ρ_BC`, and the mirrored
order gives `Θ_dᴴ Θ_d`. The `A` and `C` legs cancel to support projections
absorbed by `supportProj_containment_right/left`; nothing is inverted.

`Anamnesis/Bridge.lean`: `cmi_nonneg` (strong subadditivity, monotonicity at
`Tr_C` and `(ρ, ρ_A ⊗ ρ_BC)`), `Markov.cmi_eq_zero` (monotonicity at
`id_A ⊗ R` with `R (ρ_B) = ρ_BC`), `recover_compare_of_cmi_eq_zero`
(lemma 21), `conjTranspose_mul_Theta_compare_of_cmi_eq_zero` (lemma 22),
`isStarNormal_Theta_compare_of_cmi_eq_zero`, `markov_of_cmi_eq_zero` (witness:
`petzChannel`), and `markov_iff_cmi_eq_zero`. The general theorems are proved
from their stated hypotheses; none is assumed.

## N3.3 — Conditional marginal law, fibers and the closing equivalence

`Anamnesis/Completion.lean`.

```lean
theorem marginalAB_recover_iff_isStarNormal (d) : marginalAB (recover d) = d.sigma ↔ IsStarNormal (Theta d)
def MarkovCompletion (d) : Type := {ρ : Completion d // Markov ρ.val}
instance markovCompletion_subsingleton (d) : Subsingleton (MarkovCompletion d)
theorem markovCompletion_nonempty_iff_isStarNormal (d) : Nonempty (MarkovCompletion d) ↔ IsStarNormal (Theta d)
theorem exists_markov_completion_iff (d) : (∃ ρ, compare ρ = d ∧ Markov ρ) ↔ IsStarNormal (Theta d)
theorem compare_recover (d) (h : IsStarNormal (Theta d)) : compare (recover d) = d
theorem recover_compare {ρ} (h : Markov ρ) : recover (compare ρ) = ρ
noncomputable def markovEquiv : {ρ // Markov ρ} ≃ {d // IsStarNormal (Theta d)}
theorem markovEquiv_apply_coe (ρ) : (markovEquiv ρ).val = compare ρ.val        -- rfl
theorem markovEquiv_symm_apply_coe (d) : (markovEquiv.symm d).val = recover d.val  -- rfl
```

The necessary direction of the conditional law goes through `compare (recover d) = d`,
operational Markovness of `recover d` witnessed by `petzChannel d`, and
normality from both canonical orders; a zero partial trace of a commutator is
never used as an inference. The sufficient direction is `traceC_conjTranspose_mul_Theta`.
Uniqueness `markovCompletion_val_eq_recover` is unconditional. Equalities
are equalities of `Density` values, that is of matrices.

## N3.4 — Entropy gap and unique maximum entropy

```lean
theorem entropy_gap (d) (h : IsStarNormal (Theta d)) (ρ : Completion d) :
    vonNeumannEntropy (recover d) - vonNeumannEntropy ρ.val = cmi ρ.val
theorem entropy_le_recover (d) (h) (ρ : Completion d) : vonNeumannEntropy ρ.val ≤ vonNeumannEntropy (recover d)
theorem entropy_eq_recover_iff (d) (h) (ρ : Completion d) :
    vonNeumannEntropy ρ.val = vonNeumannEntropy (recover d) ↔ ρ.val = recover d
```

over the whole ordinary fiber `Completion d`; the equality case is the bridge
plus Markov-fiber uniqueness.

## N3.5 — The W-state separation

`Anamnesis/Models/WState.lean`, `Anamnesis/Models/WStateFiber.lean`. `wState`
is `|W⟩⟨W|` (`isPure_wState`), `wMarginal` the displayed two-qubit matrix,
`marginalAB_wState`, `marginalBC_wState`, `compare_wState : compare wState = wDatum`,
`nonempty_completion_wDatum`. `sqrt_wMarginal` (through `sqrt_eq_of_mul_self`,
so the actual `CFC.sqrt`), `invSqrt_gamma_wDatum = diag(√6/2, √3)` (through
`invSqrt_diagonal`, the actual functional calculus), and

```lean
theorem Theta_mul_conjTranspose_wDatum_001 : (Theta wDatum * (Theta wDatum)ᴴ) wIndex001 wIndex001 = 1 / 4
theorem conjTranspose_mul_Theta_wDatum_001 : ((Theta wDatum)ᴴ * Theta wDatum) wIndex001 wIndex001 = 1 / 6
theorem not_isStarNormal_Theta_wDatum : ¬ IsStarNormal (Theta wDatum)
theorem w_separation : Nonempty (Completion wDatum) ∧ IsEmpty (MarkovCompletion wDatum)
```

with `wIndex001 = (0, (0, 1))`, the entries computed from `Theta`, `extA/B/C`
and the two spectral results, not restated.

## Verification

- `nix develop -c lake build`: success, 3120 jobs, no warnings.
- `nix fmt`: no changes. `nix flake check`: all seven checks pass, each
  re-verified with `nix build --rebuild` on the candidate content.
- `uv run scripts/witnesses.py`: 94/94, exit 0.
- Source search for `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`,
  `implemented_by` in project Lean sources: no matches.
- `#print axioms` from a scratch file importing `Anamnesis` on the 95
  declarations below: every result is exactly
  `[propext, Classical.choice, Quot.sound]`.
- Direct project imports: the N2 resolver, extended to strip comments and to
  report unused project imports, run over all sixteen new or changed Lean
  files: no missing and no unused direct project import.
- `Anamnesis/Status.lean`: 368 typed examples, headings matching the
  README's, every load-bearing README claim mirrored at the advertised
  generality; both directions of the equivalence, the operational definition,
  the spectral entropy, the formula identifications and the singular-support
  hypotheses are present.
- README describes the built state; PLAN maps all 22 route (c) lemmas and the
  N3 obligation rows to compiled declarations; PROPOSAL built status reads
  "N3 submitted for review".
- An independent Opus reviewer, read-only, inspected every N3 module against
  REVIEW.md N3.1–N3.5 and re-ran the build, the seven checks, the witnesses,
  the source search and a 43-declaration axiom audit. It reported all five
  obligations met and one code finding, the unused import above, now closed.
  That report is worker evidence, not acceptance.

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

## Limitations

- `relEntropy` is a real number on every pair of matrices; only its
  restriction to `SuppLE` pairs carries the Umegaki meaning, and every theorem
  states that hypothesis. No infinite value is represented.
- Uniqueness is of the Markov completion, not of the channel; `petzChannel`'s
  behaviour off the overlap support remains the stated choice of N2.
- The classical conditional-independence ⇔ Markov bridge, the diagonal
  specialization of `recover`, the transport laws, and the two remaining
  controls are N4 as directed.
- `vonNeumannEntropy_submatrix_equiv` and `relEntropy_submatrix_equiv` cover
  reindexing of entropies as consumed by the mirrored order; general local
  unitary transport is N4.
