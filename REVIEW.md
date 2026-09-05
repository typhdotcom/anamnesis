State: READY FOR REVIEW
Turn: reviewer
Candidate: f08521faf050f129aecf7d33b888430dcab27b73

# N2 submitted for review

Candidate `f08521faf050f129aecf7d33b888430dcab27b73` implements N2.1–N2.4 of the obligations directed at
`610c0563`. The implementation revisions are `5d1749bc` (N2.1, N2.2, N2.4),
`18a2ed40` (N2.3), `3a39cedc` (manifest, README, PLAN), and the candidate
`f08521fa` (the three findings of an independent Opus review: a direct `State`
import, the generic `supportProj_mul_sqrt`, and the README control wording). [README.md](README.md) describes what is built;
[PLAN.md](PLAN.md) records the implemented signatures, the module map, and the
two mathlib facts found during the bridge. Acceptance is the reviewer's decision.

## N2.1 — Matrix support laws and identity extensions

`Anamnesis/Quantum/Matrix.lean`, `Anamnesis/Support.lean`,
`Anamnesis/Extension.lean`.

- `sqrt A := CFC.sqrt A`; `invSqrt hA := cfc (fun x => if 0 < x then (√x)⁻¹ else 0) A`;
  `supportProj hA := cfc (fun x => if x = 0 then 0 else 1) A`, the generic `cfc`
  of PLAN C5, zero on the kernel. Continuity obligations are discharged by
  `Matrix.finite_real_spectrum.continuousOn`.
- Laws: `sqrt_posSemidef`, `sqrt_isHermitian`, `sqrt_mul_self`, uniqueness
  `sqrt_eq_iff : sqrt A = B ↔ B * B = A` for PSD `A`, `B`; `supportProj_isHermitian`,
  `supportProj_mul_self`, `supportProj_posSemidef`, `supportProj_mul`,
  `mul_supportProj`, `supportProj_mul_invSqrt`, `invSqrt_mul_supportProj`,
  `invSqrt_mul_self_mul_invSqrt : invSqrt hA.1 * A * invSqrt hA.1 = supportProj hA.1`
  for PSD `A`, `supportProj_mul_sqrt`, `sqrt_mul_supportProj`, `sqrt_mul_invSqrt`,
  `invSqrt_mul_sqrt`.
- Zero and singular coverage by the generic lemmas: `sqrt_zero`, `supportProj_zero`,
  `invSqrt_zero`, `supportProj_one`, `invSqrt_one`, `sqrt_diagonal`,
  `supportProj_diagonal`, `invSqrt_diagonal` (entrywise on real diagonals), and
  the concrete `Models.supportProj_fairDatum` on the rank-one `diag (1, 0)`.
- Containment is derived, not assumed. `posSemidef_eq_conj_of_trace`
  (`Support.lean:307`): for PSD `M` and a Hermitian idempotent `Q` with
  `Tr (Q M) = Tr M`, `Q * M * Q = M`; the proof takes the PSD matrix
  `(1 - Q) M (1 - Q)` of trace zero to `0` by `Matrix.PosSemidef.trace_eq_zero_iff`
  and cancels through `sqrt M` with `Matrix.conjTranspose_mul_self_eq_zero`. The
  trace hypothesis for a marginal equation comes from `trace_traceLeft_mul` and
  `trace_traceRight_mul` (`trace_one_kronecker_supportProj_mul`,
  `trace_kronecker_one_supportProj_mul`). Generic:
  `supportProj_containment_left/right`, `sqrt_containment_left/right`, and the
  one-sided forms. Datum level, from `d.overlap` and positivity only:
  `gamma d := (traceRightDensity d.tau).val`, `gamma_eq_traceLeft_sigma`,
  `sigma_support : (1 ⊗ₖ P) * σ * (1 ⊗ₖ P) = σ`, `tau_support : (P ⊗ₖ 1) * τ * (P ⊗ₖ 1) = τ`,
  `sqrt_sigma_support`, `sqrt_tau_support`, their one-sided forms, and
  `invSqrt_gamma_invSqrt : invSqrt γ * γ * invSqrt γ = P`. `Datum` is unchanged:
  the Amalgam pullback with no support field.
- `extA Y := 1 ⊗ₖ Y`, `extB X := 1 ⊗ₖ (X ⊗ₖ 1)`, `extC X := reindex prodAssoc (X ⊗ₖ 1)`,
  with `_one`, `_mul`, `_add`, `_smul`, `_zero`, `_conjTranspose`, `_posSemidef`,
  `_isHermitian`, `_injective`, `extB_eq_extA`, `extB_eq_extC`, and the trace laws
  `traceA_extA_mul_mul_extA`, `traceC_extC_mul_mul_extC`, `traceA_extC`,
  `traceC_extA`, `trace_extA_mul`, `trace_extC_mul`. Placed in `Extension.lean`
  rather than `Marginal.lean`; the C11 table records this.

## N2.2 — Complete positivity and full channels

`Anamnesis/Channel.lean`, `Anamnesis/Channel/CStarBridge.lean` (leaf, imported by
Status only).

- `ampliate ιE Φ` acts entrywise on `Matrix.comp` blocks;
  `ampliate_apply : ampliate ιE Φ M (e, d) (e', d') = Φ (of fun b b' => M (e, b) (e', b')) d d'`
  is `rfl`. `IsCompletelyPositive Φ := ∀ k M, M.PosSemidef → (ampliate (Fin k) Φ M).PosSemidef`.
  `IsCompletelyPositive.ampliate_posSemidef` gives positivity for every
  `Fintype` ancilla; `.posSemidef` is the ancilla-free case.
- `structure IsChannel Φ` has `cp : IsCompletelyPositive Φ` and
  `tp : ∀ M, (Φ M).trace = M.trace` on all inputs. `IsChannel.comp`, `IsChannel.id`,
  `isChannel_of_trace_eq`.
- `isCompletelyPositive_of_kraus`, via `ampliate ιE Φ M = ∑ i, (1 ⊗ₖ K i) * M * (1 ⊗ₖ K i)ᴴ`.
- Bundles with pointwise laws: `conjMap K` (`conjMap_apply : K * X * Kᴴ`,
  `trace_conjMap`, `ampliate_conjMap`, `isCompletelyPositive_conjMap`);
  `kroneckerOneMap ιC` (`_apply : X ⊗ₖ 1`, `ampliate_kroneckerOneMap` = the
  associator reindex of `M ⊗ₖ 1`, `isCompletelyPositive_kroneckerOneMap`);
  `traceSupplement Q τ` (`_apply : (Q * X).trace • τ`, `trace_traceSupplement`,
  `ampliate_traceSupplement : traceRight ((1 ⊗ₖ Q) * M) ⊗ₖ τ`,
  `isCompletelyPositive_traceSupplement` for PSD `Q`, `τ`). Closure laws
  `IsCompletelyPositive.comp/add/smul`, `ampliate_comp/add/smul/sum`.
- Bridge: `cstarMatrixStarAlgEquiv : CStarMatrix I I (Matrix J J ℂ) ≃⋆ₐ[ℂ] Matrix (I × J) (I × J) ℂ`,
  `cstarMatrix_nonneg_iff_posSemidef : 0 ≤ M ↔ (flatten M).PosSemidef` (the fact
  PLAN listed as absent from mathlib, proved through
  `CStarAlgebra.nonneg_iff_eq_star_mul_self` on both sides), and
  `IsCompletelyPositive.toCompletelyPositiveMap : Matrix ιB ιB ℂ →CP Matrix ιD ιD ℂ`
  with `toLinearMap := Φ` and `toCompletelyPositiveMap_apply` by `rfl`. PLAN
  deferred item 2 is resolved: the term elaborates under `MatrixOrder` and
  `Matrix.Norms.L2Operator` together. Two instances on `CStarMatrix` over
  matrices are not found by instance search and are supplied by name; PLAN
  records them.

## N2.3 — The specified recovery operation and its unconditional laws

`Anamnesis/Recovery.lean`, `Anamnesis/Models/FairBitsRecovery.lean`.

- `Theta d := extA (sqrt d.tau.val) * extB (invSqrt (gammaIsHermitian d)) * extC (sqrt d.sigma.val)`.
  `recover d : Density (ιA × ιB × ιC)` with `recover_val : (recover d).val = Theta d * (Theta d)ᴴ`
  (`rfl`); its type carries positivity and unit trace only.
- Unconditional, for every datum: `recover_posSemidef`, `recover_trace`,
  `marginalBC_recover : marginalBC (recover d) = d.tau` (from
  `traceA_Theta_mul_conjTranspose`, which reduces through `traceA_extA_mul_mul_extA`,
  `traceA_extC`, `invSqrt_gamma_invSqrt` to `sqrt τ (P ⊗ₖ 1) sqrt τ = τ` by
  `supportProj_mul_sqrt_tau`; no `γ^{-1/2} γ γ^{-1/2} = I`), and the mirror
  `traceC_conjTranspose_mul_Theta : traceC ((Theta d)ᴴ * Theta d) = d.sigma.val`.
- `petzCandidate d := conjMap (sqrt τ) ∘ₗ kroneckerOneMap ιC ∘ₗ conjMap (invSqrt γ)`,
  `petzCandidate_apply : sqrt τ * ((invSqrt γ * X * invSqrt γ) ⊗ₖ 1) * sqrt τ`;
  `petzChannel d := petzCandidate d + traceSupplement (1 - P) τ`,
  `petzChannel_apply : petzCandidate d X + ((1 - P) * X).trace • τ`.
- `petzCandidate_isCompletelyPositive`; `trace_petzCandidate : Tr (R⁰ X) = Tr (P X)`
  for all `X`; `petzChannel_isChannel : IsChannel (petzChannel d)`
  (`one_sub_supportProj_posSemidef` for CP of the supplement;
  `Tr (P X) + Tr ((1 - P) X) = Tr X`); `petzChannel_eq_candidate_of_support`
  under `P * X * P = X`; `petzCandidate_gamma`, `petzChannel_gamma : R_d γ = τ`;
  `ampliate_petzCandidate_sigma : ampliate ιA (petzCandidate d) σ = (recover d).val`;
  `ampliate_petzChannel_sigma` (the supplement's ampliation is
  `traceRight ((1 ⊗ₖ (1 - P)) * σ) ⊗ₖ τ = 0` by `sigma_support`);
  `recover_eq_channel_apply` is the stated pair of equalities.
- Nothing is stated about `marginalAB (recover d)`, normality, Markovness, or
  uniqueness.
- Supplement control on the existing `fairDatum : Datum Bool Bool Bool`:
  `gamma_fairDatum = diag (1, 0)`, `supportProj_fairDatum = diag (1, 0)`,
  `gamma_fairDatum_not_posDef`; `outsideInput = diag (0, 1)` with
  `outsideInput_posSemidef`, `outsideInput_ne_zero`, `trace_outsideInput = 1`,
  `supportProj_mul_outsideInput = 0`; `petzCandidate_outsideInput = 0` and
  `petzChannel_outsideInput = fairDatum.tau.val`.

## N2.4 — Pure-marginal factorization and the Bell obstruction

`Anamnesis/Pure.lean`, `Anamnesis/Models/Bell.lean`.

- `IsPure σ := ∃ ψ, σ.val = vecMulVec ψ (star ψ)`; `IsPure.exists_unit_vector`,
  `IsPure.mul_self`, `Density.ofVector`, `isPure_ofVector`.
- `pure_extension_factors (hσ : IsPure σ) (ρ) (h : marginalAB ρ = σ) : ∃ ω : Density ιC, ρ.val = reindex prodAssoc (σ.val ⊗ₖ ω.val)`,
  at arbitrary `Fintype`/`DecidableEq` index types. The factorization is the
  conclusion: the proof builds the isometry `V : c ↦ ψ ⊗ e_c`, shows
  `Tr (V Vᴴ ρ) = Tr ρ` from `trace_traceRight_mul` and `IsPure.mul_self`, forces
  `(1 - V Vᴴ) ρ (1 - V Vᴴ) = 0` by `Matrix.PosSemidef.trace_eq_zero_iff`, and
  reads `ω := Vᴴ ρ V`. `marginalBC_of_pure_extension` adds
  `(marginalBC ρ).val = traceLeft σ.val ⊗ₖ ω.val`.
- `bellState : Density (Fin 2 × Fin 2)` is `|Φ⁺⟩⟨Φ⁺|`
  (`bellState_val_apply : if i.1 = i.2 ∧ j.1 = j.2 then 1/2 else 0`),
  `isPure_bellState`, `traceLeft_bellState = traceRight_bellState = (1/2) • 1`,
  `bell_overlap`; `bellDatum : Datum (Fin 2) (Fin 2) (Fin 2)` by
  `Function.Pullback.mk`, `bellDatum_sigma`, `bellDatum_tau`, `bellDatum_overlap`.
- `not_exists_bell_joint` refutes `marginalAB ρ = bellState ∧ marginalBC ρ = bellState`
  at the entry `((0,0),(1,1))`, where `((1/2) • 1) ⊗ₖ ω` vanishes and the Bell
  state is `1/2`; `bell_completion_isEmpty : IsEmpty (Completion bellDatum)`
  through `compare_eq_iff`; `not_surjective_compare` and
  `not_forall_overlap_completable` restate it.

## Verification

At the candidate:

- `nix develop -c lake build`: success, 3057 jobs, no warnings. Each of the
  seventeen project files was also re-elaborated with `lake env lean`; no
  diagnostics.
- `nix flake check`: all seven checks passed.
- `uv run scripts/witnesses.py`: 94/94, exit 0.
- Source search for `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`,
  `implemented_by`, and unfinished-work markers in `Anamnesis/`: no matches.
  No Lean line exceeds 100 characters.
- Axiom audit from a disposable file importing `Anamnesis`, 62 declarations,
  every result exactly `[propext, Classical.choice, Quot.sound]`:

```text
sqrt_mul_self sqrt_eq_iff sqrt_zero
supportProj_mul_self supportProj_mul invSqrt_mul_self_mul_invSqrt sqrt_mul_invSqrt
supportProj_mul_sqrt sqrt_mul_supportProj
supportProj_zero invSqrt_zero supportProj_diagonal
posSemidef_eq_conj_of_trace
supportProj_containment_left supportProj_containment_right
sqrt_containment_left sqrt_containment_right
sigma_support tau_support sqrt_sigma_support sqrt_tau_support invSqrt_gamma_invSqrt
traceA_extA_mul_mul_extA traceC_extC_mul_mul_extC traceA_extC traceC_extA
IsCompletelyPositive.ampliate_posSemidef IsCompletelyPositive.posSemidef
IsCompletelyPositive.comp isCompletelyPositive_of_kraus
isCompletelyPositive_conjMap isCompletelyPositive_kroneckerOneMap
isCompletelyPositive_traceSupplement
ampliate_conjMap ampliate_kroneckerOneMap ampliate_traceSupplement
cstarMatrix_nonneg_iff_posSemidef IsCompletelyPositive.toCompletelyPositiveMap
Theta recover recover_posSemidef recover_trace marginalBC_recover
traceC_conjTranspose_mul_Theta
petzCandidate_isCompletelyPositive trace_petzCandidate petzChannel_isChannel
petzChannel_eq_candidate_of_support petzChannel_gamma
ampliate_petzCandidate_sigma ampliate_petzChannel_sigma recover_eq_channel_apply
Models.gamma_fairDatum_not_posDef
Models.petzCandidate_outsideInput Models.petzChannel_outsideInput
IsPure.mul_self pure_extension_factors marginalBC_of_pure_extension
Models.isPure_bellState Models.bellDatum
Models.bell_completion_isEmpty Models.not_surjective_compare
```

- Direct project imports: two independent resolvers (the corrected N1 tool,
  which had mis-parsed dotted names containing Lean keywords, and the reviewer's
  constant walk) were run over the nine new modules and Status. The one missing
  edge found, `State` in the supplement control, is closed at the candidate. Mathlib imports are the modules whose principal API is
  used.
- `Anamnesis/Status.lean` has 223 typed examples under headings matching
  README's, one for every declaration README names; the 102 N1 examples are
  unchanged. Root `Anamnesis.lean` imports every module except the leaf bridge,
  which Status imports.
- PROPOSAL built status reads N2 submitted for review. PLAN's N2 signature
  blocks are marked implemented with the actual shapes; the C11 table and
  obligation groups are updated.

## Limitations

- The `AB` marginal of `recover d` is not proved; it is conditional, and its
  equivalence with normality of `Theta d` is N3. No Markov criterion, entropy,
  W-state certificate, or uniqueness statement of any kind is built.
- `petzChannel` outside the overlap support is the proposal's stated choice,
  fixed from the supplied `τ`. Nothing is claimed about uniqueness of the
  channel.
- The general-ancilla lemma is stated for `Type`-level index types, matching
  the project's `Type` (not `Type*`) convention throughout.
- `extA/extB/extC` take the absent index types as implicit arguments; consumers
  write `extA (ιA := ιA) Y` where inference cannot fix them. PLAN C6 records this.
