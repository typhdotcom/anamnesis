module

public import Amalgam.Core.Comparison
public import Anamnesis.Comparison
public import Anamnesis.Marginal
public import Anamnesis.Pure
public import Anamnesis.State
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Tactic.FinCases

/-!
# The Bell control: overlap agreement without a joint state

The maximally entangled two-qubit state `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` supplies both observations of
`Anamnesis.Models.bellDatum`: `σ_AB = τ_BC = |Φ⁺⟩⟨Φ⁺|`. Both marginals on `B` are the maximally
mixed state `(1/2) • 1`, so the overlap agreement of a `Anamnesis.Datum` holds and the datum
exists.

`Anamnesis.Models.bell_completion_isEmpty` shows the completion fiber is nevertheless empty. The
certificate is `Anamnesis.pure_extension_factors` applied to the pure `AB` observation: any joint
state with that `AB` marginal is `|Φ⁺⟩⟨Φ⁺| ⊗ ω`, whose `BC` marginal is `((1/2) • 1) ⊗ ω`, and
that vanishes at the entry where `|Φ⁺⟩⟨Φ⁺|` has value `1/2`. No monogamy slogan is invoked.

## What is and is not established

Established: a datum of the production `Anamnesis.Datum` type whose two observations agree on
`B`, with an empty `Anamnesis.Completion` fiber, and the resulting failure of surjectivity of
`Anamnesis.compare` at `Fin 2`.

Not established here: nothing about Markov completions, recovery maps, or entropy.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker

namespace Anamnesis

namespace Models

/-! ### The Bell state -/

/-- The amplitude `1/√2` of the Bell vector, as a complex number. -/
noncomputable def bellAmp : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private theorem bellAmp_star : (starRingEnd ℂ) bellAmp = bellAmp := by
  simp [bellAmp]

private theorem bellAmp_mul : bellAmp * bellAmp = 1 / 2 := by
  rw [bellAmp, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The Bell vector `(|00⟩ + |11⟩)/√2` on `Fin 2 × Fin 2`. -/
noncomputable def bellVector : Fin 2 × Fin 2 → ℂ :=
  fun x => if x.1 = x.2 then bellAmp else 0

/-- The Bell vector is a unit vector. -/
theorem bellVector_norm : star bellVector ⬝ᵥ bellVector = 1 := by
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, bellVector]
  norm_num [bellAmp_star, bellAmp_mul]

/-- The Bell state `|Φ⁺⟩⟨Φ⁺|` on `Fin 2 × Fin 2`. -/
noncomputable def bellState : Density (Fin 2 × Fin 2) :=
  Density.ofVector bellVector bellVector_norm

theorem bellState_val : bellState.val = Matrix.vecMulVec bellVector (star bellVector) :=
  rfl

/-- The Bell state has value `1/2` exactly on the four entries indexed by diagonal pairs. -/
theorem bellState_val_apply (i j : Fin 2 × Fin 2) :
    bellState.val i j = if i.1 = i.2 ∧ j.1 = j.2 then 1 / 2 else 0 := by
  rw [bellState_val, Matrix.vecMulVec_apply, Pi.star_apply]
  simp only [bellVector]
  by_cases h1 : i.1 = i.2 <;> by_cases h2 : j.1 = j.2 <;>
    simp [h1, h2, bellAmp_star, bellAmp_mul]

/-- The Bell state is pure. -/
theorem isPure_bellState : IsPure bellState :=
  isPure_ofVector bellVector bellVector_norm

/-! ### The maximally mixed marginals -/

/-- The right-hand marginal of the Bell state is maximally mixed. -/
theorem traceLeft_bellState :
    traceLeft bellState.val = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext b b'
  fin_cases b <;> fin_cases b' <;>
    simp [Fin.sum_univ_two, bellState_val_apply]

/-- The left-hand marginal of the Bell state is maximally mixed. -/
theorem traceRight_bellState :
    traceRight bellState.val = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    simp [Fin.sum_univ_two, bellState_val_apply]

/-- The two marginals of the Bell state coincide, so the pair is an overlap-agreeing datum. -/
theorem bell_overlap : traceLeftDensity bellState = traceRightDensity bellState :=
  Density.ext (by rw [traceLeftDensity_val, traceRightDensity_val, traceLeft_bellState,
    traceRight_bellState])

/-! ### The datum and its empty completion fiber -/

/-- The Bell datum: the Bell state as both the `AB` and the `BC` observation. -/
noncomputable def bellDatum : Datum (Fin 2) (Fin 2) (Fin 2) :=
  Function.Pullback.mk bellState bellState bell_overlap

@[simp]
theorem bellDatum_sigma : bellDatum.sigma = bellState :=
  rfl

@[simp]
theorem bellDatum_tau : bellDatum.tau = bellState :=
  rfl

/-- The overlap observation of the Bell datum is the maximally mixed state on `B`. -/
theorem bellDatum_overlap :
    (traceLeftDensity bellDatum.sigma).val = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  traceLeft_bellState

/-- No joint state has the Bell state as both its `AB` and its `BC` marginal. The `AB` marginal
is pure, so the joint state factors as `|Φ⁺⟩⟨Φ⁺| ⊗ ω`; its `BC` marginal is then
`((1/2) • 1) ⊗ ω`, which vanishes at the entry where the Bell state has value `1/2`. -/
theorem not_exists_bell_joint :
    ¬ ∃ ρ : Density (Fin 2 × Fin 2 × Fin 2),
      marginalAB ρ = bellState ∧ marginalBC ρ = bellState := by
  rintro ⟨ρ, hAB, hBC⟩
  obtain ⟨ω, -, hbc⟩ := marginalBC_of_pure_extension isPure_bellState ρ hAB
  have hval : traceLeft bellState.val ⊗ₖ ω.val = bellState.val := by
    rw [← hbc, hBC]
  have hentry : (traceLeft bellState.val ⊗ₖ ω.val) (0, 0) (1, 1) = bellState.val (0, 0) (1, 1) := by
    rw [hval]
  rw [traceLeft_bellState, bellState_val_apply] at hentry
  simp at hentry

/-- The completion fiber of the Bell datum is empty: the two observations agree on `B` yet no
joint state supplies them. -/
theorem bell_completion_isEmpty : IsEmpty (Completion bellDatum) := by
  refine ⟨fun ρ => not_exists_bell_joint ⟨ρ.val, ?_, ?_⟩⟩
  · exact (compare_eq_iff.mp ρ.property).1
  · exact (compare_eq_iff.mp ρ.property).2

/-- Restatement of the obstruction as the failure of a completion to exist. -/
theorem not_nonempty_completion_bellDatum : ¬ Nonempty (Completion bellDatum) :=
  fun h => bell_completion_isEmpty.false h.some

/-- The comparison map is not surjective at `Fin 2`: the Bell datum is overlap-agreeing
observation data with no joint state behind it. -/
theorem not_surjective_compare :
    ¬ Function.Surjective
      (compare : Density (Fin 2 × Fin 2 × Fin 2) → Datum (Fin 2) (Fin 2) (Fin 2)) := by
  intro h
  obtain ⟨ρ, hρ⟩ := h bellDatum
  exact bell_completion_isEmpty.false ⟨ρ, hρ⟩

/-- The same statement in the shape of `Anamnesis.surjective_compare_iff`: overlap agreement
does not suffice for a joint state. -/
theorem not_forall_overlap_completable :
    ¬ ∀ σ : Density (Fin 2 × Fin 2), ∀ τ : Density (Fin 2 × Fin 2),
      traceLeftDensity σ = traceRightDensity τ →
        ∃ ρ : Density (Fin 2 × Fin 2 × Fin 2), marginalAB ρ = σ ∧ marginalBC ρ = τ :=
  fun h => not_exists_bell_joint (h bellState bellState bell_overlap)

end Models

end Anamnesis
