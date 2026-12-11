module

public import Anamnesis.Channel
public import Anamnesis.Comparison
public import Anamnesis.Entropy
public import Anamnesis.Entropy.Product
public import Anamnesis.Marginal
public import Anamnesis.Markov
public import Anamnesis.Petz.Marginal
public import Anamnesis.Petz.Monotone
public import Anamnesis.Recovery
public import Anamnesis.State
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Prod

/-!
# The entropic bridge

`Anamnesis.cmi_nonneg` is strong subadditivity, obtained by applying monotonicity of relative
entropy under the channel `Tr_C` to the pair `(ρ, ρ_A ⊗ ρ_BC)`.

`Anamnesis.Markov.cmi_eq_zero` runs the same monotonicity along a witnessing recovery channel in
the opposite direction, and `Anamnesis.markov_of_cmi_eq_zero` closes the converse through the
canonical Petz recovery `Anamnesis.recover_compare_of_cmi_eq_zero`, giving the equivalence
`Anamnesis.markov_iff_cmi_eq_zero`.

Vanishing conditional mutual information also gives the mirrored identity
`Anamnesis.conjTranspose_mul_Theta_compare_of_cmi_eq_zero`, hence normality of the recovery
operator in `Anamnesis.isStarNormal_Theta_compare_of_cmi_eq_zero`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-! ## Strong subadditivity -/

/-- Strong subadditivity, as monotonicity of relative entropy under `Tr_C`. -/
theorem cmi_nonneg (ρ : Density (ιA × ιB × ιC)) : 0 ≤ cmi ρ := by
  have hmono := relEntropy_map_le (Φ := traceCₗ) isChannel_traceCₗ ρ.posSemidef
    (posSemidef_marginalA_kronecker_marginalBC ρ) (suppLE_marginalA_kronecker_marginalBC ρ)
  rw [traceCₗ_apply, traceCₗ_apply, traceC_marginalA_kronecker_marginalBC,
    show traceC ρ.val = (marginalAB ρ).val from rfl] at hmono
  rw [cmi_eq_relEntropy_sub ρ]
  linarith

/-! ## Vanishing conditional mutual information -/

/-- Markov states have vanishing conditional mutual information. -/
theorem Markov.cmi_eq_zero {ρ : Density (ιA × ιB × ιC)} (h : Markov ρ) : cmi ρ = 0 := by
  obtain ⟨R, hR, hamp⟩ := h
  have hlaw : R (marginalB ρ).val = (marginalBC ρ).val := markov_marginal_law hamp
  have hchan : IsChannel (ampliate ιA R) := hR.ampliate ιA
  have href : ampliate ιA R ((marginalA ρ).val ⊗ₖ (marginalB ρ).val)
      = (marginalA ρ).val ⊗ₖ (marginalBC ρ).val := by
    rw [ampliate_kronecker, hlaw]
  have hmono := relEntropy_map_le (Φ := ampliate ιA R) hchan (marginalAB ρ).posSemidef
    ((marginalA ρ).posSemidef.kronecker (marginalB ρ).posSemidef) (suppLE_marginalAB ρ)
  rw [href, show ampliate ιA R (marginalAB ρ).val = ρ.val from hamp] at hmono
  have hle : cmi ρ ≤ 0 := by
    rw [cmi_eq_relEntropy_sub ρ]
    linarith
  exact le_antisymm hle (cmi_nonneg ρ)

/-! ## The canonical recovery at equality -/

/-- Canonical recovery: vanishing `cmi` forces `ρ = Θ_d Θ_dᴴ` for `d = compare ρ`. -/
theorem recover_compare_of_cmi_eq_zero {ρ : Density (ιA × ιB × ιC)} (h : cmi ρ = 0) :
    recover (compare ρ) = ρ := by
  have hgap := cmi_eq_relEntropy_sub ρ
  rw [h] at hgap
  have heq : relEntropy (traceCₗ ρ.val)
      (traceCₗ ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val))
      = relEntropy ρ.val ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val) := by
    rw [traceCₗ_apply, traceCₗ_apply, traceC_marginalA_kronecker_marginalBC,
      show traceC ρ.val = (marginalAB ρ).val from rfl]
    linarith
  have hpetz := petzMap_apply_eq_of_relEntropy_eq (Φ := traceCₗ) isChannel_traceCₗ ρ.posSemidef
    (posSemidef_marginalA_kronecker_marginalBC ρ) (suppLE_marginalA_kronecker_marginalBC ρ) heq
  exact Density.val_injective ((petzMap_traceC_apply_marginalAB ρ).symm.trans hpetz)

/-- The mirrored canonical recovery: `ρ = Θ_dᴴ Θ_d` for `d = compare ρ`. -/
theorem conjTranspose_mul_Theta_compare_of_cmi_eq_zero {ρ : Density (ιA × ιB × ιC)}
    (h : cmi ρ = 0) : (Theta (compare ρ))ᴴ * Theta (compare ρ) = ρ.val := by
  have hgap := cmi_eq_relEntropy_sub' ρ
  rw [h] at hgap
  have heq : relEntropy (traceAₗ ρ.val)
      (traceAₗ (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
        ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val)))
      = relEntropy ρ.val (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC)
        (Equiv.prodAssoc ιA ιB ιC) ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val)) := by
    rw [traceAₗ_apply, traceAₗ_apply, traceA_reindex_marginalAB_kronecker_marginalC,
      show traceA ρ.val = (marginalBC ρ).val from rfl]
    linarith
  have hpetz := petzMap_apply_eq_of_relEntropy_eq (Φ := traceAₗ) isChannel_traceAₗ ρ.posSemidef
    (posSemidef_reindex_marginalAB_kronecker_marginalC ρ)
    (suppLE_reindex_marginalAB_kronecker_marginalC ρ) heq
  exact (petzMap_traceA_apply_marginalBC ρ).symm.trans hpetz

/-- Vanishing `cmi` gives normality of the datum's recovery operator. -/
theorem isStarNormal_Theta_compare_of_cmi_eq_zero {ρ : Density (ιA × ιB × ιC)} (h : cmi ρ = 0) :
    IsStarNormal (Theta (compare ρ)) := by
  refine ⟨?_⟩
  rw [commute_iff_eq, Matrix.star_eq_conjTranspose,
    conjTranspose_mul_Theta_compare_of_cmi_eq_zero h,
    show Theta (compare ρ) * (Theta (compare ρ))ᴴ = (recover (compare ρ)).val from rfl,
    recover_compare_of_cmi_eq_zero h]

theorem Markov.recover_compare {ρ : Density (ιA × ιB × ιC)} (h : Markov ρ) :
    recover (compare ρ) = ρ :=
  recover_compare_of_cmi_eq_zero h.cmi_eq_zero

theorem Markov.isStarNormal {ρ : Density (ιA × ιB × ιC)} (h : Markov ρ) :
    IsStarNormal (Theta (compare ρ)) :=
  isStarNormal_Theta_compare_of_cmi_eq_zero h.cmi_eq_zero

/-! ## The bridge -/

/-- Vanishing `cmi` gives operational Markovness, witnessed by the full recovery channel. -/
theorem markov_of_cmi_eq_zero {ρ : Density (ιA × ιB × ιC)} (h : cmi ρ = 0) : Markov ρ := by
  have hrec : recover (compare ρ) = ρ := recover_compare_of_cmi_eq_zero h
  have hAB : marginalAB (recover (compare ρ)) = (compare ρ).sigma := by
    rw [hrec, sigma_compare]
  have hmk := markov_recover_of_marginalAB (compare ρ) hAB
  rwa [hrec] at hmk

/-- The entropic bridge: operational Markovness is exactly vanishing conditional mutual
information. -/
theorem markov_iff_cmi_eq_zero (ρ : Density (ιA × ιB × ιC)) : Markov ρ ↔ cmi ρ = 0 :=
  ⟨Markov.cmi_eq_zero, markov_of_cmi_eq_zero⟩

end Anamnesis
