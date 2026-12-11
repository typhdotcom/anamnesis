module

public import Anamnesis.Channel
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Data.Matrix.Composition
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The bridge to mathlib's completely positive maps

`Anamnesis.compStarAlgEquiv` is `Matrix.compAlgEquiv` upgraded to a star algebra equivalence
`Matrix I I (Matrix J J ℂ) ≃⋆ₐ[ℂ] Matrix (I × J) (I × J) ℂ`, and
`Anamnesis.cstarMatrixStarAlgEquiv` is its composite with `CStarMatrix.ofMatrixStarAlgEquiv`.
`Anamnesis.cstarMatrix_nonneg_iff_posSemidef` identifies the abstract order of
`CStarMatrix I I (Matrix J J ℂ)` with `Matrix.PosSemidef` of the flattened matrix, which is what
`Anamnesis.IsCompletelyPositive.toCompletelyPositiveMap` needs to produce a term of
`Matrix ιB ιB ℂ →CP Matrix ιD ιD ℂ` with underlying function the given map.

This module is a leaf: it is the only place where a norm is fixed on matrices, through
`Matrix.Norms.L2Operator`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder MatrixOrder CStarAlgebra Matrix.Norms.L2Operator

namespace Anamnesis

section Flatten

variable (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- `Matrix.compAlgEquiv` as a star algebra equivalence: flattening a matrix of matrices is a
`ℂ`-algebra isomorphism compatible with the conjugate transpose. -/
def compStarAlgEquiv : Matrix I I (Matrix J J ℂ) ≃⋆ₐ[ℂ] Matrix (I × J) (I × J) ℂ where
  toFun := Matrix.comp I I J J ℂ
  invFun := (Matrix.comp I I J J ℂ).symm
  left_inv := (Matrix.comp I I J J ℂ).left_inv
  right_inv := (Matrix.comp I I J J ℂ).right_inv
  map_add' _ _ := rfl
  map_mul' M N := map_mul (Matrix.compRingEquiv I J ℂ) M N
  map_smul' _ _ := rfl
  map_star' M := (Matrix.conjTranspose_comp' M).symm

omit [DecidableEq I] [DecidableEq J] in
@[simp]
theorem compStarAlgEquiv_apply (M : Matrix I I (Matrix J J ℂ)) :
    compStarAlgEquiv I J M = Matrix.comp I I J J ℂ M :=
  rfl

/-- The flattening of a `CStarMatrix` with matrix entries, as a star algebra equivalence. -/
def cstarMatrixStarAlgEquiv :
    CStarMatrix I I (Matrix J J ℂ) ≃⋆ₐ[ℂ] Matrix (I × J) (I × J) ℂ :=
  (CStarMatrix.ofMatrixStarAlgEquiv (n := I) (A := Matrix J J ℂ)).symm.trans
    (compStarAlgEquiv I J)

omit [DecidableEq I] in
@[simp]
theorem cstarMatrixStarAlgEquiv_apply (M : CStarMatrix I I (Matrix J J ℂ)) (i : I) (j : J)
    (i' : I) (j' : J) : cstarMatrixStarAlgEquiv I J M (i, j) (i', j') = M i i' j j' :=
  rfl

/-- A matrix over `Matrix J J ℂ` is nonnegative for the C\*-algebra order exactly when the
flattened matrix is positive semidefinite. This is the fact mathlib does not supply. -/
theorem cstarMatrix_nonneg_iff_posSemidef (M : CStarMatrix I I (Matrix J J ℂ)) :
    0 ≤ M ↔ (cstarMatrixStarAlgEquiv I J M).PosSemidef := by
  have : NonUnitalContinuousFunctionalCalculus ℝ (CStarMatrix I I (Matrix J J ℂ)) IsSelfAdjoint :=
    IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus
  have : NonnegSpectrumClass ℝ (CStarMatrix I I (Matrix J J ℂ)) :=
    CStarAlgebra.instNonnegSpectrumClass
  rw [CStarAlgebra.nonneg_iff_eq_star_mul_self]
  constructor
  · rintro ⟨N, rfl⟩
    have hflat : cstarMatrixStarAlgEquiv I J (star N * N)
        = (cstarMatrixStarAlgEquiv I J N)ᴴ * cstarMatrixStarAlgEquiv I J N := by
      rw [map_mul, map_star]
      rfl
    rw [hflat]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  · intro h
    obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.nonneg
    refine ⟨(cstarMatrixStarAlgEquiv I J).symm B, ?_⟩
    rw [← map_star (cstarMatrixStarAlgEquiv I J).symm, ← map_mul, ← hB,
      StarAlgEquiv.symm_apply_apply]

end Flatten

variable {ιB ιD : Type} [Fintype ιB] [DecidableEq ιB] [Fintype ιD] [DecidableEq ιD]

/-- Flattening turns the entrywise action of `Φ` on a `CStarMatrix` into `Anamnesis.ampliate`. -/
theorem cstarMatrixStarAlgEquiv_map (k : ℕ) (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ)
    (M : CStarMatrix (Fin k) (Fin k) (Matrix ιB ιB ℂ)) :
    cstarMatrixStarAlgEquiv (Fin k) ιD (M.map Φ)
      = ampliate (Fin k) Φ (cstarMatrixStarAlgEquiv (Fin k) ιB M) := by
  ext ⟨e, d⟩ ⟨e', d'⟩
  rfl

namespace IsCompletelyPositive

/-- The one-directional bridge: a completely positive map in the finite matrix sense is a term
of mathlib's `CompletelyPositiveMap` type with the same underlying function. -/
noncomputable def toCompletelyPositiveMap {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ}
    (h : IsCompletelyPositive Φ) : Matrix ιB ιB ℂ →CP Matrix ιD ιD ℂ where
  toLinearMap := Φ
  map_cstarMatrix_nonneg' k M hM := by
    rw [cstarMatrix_nonneg_iff_posSemidef, cstarMatrixStarAlgEquiv_map]
    exact h k _ ((cstarMatrix_nonneg_iff_posSemidef (Fin k) ιB M).mp hM)

@[simp]
theorem toCompletelyPositiveMap_apply {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ}
    (h : IsCompletelyPositive Φ) (X : Matrix ιB ιB ℂ) : h.toCompletelyPositiveMap X = Φ X :=
  rfl

end IsCompletelyPositive

end Anamnesis
