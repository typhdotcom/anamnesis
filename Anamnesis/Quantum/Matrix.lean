module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The positive semidefinite square root of a matrix

`Anamnesis.sqrt` is `CFC.sqrt` on `Matrix ι ι ℂ`, the unique positive semidefinite `B` with
`B * B = A` for positive semidefinite `A`. `Anamnesis.sqrt_eq_cfc` identifies it with the unital
continuous functional calculus of `Real.sqrt`, which is the form the support lemmas rewrite with.

`Anamnesis.sqrt_diagonal` computes it entrywise on a diagonal matrix with nonnegative real
entries, which is what the concrete controls need.

No invertibility hypothesis appears; `Anamnesis.sqrt_zero` records the singular extreme.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The positive semidefinite square root of a matrix, `CFC.sqrt`. -/
noncomputable def sqrt (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := CFC.sqrt A

theorem sqrt_def (A : Matrix ι ι ℂ) : sqrt A = CFC.sqrt A := rfl

/-- The square root is positive semidefinite for every matrix; `CFC.sqrt` is zero off the
positive cone. -/
theorem sqrt_posSemidef (A : Matrix ι ι ℂ) : (sqrt A).PosSemidef :=
  Matrix.LE.le.posSemidef (CFC.sqrt_nonneg A)

theorem sqrt_isHermitian (A : Matrix ι ι ℂ) : (sqrt A).IsHermitian :=
  (sqrt_posSemidef A).isHermitian

theorem sqrt_conjTranspose (A : Matrix ι ι ℂ) : (sqrt A)ᴴ = sqrt A :=
  sqrt_isHermitian A

/-- The defining equation of the square root. -/
theorem sqrt_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : sqrt A * sqrt A = A :=
  CFC.sqrt_mul_sqrt_self A hA.nonneg

/-- Uniqueness of the positive semidefinite square root. -/
theorem sqrt_eq_iff {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    sqrt A = B ↔ B * B = A :=
  CFC.sqrt_eq_iff A B hA.nonneg hB.nonneg

theorem sqrt_eq_of_mul_self {A B : Matrix ι ι ℂ} (hB : B.PosSemidef) (h : B * B = A) :
    sqrt A = B :=
  CFC.sqrt_unique h hB.nonneg

@[simp]
theorem sqrt_zero : sqrt (0 : Matrix ι ι ℂ) = 0 := CFC.sqrt_zero

@[simp]
theorem sqrt_one : sqrt (1 : Matrix ι ι ℂ) = 1 := CFC.sqrt_one

@[simp]
theorem sqrt_eq_zero_iff {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : sqrt A = 0 ↔ A = 0 :=
  CFC.sqrt_eq_zero_iff A hA.nonneg

/-- The square root is the continuous functional calculus of `Real.sqrt`. This is the bridge to
the generic `cfc` rewriting used by the support lemmas. -/
theorem sqrt_eq_cfc {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : sqrt A = cfc Real.sqrt A := by
  rw [sqrt_def, CFC.sqrt_eq_iff A _ hA.nonneg (cfc_nonneg fun x _ => Real.sqrt_nonneg x),
    ← cfc_mul _ _ A (Matrix.finite_real_spectrum.continuousOn _)
      (Matrix.finite_real_spectrum.continuousOn _),
    cfc_congr (f := fun x : ℝ => Real.sqrt x * Real.sqrt x) (g := fun x : ℝ => x)
      fun _ hx => Real.mul_self_sqrt (spectrum_nonneg_of_nonneg hA.nonneg hx)]
  exact cfc_id' ℝ A hA.isHermitian

/-- Square roots commute with reindexing along an equivalence. -/
theorem sqrt_submatrix_equiv {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (e : κ ≃ ι) :
    sqrt (A.submatrix e e) = (sqrt A).submatrix e e :=
  sqrt_eq_of_mul_self ((sqrt_posSemidef A).submatrix e)
    (by rw [Matrix.submatrix_mul_equiv _ _ _ _ _, sqrt_mul_self hA])

/-- The square root of a Kronecker product splits. -/
theorem sqrt_kronecker {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) : sqrt (A ⊗ₖ B) = sqrt A ⊗ₖ sqrt B :=
  sqrt_eq_of_mul_self ((sqrt_posSemidef A).kronecker (sqrt_posSemidef B))
    (by rw [← Matrix.mul_kronecker_mul, sqrt_mul_self hA, sqrt_mul_self hB])

omit [Fintype ι] in
/-- A diagonal matrix with real entries is Hermitian. -/
theorem isHermitian_diagonal_ofReal (v : ι → ℝ) :
    (Matrix.diagonal fun i => ((v i : ℝ) : ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  simp

omit [Fintype ι] in
/-- A diagonal matrix with nonnegative real entries is positive semidefinite. -/
theorem posSemidef_diagonal_ofReal {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (Matrix.diagonal fun i => ((v i : ℝ) : ℂ)).PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun i => Complex.zero_le_real.mpr (hv i)

/-- The square root of a diagonal matrix is diagonal, entrywise. -/
theorem sqrt_diagonal {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    sqrt (Matrix.diagonal fun i => ((v i : ℝ) : ℂ))
      = Matrix.diagonal fun i => ((Real.sqrt (v i) : ℝ) : ℂ) :=
  sqrt_eq_of_mul_self (posSemidef_diagonal_ofReal fun i => Real.sqrt_nonneg (v i)) <| by
    rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hv i)])

end Anamnesis
