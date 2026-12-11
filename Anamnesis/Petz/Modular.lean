module

public import Anamnesis.Adjoint
public import Anamnesis.Channel
public import Anamnesis.Entropy
public import Anamnesis.Entropy.Integral
public import Anamnesis.Petz.Resolvent
public import Anamnesis.Quantum.Matrix
public import Anamnesis.Spectral
public import Anamnesis.Support
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The relative modular operator and the contraction of a channel

`Anamnesis.pinv` is the spectral pseudo-inverse, zero on the kernel, and
`Anamnesis.Delta hσ ρ = ρ ⊗ₖ (σ⁻¹)ᵀ` is the relative modular operator `Z ↦ ρ Z σ⁻¹` on the
vectorized space, positive semidefinite with no invertibility hypothesis.
`Anamnesis.Delta_eq_conj_diagonal` diagonalizes it by `Anamnesis.deltaUnitary` with eigenvalues
`Anamnesis.deltaEigen`, so `Anamnesis.deltaFun` computes every real function of it, its resolvent
(`Anamnesis.resolvent_eq_deltaFun`) and its spectral projections (`Anamnesis.deltaProj`) included.
Evaluated at `vec (σ^{1/2})` these give `Anamnesis.form_deltaFun_vec_sqrt`, the overlap-weight form
of the `f`-divergence, the square-root identity `Anamnesis.deltaFun_sqrt_mulVec_vec_sqrt`, and
`Anamnesis.resolventForm_eq_resolventSum`.

`Anamnesis.contraction` is `V(X) = Φ†(X (Φσ)^{-1/2}) σ^{1/2}` as a matrix on the vectorized
spaces. Trace preservation, not invertibility of `Φ σ`, gives `V (Φσ)^{1/2} = σ^{1/2}` and
`V† σ^{1/2} = (Φσ)^{1/2}`, and Kadison–Schwarz gives `Vᴴ V ≤ 1` and `Vᴴ Δ V ≤ Δ'`. Combined with
the resolvent inequalities of `Anamnesis/Petz/Resolvent.lean` these are monotonicity of the
resolvent form under a channel (`Anamnesis.resolventForm_map_le`) and, in the equality case, the
operator identity `Anamnesis.resolvent_transfer_of_eq`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ## The spectral pseudo-inverse -/

section Pinv

variable {A : Matrix ι ι ℂ}

/-- Continuity on the real spectrum, which is finite for a matrix. -/
private theorem contOn (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  Matrix.finite_real_spectrum.continuousOn f

/-- Spectral pseudo-inverse, zero on the kernel. -/
noncomputable def pinv {A : Matrix ι ι ℂ} (_hA : A.IsHermitian) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if x = 0 then 0 else x⁻¹) A

theorem pinv_def (hA : A.IsHermitian) :
    pinv hA = cfc (fun x : ℝ => if x = 0 then 0 else x⁻¹) A := rfl

theorem pinv_isHermitian (hA : A.IsHermitian) : (pinv hA).IsHermitian :=
  cfc_predicate _ A

theorem pinv_posSemidef (hA : A.PosSemidef) : (pinv hA.1).PosSemidef :=
  Matrix.LE.le.posSemidef (cfc_nonneg fun x hx => by
    by_cases h : x = 0
    · simp [h]
    · simpa [h] using inv_nonneg.mpr (spectrum_nonneg_of_nonneg hA.nonneg hx))

theorem pinv_eq_invSqrt_mul_invSqrt (hA : A.PosSemidef) :
    pinv hA.1 = invSqrt hA.1 * invSqrt hA.1 := by
  rw [pinv_def, invSqrt_def, ← cfc_mul _ _ A (contOn _) (contOn _)]
  refine cfc_congr fun x hx => ?_
  rcases (spectrum_nonneg_of_nonneg hA.nonneg hx).lt_or_eq with hpos | hzero
  · have hs : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    rw [ite_eq_right hpos.ne', ite_eq_left hpos, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity),
      Real.sqrt_mul_self (by positivity)]
  · simp [← hzero]

theorem mul_pinv (hA : A.IsHermitian) : A * pinv hA = supportProj hA :=
  mul_pinv_eq_supportProj hA

theorem pinv_mul (hA : A.IsHermitian) : pinv hA * A = supportProj hA := by
  have h := congrArg Matrix.conjTranspose (mul_pinv hA)
  rwa [Matrix.conjTranspose_mul, hA, pinv_isHermitian hA, supportProj_isHermitian hA] at h

theorem sqrt_mul_pinv_mul_sqrt (hA : A.PosSemidef) :
    sqrt A * pinv hA.1 * sqrt A = supportProj hA.1 := by
  rw [pinv_eq_invSqrt_mul_invSqrt hA]
  calc sqrt A * (invSqrt hA.1 * invSqrt hA.1) * sqrt A
      = sqrt A * invSqrt hA.1 * (invSqrt hA.1 * sqrt A) := by simp only [Matrix.mul_assoc]
    _ = supportProj hA.1 := by
        rw [sqrt_mul_invSqrt hA, invSqrt_mul_sqrt hA, supportProj_mul_self]

theorem mul_invSqrt (hA : A.PosSemidef) : A * invSqrt hA.1 = sqrt A := by
  have h : sqrt A * sqrt A * invSqrt hA.1 = sqrt A := by
    rw [Matrix.mul_assoc, sqrt_mul_invSqrt hA, sqrt_mul_supportProj hA]
  rwa [sqrt_mul_self hA] at h

/-- The pseudo-inverse through the spectral theorem. -/
theorem pinv_eq (hA : A.IsHermitian) :
    pinv hA = (hA.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal (fun i =>
        ((if hA.eigenvalues i = 0 then 0 else (hA.eigenvalues i)⁻¹ : ℝ) : ℂ))
      * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) :=
  cfc_eq_conj_diagonal hA _

end Pinv

/-! ## Vectorized multiplication operators -/

section Vectorized

omit [DecidableEq ι] in
/-- Two-sided multiplication as a matrix on the vectorized space. -/
theorem kronecker_transpose_mulVec_vec (A B Z : Matrix ι ι ℂ) :
    (A ⊗ₖ Bᵀ) *ᵥ vec Z = vec (A * Z * B) := by
  funext p
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [Matrix.kroneckerMap_apply, vec_apply, Matrix.transpose_apply, Matrix.mul_apply,
    Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

section Diagonal

variable {n : Type} [DecidableEq n]

theorem diagonal_ofReal_add (u v : n → ℝ) :
    (Matrix.diagonal fun p => ((u p + v p : ℝ) : ℂ))
      = Matrix.diagonal (fun p => ((u p : ℝ) : ℂ))
        + Matrix.diagonal (fun p => ((v p : ℝ) : ℂ)) := by
  ext p q
  by_cases h : p = q
  · subst h
    simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ h]

theorem diagonal_ofReal_mul (c : ℝ) (u : n → ℝ) :
    (Matrix.diagonal fun p => ((c * u p : ℝ) : ℂ))
      = ((c : ℝ) : ℂ) • Matrix.diagonal (fun p => ((u p : ℝ) : ℂ)) := by
  ext p q
  by_cases h : p = q
  · subst h
    simp [Matrix.diagonal_apply_eq]
  · simp [Matrix.diagonal_apply_ne _ h]

theorem diagonal_ofReal_one : (Matrix.diagonal fun _ : n => (((1 : ℝ) : ℝ) : ℂ)) = 1 := by
  rw [← Matrix.diagonal_one]
  norm_num

theorem diagonal_ofReal_zero : (Matrix.diagonal fun _ : n => (((0 : ℝ) : ℝ) : ℂ)) = 0 := by
  rw [← Matrix.diagonal_zero]
  norm_num

end Diagonal

/-- A diagonal matrix acts on the vectorized space entrywise. -/
theorem diagonal_mulVec_vec (g : ι × ι → ℂ) (Z : Matrix ι ι ℂ) :
    Matrix.diagonal g *ᵥ vec Z = vec (Matrix.of fun i j => g (i, j) * Z i j) := by
  funext p
  rw [Matrix.mulVec_diagonal]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem star_transpose (W : Matrix ι ι ℂ) : star Wᵀ = (star W)ᵀ := by
  rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
    Matrix.transpose_conjTranspose, Matrix.conjTranspose_transpose]

/-- The star of a unitary matrix is unitary. -/
theorem unitaryGroup_star {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    star W ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_star]
  exact Matrix.mem_unitaryGroup_iff'.mp hW

/-- The transpose of a unitary matrix is unitary. -/
theorem unitaryGroup_transpose {W : Matrix ι ι ℂ} (hW : W ∈ Matrix.unitaryGroup ι ℂ) :
    Wᵀ ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_transpose, ← Matrix.transpose_mul,
    Matrix.mem_unitaryGroup_iff'.mp hW, Matrix.transpose_one]

end Vectorized

/-! ## The relative modular operator -/

section Delta

variable {ρ σ : Matrix ι ι ℂ}

/-- The relative modular operator `Z ↦ ρ Z σ⁻¹` as a matrix on the vectorized space. -/
noncomputable def Delta (hσ : σ.IsHermitian) (ρ : Matrix ι ι ℂ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  ρ ⊗ₖ (pinv hσ)ᵀ

theorem Delta_mulVec_vec (hσ : σ.IsHermitian) (ρ : Matrix ι ι ℂ) (Z : Matrix ι ι ℂ) :
    Delta hσ ρ *ᵥ vec Z = vec (ρ * Z * pinv hσ) :=
  kronecker_transpose_mulVec_vec ρ (pinv hσ) Z

theorem Delta_posSemidef (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) : (Delta hσ.1 ρ).PosSemidef :=
  hρ.kronecker (Matrix.posSemidef_transpose_iff.mpr (pinv_posSemidef hσ))

/-- The unitary diagonalizing the relative modular operator. -/
noncomputable def deltaUnitary (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  (hρ.eigenvectorUnitary : Matrix ι ι ℂ) ⊗ₖ (star (hσ.eigenvectorUnitary : Matrix ι ι ℂ))ᵀ

theorem deltaUnitary_mem (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    deltaUnitary hρ hσ ∈ Matrix.unitaryGroup (ι × ι) ℂ :=
  unitaryGroup_kronecker hρ.eigenvectorUnitary.2
    (unitaryGroup_transpose (unitaryGroup_star hσ.eigenvectorUnitary.2))

/-- The eigenvalues `a_i b_j⁻¹` of the relative modular operator. -/
noncomputable def deltaEigen (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (p : ι × ι) : ℝ :=
  hρ.eigenvalues p.1 * (if hσ.eigenvalues p.2 = 0 then 0 else (hσ.eigenvalues p.2)⁻¹)

theorem deltaEigen_nonneg (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (p : ι × ι) :
    0 ≤ deltaEigen hρ.1 hσ.1 p := by
  refine mul_nonneg (hρ.eigenvalues_nonneg p.1) ?_
  by_cases h : hσ.1.eigenvalues p.2 = 0
  · simp [h]
  · simpa [h] using inv_nonneg.mpr (hσ.eigenvalues_nonneg p.2)

theorem star_deltaUnitary (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    star (deltaUnitary hρ hσ)
      = star (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
        ⊗ₖ ((hσ.eigenvectorUnitary : Matrix ι ι ℂ))ᵀ := by
  have hsplit : star (deltaUnitary hρ hσ)
      = star (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
        ⊗ₖ star ((star (hσ.eigenvectorUnitary : Matrix ι ι ℂ))ᵀ) := by
    rw [deltaUnitary]
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
  rw [hsplit, star_transpose, star_star]

/-- The spectral decomposition of the relative modular operator. -/
theorem Delta_eq_conj_diagonal (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    Delta hσ ρ = deltaUnitary hρ hσ
      * Matrix.diagonal (fun p => ((deltaEigen hρ hσ p : ℝ) : ℂ)) * star (deltaUnitary hρ hσ) := by
  have hρs : ρ = (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
      * Matrix.diagonal (fun i => ((hρ.eigenvalues i : ℝ) : ℂ))
      * star (hρ.eigenvectorUnitary : Matrix ι ι ℂ) := by
    conv_lhs => rw [← cfc_id' ℝ ρ hρ]
    exact cfc_eq_conj_diagonal hρ _
  have hσs : (pinv hσ)ᵀ = (star (hσ.eigenvectorUnitary : Matrix ι ι ℂ))ᵀ
      * Matrix.diagonal
          (fun j => ((if hσ.eigenvalues j = 0 then 0 else (hσ.eigenvalues j)⁻¹ : ℝ) : ℂ))
      * ((hσ.eigenvectorUnitary : Matrix ι ι ℂ))ᵀ := by
    rw [pinv_eq hσ, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hstar := star_deltaUnitary hρ hσ
  have hdiag : Matrix.diagonal (fun i => ((hρ.eigenvalues i : ℝ) : ℂ))
      ⊗ₖ Matrix.diagonal
          (fun j => ((if hσ.eigenvalues j = 0 then 0 else (hσ.eigenvalues j)⁻¹ : ℝ) : ℂ))
      = Matrix.diagonal (fun p : ι × ι => ((deltaEigen hρ hσ p : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_kronecker_diagonal]
    exact congrArg Matrix.diagonal (funext fun p => by rw [deltaEigen, Complex.ofReal_mul])
  rw [Delta, hstar, deltaUnitary]
  conv_lhs => rw [hρs, hσs]
  rw [Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, hdiag]

/-! ## Functions of the relative modular operator -/

/-- Any real function of the relative modular operator, through its diagonalization. -/
noncomputable def deltaFun (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (f : ℝ → ℝ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  deltaUnitary hρ hσ * Matrix.diagonal (fun p => ((f (deltaEigen hρ hσ p) : ℝ) : ℂ))
    * star (deltaUnitary hρ hσ)

variable {hρ : ρ.IsHermitian} {hσ : σ.IsHermitian}

theorem deltaUnitary_mul_star (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    deltaUnitary hρ hσ * star (deltaUnitary hρ hσ) = 1 :=
  Matrix.mem_unitaryGroup_iff.mp (deltaUnitary_mem hρ hσ)

theorem star_mul_deltaUnitary (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    star (deltaUnitary hρ hσ) * deltaUnitary hρ hσ = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp (deltaUnitary_mem hρ hσ)

theorem deltaFun_eq_cfc (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (f : ℝ → ℝ) :
    deltaFun hρ hσ f = cfc f (Delta hσ ρ) := by
  rw [Delta_eq_conj_diagonal hρ hσ,
    cfc_unitary_conj_diagonal (deltaUnitary_mem hρ hσ) (deltaEigen hρ hσ) f, deltaFun]

theorem deltaFun_isHermitian (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (f : ℝ → ℝ) :
    (deltaFun hρ hσ f).IsHermitian := by
  rw [deltaFun_eq_cfc]
  exact cfc_predicate _ (Delta hσ ρ)

/-- `deltaFun` depends on `f` only through its values on the spectrum. -/
theorem deltaFun_congr {f g : ℝ → ℝ} (h : ∀ p, f (deltaEigen hρ hσ p) = g (deltaEigen hρ hσ p)) :
    deltaFun hρ hσ f = deltaFun hρ hσ g := by
  rw [deltaFun, deltaFun]
  exact congrArg (fun D => deltaUnitary hρ hσ * D * star (deltaUnitary hρ hσ))
    (congrArg Matrix.diagonal (funext fun p => by rw [h p]))

theorem deltaFun_mul (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (f g : ℝ → ℝ) :
    deltaFun hρ hσ f * deltaFun hρ hσ g = deltaFun hρ hσ (fun x => f x * g x) := by
  rw [deltaFun, deltaFun, deltaFun]
  calc deltaUnitary hρ hσ * Matrix.diagonal (fun p => ((f (deltaEigen hρ hσ p) : ℝ) : ℂ))
        * star (deltaUnitary hρ hσ)
      * (deltaUnitary hρ hσ * Matrix.diagonal (fun p => ((g (deltaEigen hρ hσ p) : ℝ) : ℂ))
        * star (deltaUnitary hρ hσ))
      = deltaUnitary hρ hσ * Matrix.diagonal (fun p => ((f (deltaEigen hρ hσ p) : ℝ) : ℂ))
        * (star (deltaUnitary hρ hσ) * deltaUnitary hρ hσ)
        * (Matrix.diagonal (fun p => ((g (deltaEigen hρ hσ p) : ℝ) : ℂ))
          * star (deltaUnitary hρ hσ)) := by simp only [Matrix.mul_assoc]
    _ = deltaUnitary hρ hσ * (Matrix.diagonal (fun p => ((f (deltaEigen hρ hσ p) : ℝ) : ℂ))
          * Matrix.diagonal (fun p => ((g (deltaEigen hρ hσ p) : ℝ) : ℂ)))
        * star (deltaUnitary hρ hσ) := by
        rw [star_mul_deltaUnitary, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [Matrix.diagonal_mul_diagonal]
        exact congrArg (fun D => deltaUnitary hρ hσ * D * star (deltaUnitary hρ hσ))
          (congrArg Matrix.diagonal (funext fun p => by push_cast; ring))

theorem deltaFun_one (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    deltaFun hρ hσ (fun _ => 1) = 1 := by
  rw [deltaFun, diagonal_ofReal_one, Matrix.mul_one, deltaUnitary_mul_star]

theorem deltaFun_zero (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    deltaFun hρ hσ (fun _ => 0) = 0 := by
  rw [deltaFun, diagonal_ofReal_zero, Matrix.mul_zero, Matrix.zero_mul]

theorem deltaFun_add (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (f g : ℝ → ℝ) :
    deltaFun hρ hσ (fun x => f x + g x) = deltaFun hρ hσ f + deltaFun hρ hσ g := by
  rw [deltaFun, deltaFun, deltaFun,
    diagonal_ofReal_add (fun p => f (deltaEigen hρ hσ p)) (fun p => g (deltaEigen hρ hσ p)),
    Matrix.mul_add, Matrix.add_mul]

theorem ofReal_smul_deltaFun (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (c : ℝ) (f : ℝ → ℝ) :
    ((c : ℝ) : ℂ) • deltaFun hρ hσ f = deltaFun hρ hσ (fun x => c * f x) := by
  rw [deltaFun, deltaFun, diagonal_ofReal_mul c (fun p => f (deltaEigen hρ hσ p)),
    Matrix.mul_smul, Matrix.smul_mul]

/-- The shifted modular operator is a function of it. -/
theorem deltaFun_add_const (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (t : ℝ) :
    deltaFun hρ hσ (fun x => x + t) = Delta hσ ρ + (t : ℂ) • 1 := by
  have hdiag : (Matrix.diagonal fun p : ι × ι => ((deltaEigen hρ hσ p + t : ℝ) : ℂ))
      = Matrix.diagonal (fun p => ((deltaEigen hρ hσ p : ℝ) : ℂ))
        + (t : ℂ) • (1 : Matrix (ι × ι) (ι × ι) ℂ) := by
    rw [diagonal_ofReal_add (deltaEigen hρ hσ) (fun _ => t), Matrix.smul_one_eq_diagonal]
  rw [deltaFun, hdiag, Matrix.mul_add, Matrix.add_mul, ← Delta_eq_conj_diagonal hρ hσ,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, deltaUnitary_mul_star]

/-- The resolvent of the relative modular operator. -/
theorem resolvent_eq_deltaFun (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ = deltaFun hρ.1 hσ.1 (fun x => (x + t)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← deltaFun_add_const hρ.1 hσ.1 t, deltaFun_mul]
  rw [deltaFun_congr (g := fun _ => 1) fun p => ?_, deltaFun_one]
  exact mul_inv_cancel₀ (by have := deltaEigen_nonneg hρ hσ p; positivity)

/-! ## The reference vector `σ^{1/2}` -/

private theorem ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
  rw [Complex.sq_norm, Complex.mul_conj]

omit [DecidableEq ι] in
private theorem dotProduct_star_mulVec (M : Matrix (ι × ι) (ι × ι) ℂ) (v y : ι × ι → ℂ) :
    star v ⬝ᵥ (M *ᵥ y) = star (star M *ᵥ v) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, Matrix.star_eq_conjTranspose, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose]

theorem deltaUnitary_mulVec_vec (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (Z : Matrix ι ι ℂ) :
    deltaUnitary hρ hσ *ᵥ vec Z
      = vec ((hρ.eigenvectorUnitary : Matrix ι ι ℂ) * Z
        * star (hσ.eigenvectorUnitary : Matrix ι ι ℂ)) :=
  kronecker_transpose_mulVec_vec _ _ Z

theorem star_deltaUnitary_mulVec_vec (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (Z : Matrix ι ι ℂ) :
    star (deltaUnitary hρ hσ) *ᵥ vec Z
      = vec (star (hρ.eigenvectorUnitary : Matrix ι ι ℂ) * Z
        * (hσ.eigenvectorUnitary : Matrix ι ι ℂ)) := by
  rw [star_deltaUnitary]
  exact kronecker_transpose_mulVec_vec _ _ Z

/-- The square root of `σ` in its own eigenbasis. -/
theorem sqrt_eq_conj_diagonal (hσ : σ.PosSemidef) :
    sqrt σ = (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)
      * Matrix.diagonal (fun j => ((Real.sqrt (hσ.1.eigenvalues j) : ℝ) : ℂ))
      * star (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rw [sqrt_eq_cfc hσ]
  exact cfc_eq_conj_diagonal hσ.1 Real.sqrt

/-- The reference vector in the diagonalizing basis of the relative modular operator. -/
theorem star_deltaUnitary_mulVec_vec_sqrt (hρ : ρ.IsHermitian) (hσ : σ.PosSemidef) :
    star (deltaUnitary hρ hσ.1) *ᵥ vec (sqrt σ)
      = vec ((star (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
          * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ))
        * Matrix.diagonal (fun j => ((Real.sqrt (hσ.1.eigenvalues j) : ℝ) : ℂ))) := by
  rw [star_deltaUnitary_mulVec_vec]
  refine congrArg vec ?_
  conv_lhs => rw [sqrt_eq_conj_diagonal hσ]
  calc star (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
        * ((hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)
          * Matrix.diagonal (fun j => ((Real.sqrt (hσ.1.eigenvalues j) : ℝ) : ℂ))
          * star (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ))
        * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)
      = star (hρ.eigenvectorUnitary : Matrix ι ι ℂ) * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)
        * Matrix.diagonal (fun j => ((Real.sqrt (hσ.1.eigenvalues j) : ℝ) : ℂ))
        * (star (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)
          * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Unitary.coe_star_mul_self, Matrix.mul_one]

/-- The key evaluation: `f(Δ)` applied to `vec (σ^{1/2})`, in the eigenbasis of `σ`. -/
theorem deltaFun_mulVec_vec_sqrt (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (f : ℝ → ℝ) :
    deltaFun hρ.1 hσ.1 f *ᵥ vec (sqrt σ)
      = vec ((hρ.1.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.of (fun i j =>
          ((f (deltaEigen hρ.1 hσ.1 (i, j)) * Real.sqrt (hσ.1.eigenvalues j) : ℝ) : ℂ)
            * (star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
              * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)) i j)
        * star (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)) := by
  rw [deltaFun, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    star_deltaUnitary_mulVec_vec_sqrt hρ.1 hσ, diagonal_mulVec_vec, deltaUnitary_mulVec_vec]
  refine congrArg vec (congrArg (fun M => (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ) * M
    * star (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)) ?_)
  ext i j
  simp only [Matrix.of_apply, Matrix.mul_diagonal, Complex.ofReal_mul]
  ring

/-- The quadratic form of `f(Δ)` at `vec (σ^{1/2})`, through the overlap weights. -/
theorem form_deltaFun_vec_sqrt (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (f : ℝ → ℝ) :
    star (vec (sqrt σ)) ⬝ᵥ (deltaFun hρ.1 hσ.1 f *ᵥ vec (sqrt σ))
      = ∑ i, ∑ j, ((f (deltaEigen hρ.1 hσ.1 (i, j)) * hσ.1.eigenvalues j
          * overlapWeight hρ.1 hσ.1 i j : ℝ) : ℂ) := by
  rw [deltaFun, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dotProduct_star_mulVec,
    star_deltaUnitary_mulVec_vec_sqrt hρ.1 hσ, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hb : ((Real.sqrt (hσ.1.eigenvalues j) : ℝ) : ℂ)
      * ((Real.sqrt (hσ.1.eigenvalues j) : ℝ) : ℂ) = ((hσ.1.eigenvalues j : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hσ.eigenvalues_nonneg j)]
  simp only [Pi.star_apply, Matrix.mulVec_diagonal, vec_apply, Matrix.mul_diagonal,
    overlapWeight, Complex.ofReal_mul, ofReal_norm_sq, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  rw [← hb]
  ring

/-- The square-root identity `Δ^{1/2} σ^{1/2} = ρ^{1/2}` on the support. -/
theorem deltaFun_sqrt_mulVec_vec_sqrt (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ) :
    deltaFun hρ.1 hσ.1 Real.sqrt *ᵥ vec (sqrt σ) = vec (sqrt ρ) := by
  have hT : ∀ i j, ((Real.sqrt (deltaEigen hρ.1 hσ.1 (i, j))
        * Real.sqrt (hσ.1.eigenvalues j) : ℝ) : ℂ)
      * (star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
        * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)) i j
      = ((Real.sqrt (hρ.1.eigenvalues i) : ℝ) : ℂ)
        * (star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
          * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)) i j := by
    intro i j
    by_cases hbj : hσ.1.eigenvalues j = 0
    · by_cases hai : hρ.1.eigenvalues i = 0
      · simp [deltaEigen, hbj, hai]
      · have hw := overlapWeight_eq_zero hρ hσ (h.mul_supportProj hσ.1) hai hbj
        rw [overlapWeight] at hw
        rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hw), mul_zero, mul_zero]
    · have hbpos : 0 < hσ.1.eigenvalues j := (hσ.eigenvalues_nonneg j).lt_of_ne (Ne.symm hbj)
      have hreal : Real.sqrt (deltaEigen hρ.1 hσ.1 (i, j)) * Real.sqrt (hσ.1.eigenvalues j)
          = Real.sqrt (hρ.1.eigenvalues i) := by
        simp only [deltaEigen, ite_eq_right hbj]
        rw [Real.sqrt_mul (hρ.eigenvalues_nonneg i), mul_assoc,
          ← Real.sqrt_mul (inv_nonneg.mpr hbpos.le), inv_mul_cancel₀ hbj, Real.sqrt_one, mul_one]
      rw [hreal]
  rw [deltaFun_mulVec_vec_sqrt hρ hσ Real.sqrt]
  refine congrArg vec ?_
  have hmat : (Matrix.of fun i j =>
        ((Real.sqrt (deltaEigen hρ.1 hσ.1 (i, j)) * Real.sqrt (hσ.1.eigenvalues j) : ℝ) : ℂ)
          * (star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
            * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)) i j)
      = Matrix.diagonal (fun i => ((Real.sqrt (hρ.1.eigenvalues i) : ℝ) : ℂ))
        * (star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
          * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)) := by
    ext i j
    rw [Matrix.of_apply, Matrix.diagonal_mul]
    exact hT i j
  rw [hmat]
  calc (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
        * (Matrix.diagonal (fun i => ((Real.sqrt (hρ.1.eigenvalues i) : ℝ) : ℂ))
          * (star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
            * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)))
        * star (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)
      = (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
          * Matrix.diagonal (fun i => ((Real.sqrt (hρ.1.eigenvalues i) : ℝ) : ℂ))
          * star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
        * ((hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)
          * star (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)) := by simp only [Matrix.mul_assoc]
    _ = sqrt ρ := by
        have hU : (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)
            * star (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) = 1 := hσ.1.eigenvectorUnitary.2.2
        rw [hU, Matrix.mul_one, ← sqrt_eq_conj_diagonal hρ]

/-! ## Spectral projections of the relative modular operator -/

/-- The spectral projection of the relative modular operator at the value `x`. -/
noncomputable def deltaProj (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (x : ℝ) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  deltaFun hρ hσ (fun y => if y = x then 1 else 0)

theorem deltaProj_isHermitian (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (x : ℝ) :
    (deltaProj hρ hσ x).IsHermitian :=
  deltaFun_isHermitian hρ hσ _

theorem deltaProj_mul_self (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (x : ℝ) :
    deltaProj hρ hσ x * deltaProj hρ hσ x = deltaProj hρ hσ x := by
  rw [deltaProj, deltaFun_mul]
  exact deltaFun_congr fun p => by by_cases hp : deltaEigen hρ hσ p = x <;> simp [hp]

theorem deltaProj_mul_deltaProj (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) {x y : ℝ}
    (hxy : x ≠ y) : deltaProj hρ hσ x * deltaProj hρ hσ y = 0 := by
  rw [deltaProj, deltaProj, deltaFun_mul, deltaFun_congr (g := fun _ => 0) ?_, deltaFun_zero]
  intro p
  by_cases hp : deltaEigen hρ hσ p = x
  · simp [hp, hxy]
  · simp [hp]

theorem deltaProj_eq_zero_of_not_mem (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) {x : ℝ}
    (hx : x ∉ Finset.image (deltaEigen hρ hσ) Finset.univ) : deltaProj hρ hσ x = 0 := by
  rw [deltaProj, deltaFun_congr (g := fun _ => 0) ?_, deltaFun_zero]
  intro p
  have hne : deltaEigen hρ hσ p ≠ x := fun hc =>
    hx (hc ▸ Finset.mem_image_of_mem _ (Finset.mem_univ p))
  simp [hne]

theorem deltaFun_finsetSum (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (S : Finset ℝ)
    (f : ℝ → ℝ → ℝ) :
    deltaFun hρ hσ (fun y => ∑ x ∈ S, f x y) = ∑ x ∈ S, deltaFun hρ hσ (f x) := by
  classical
  induction S using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact deltaFun_zero hρ hσ
  | insert a s ha ih =>
    have hfun : (fun y => ∑ x ∈ insert a s, f x y) = fun y => f a y + ∑ x ∈ s, f x y :=
      funext fun y => Finset.sum_insert ha
    rw [hfun, deltaFun_add, ih, Finset.sum_insert ha]

/-- Every function of the relative modular operator is a combination of its spectral
projections. -/
theorem deltaFun_eq_sum_deltaProj_of_subset (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {S : Finset ℝ} (hS : Finset.image (deltaEigen hρ hσ) Finset.univ ⊆ S) (f : ℝ → ℝ) :
    deltaFun hρ hσ f = ∑ x ∈ S, ((f x : ℝ) : ℂ) • deltaProj hρ hσ x := by
  have hstep : ∀ x ∈ S, ((f x : ℝ) : ℂ) • deltaProj hρ hσ x
      = deltaFun hρ hσ (fun y => f x * (if y = x then 1 else 0)) := fun x _ => by
    rw [deltaProj, ofReal_smul_deltaFun]
  rw [Finset.sum_congr rfl hstep, ← deltaFun_finsetSum]
  refine deltaFun_congr fun p => ?_
  have hmem : deltaEigen hρ hσ p ∈ S := hS (Finset.mem_image_of_mem _ (Finset.mem_univ p))
  rw [Finset.sum_eq_single_of_mem (deltaEigen hρ hσ p) hmem
      (fun b _ hb => by rw [ite_eq_right (Ne.symm hb), mul_zero]),
    ite_eq_left rfl, mul_one]

theorem deltaFun_eq_sum_deltaProj (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (f : ℝ → ℝ) :
    deltaFun hρ hσ f
      = ∑ x ∈ Finset.image (deltaEigen hρ hσ) Finset.univ, ((f x : ℝ) : ℂ) • deltaProj hρ hσ x :=
  deltaFun_eq_sum_deltaProj_of_subset hρ hσ (le_refl _) f

theorem sum_deltaProj (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    ∑ x ∈ Finset.image (deltaEigen hρ hσ) Finset.univ, deltaProj hρ hσ x = 1 := by
  calc ∑ x ∈ Finset.image (deltaEigen hρ hσ) Finset.univ, deltaProj hρ hσ x
      = ∑ x ∈ Finset.image (deltaEigen hρ hσ) Finset.univ,
          (((1 : ℝ) : ℝ) : ℂ) • deltaProj hρ hσ x :=
        Finset.sum_congr rfl fun x _ => by rw [Complex.ofReal_one, one_smul]
    _ = 1 := by rw [← deltaFun_eq_sum_deltaProj hρ hσ (fun _ => 1), deltaFun_one]

/-! ## The resolvent form -/

/-- The resolvent form `H_t(ρ‖σ) = ⟨σ^{1/2}, (Δ + t)⁻¹ σ^{1/2}⟩`. -/
noncomputable def resolventForm (hσ : σ.IsHermitian) (ρ : Matrix ι ι ℂ) (t : ℝ) : ℝ :=
  (star (vec (sqrt σ)) ⬝ᵥ ((Delta hσ ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ))).re

theorem resolventForm_eq_resolventSum (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {t : ℝ}
    (ht : 0 < t) : resolventForm hσ.1 ρ t
      = resolventSum (overlapWeight hρ.1 hσ.1) hρ.1.eigenvalues hσ.1.eigenvalues t := by
  rw [resolventForm, resolvent_eq_deltaFun hρ hσ ht, form_deltaFun_vec_sqrt hρ hσ,
    show (∑ i, ∑ j, (((deltaEigen hρ.1 hσ.1 (i, j) + t)⁻¹ * hσ.1.eigenvalues j
        * overlapWeight hρ.1 hσ.1 i j : ℝ) : ℂ))
      = ((∑ i, ∑ j, (deltaEigen hρ.1 hσ.1 (i, j) + t)⁻¹ * hσ.1.eigenvalues j
        * overlapWeight hρ.1 hσ.1 i j : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_re, resolventSum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hbj : hσ.1.eigenvalues j = 0
  · simp [deltaEigen, hbj]
  · have hbpos : 0 < hσ.1.eigenvalues j := (hσ.eigenvalues_nonneg j).lt_of_ne (Ne.symm hbj)
    have hden : 0 < hρ.1.eigenvalues i + hσ.1.eigenvalues j * t := by
      have h1 := hρ.eigenvalues_nonneg i
      nlinarith [mul_pos hbpos ht]
    simp only [deltaEigen, ite_eq_right hbj]
    field_simp

end Delta

/-! ## The contraction of a channel at a reference state -/

section Contraction

variable {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} {σ : Matrix ι ι ℂ}

/-- `V(X) := Φ†(X (Φσ)^{-1/2}) σ^{1/2}`. -/
noncomputable def contractionMap (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (σ : Matrix ι ι ℂ)
    (hΦσ : (Φ σ).IsHermitian) : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun X := hsAdjoint Φ (X * invSqrt hΦσ) * sqrt σ
  map_add' X Y := by rw [Matrix.add_mul, map_add, Matrix.add_mul]
  map_smul' c X := by
    rw [RingHom.id_apply, Matrix.smul_mul, LinearMap.map_smul, Matrix.smul_mul]

theorem contractionMap_apply (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (σ : Matrix ι ι ℂ)
    (hΦσ : (Φ σ).IsHermitian) (X : Matrix κ κ ℂ) :
    contractionMap Φ σ hΦσ X = hsAdjoint Φ (X * invSqrt hΦσ) * sqrt σ := rfl

/-- The adjoint of the contraction, `Z ↦ Φ(Z σ^{1/2}) (Φσ)^{-1/2}`. -/
noncomputable def contractionAdjointMap (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (σ : Matrix ι ι ℂ) (hΦσ : (Φ σ).IsHermitian) : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun Z := Φ (Z * sqrt σ) * invSqrt hΦσ
  map_add' Z W := by rw [Matrix.add_mul, map_add, Matrix.add_mul]
  map_smul' c Z := by
    rw [RingHom.id_apply, Matrix.smul_mul, LinearMap.map_smul, Matrix.smul_mul]

theorem contractionAdjointMap_apply (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (σ : Matrix ι ι ℂ)
    (hΦσ : (Φ σ).IsHermitian) (Z : Matrix ι ι ℂ) :
    contractionAdjointMap Φ σ hΦσ Z = Φ (Z * sqrt σ) * invSqrt hΦσ := rfl

theorem hsAdjoint_contractionMap (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (σ : Matrix ι ι ℂ)
    (hΦσ : (Φ σ).IsHermitian) :
    hsAdjoint (contractionMap Φ σ hΦσ) = contractionAdjointMap Φ σ hΦσ := by
  refine (hsAdjoint_unique _ _ fun Z X => ?_).symm
  have hR : (invSqrt hΦσ)ᴴ = invSqrt hΦσ := invSqrt_isHermitian hΦσ
  have hS : (sqrt σ)ᴴ = sqrt σ := sqrt_conjTranspose σ
  calc hsInner (contractionAdjointMap Φ σ hΦσ Z) X
      = ((invSqrt hΦσ)ᴴ * (Φ (Z * sqrt σ))ᴴ * X).trace := by
        rw [contractionAdjointMap_apply, hsInner, Matrix.conjTranspose_mul]
    _ = ((Φ (Z * sqrt σ))ᴴ * (X * invSqrt hΦσ)).trace := by
        rw [hR, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, Matrix.mul_assoc]
    _ = star (hsInner (X * invSqrt hΦσ) (Φ (Z * sqrt σ))) := by
        rw [hsInner_conj, hsInner]
    _ = star (hsInner (hsAdjoint Φ (X * invSqrt hΦσ)) (Z * sqrt σ)) := by
        rw [hsInner_hsAdjoint]
    _ = ((sqrt σ)ᴴ * Zᴴ * hsAdjoint Φ (X * invSqrt hΦσ)).trace := by
        rw [hsInner_conj, hsInner, Matrix.conjTranspose_mul]
    _ = hsInner Z (contractionMap Φ σ hΦσ X) := by
        rw [hS, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle, hsInner, contractionMap_apply,
          Matrix.mul_assoc]

/-- The contraction as a matrix on the vectorized spaces. -/
noncomputable def contraction (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (σ : Matrix ι ι ℂ)
    (hΦσ : (Φ σ).IsHermitian) : Matrix (ι × ι) (κ × κ) ℂ :=
  vecOf (contractionMap Φ σ hΦσ)

theorem contraction_mulVec_vec (hΦσ : (Φ σ).IsHermitian) (X : Matrix κ κ ℂ) :
    contraction Φ σ hΦσ *ᵥ vec X = vec (contractionMap Φ σ hΦσ X) :=
  vecOf_mulVec _ X

theorem conjTranspose_contraction_mulVec_vec (hΦσ : (Φ σ).IsHermitian) (Z : Matrix ι ι ℂ) :
    (contraction Φ σ hΦσ)ᴴ *ᵥ vec Z = vec (Φ (Z * sqrt σ) * invSqrt hΦσ) := by
  rw [contraction, ← vecOf_hsAdjoint, hsAdjoint_contractionMap, vecOf_mulVec]
  rfl

/-- HMPB Lemma 4.1: `V (Φσ)^{1/2} = σ^{1/2}`. -/
theorem contraction_mulVec_vec_sqrt (hΦ : IsChannel Φ) (hσ : σ.PosSemidef) :
    contraction Φ σ (hΦ.cp.posSemidef hσ).1 *ᵥ vec (sqrt (Φ σ)) = vec (sqrt σ) := by
  rw [contraction_mulVec_vec, contractionMap_apply, sqrt_mul_invSqrt (hΦ.cp.posSemidef hσ),
    hΦ.hsAdjoint_supportProj_mul_sqrt hσ]

/-- HMPB (4.2): `V† σ^{1/2} = (Φσ)^{1/2}`. -/
theorem conjTranspose_contraction_mulVec_vec_sqrt (hΦ : IsChannel Φ) (hσ : σ.PosSemidef) :
    (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ *ᵥ vec (sqrt σ) = vec (sqrt (Φ σ)) := by
  rw [conjTranspose_contraction_mulVec_vec, sqrt_mul_self hσ]
  exact congrArg vec (mul_invSqrt (hΦ.cp.posSemidef hσ))

omit [DecidableEq ι] [DecidableEq κ] in
private theorem form_conjTranspose_mul_self {p q : Type} [Fintype p] [Fintype q]
    (V : Matrix p q ℂ) (u : q → ℂ) :
    star u ⬝ᵥ ((Vᴴ * V) *ᵥ u) = star (V *ᵥ u) ⬝ᵥ (V *ᵥ u) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]

/-- The Kadison–Schwarz estimate behind contractivity of `V`. -/
theorem hsInner_contractionMap_le (hΦ : IsChannel Φ) (hσ : σ.PosSemidef) (X : Matrix κ κ ℂ) :
    0 ≤ hsInner X X - hsInner (contractionMap Φ σ (hΦ.cp.posSemidef hσ).1 X)
      (contractionMap Φ σ (hΦ.cp.posSemidef hσ).1 X) := by
  have hΦσ := hΦ.cp.posSemidef hσ
  have hstar := conjTranspose_map_of_posSemidef (fun M hM => hΦ.cp.posSemidef hM)
  set S : Matrix ι ι ℂ := sqrt σ with hSdef
  set R : Matrix κ κ ℂ := invSqrt hΦσ.1 with hRdef
  set Z : Matrix κ κ ℂ := X * R with hZdef
  set Y : Matrix ι ι ℂ := hsAdjoint Φ Z with hYdef
  have hSh : Sᴴ = S := sqrt_conjTranspose σ
  have hRh : Rᴴ = R := invSqrt_isHermitian hΦσ.1
  have hSch : (hsAdjoint Φ (Zᴴ * Z) - Yᴴ * Y).PosSemidef := hΦ.hsAdjoint_schwarz Z
  have he1 : hsInner (Y * S) (Y * S) = (S * (Yᴴ * Y) * S).trace := by
    rw [hsInner, Matrix.conjTranspose_mul, hSh]
    simp only [Matrix.mul_assoc]
  have hSDS : (S * hsAdjoint Φ (Zᴴ * Z) * S).trace = (Xᴴ * X * supportProj hΦσ.1).trace := by
    calc (S * hsAdjoint Φ (Zᴴ * Z) * S).trace
        = (hsAdjoint Φ (Zᴴ * Z) * (S * S)).trace := by
          rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
      _ = (Zᴴ * Z * Φ σ).trace := by
          rw [hSdef, sqrt_mul_self hσ, trace_hsAdjoint_mul hstar]
      _ = (Xᴴ * X * (R * Φ σ * R)).trace := by
          rw [hZdef, Matrix.conjTranspose_mul, hRh,
            show R * Xᴴ * (X * R) * Φ σ = R * (Xᴴ * X * R * Φ σ) by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (Xᴴ * X * supportProj hΦσ.1).trace := by
          rw [hRdef, invSqrt_mul_self_mul_invSqrt hΦσ]
  have hpos1 : 0 ≤ (S * (hsAdjoint Φ (Zᴴ * Z) - Yᴴ * Y) * S).trace := by
    have h := hSch.conjTranspose_mul_mul_same S
    rw [hSh] at h
    exact h.trace_nonneg
  have hpos2 : 0 ≤ (Xᴴ * X * (1 - supportProj hΦσ.1)).trace :=
    trace_mul_nonneg (Matrix.posSemidef_conjTranspose_mul_self X)
      (posSemidef_one_sub_supportProj hΦσ.1)
  have hkey : hsInner X X - hsInner (Y * S) (Y * S)
      = (Xᴴ * X * (1 - supportProj hΦσ.1)).trace
        + (S * (hsAdjoint Φ (Zᴴ * Z) - Yᴴ * Y) * S).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.trace_sub, hSDS, he1, hsInner]
    ring
  rw [contractionMap_apply, ← hRdef, ← hZdef, ← hYdef, ← hSdef, hkey]
  exact add_nonneg hpos2 hpos1

/-- HMPB Lemma 4.2: `V` is a contraction. -/
theorem contraction_contractive (hΦ : IsChannel Φ) (hσ : σ.PosSemidef) :
    ((1 : Matrix (κ × κ) (κ × κ) ℂ)
      - (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ
        * contraction Φ σ (hΦ.cp.posSemidef hσ).1).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨Matrix.isHermitian_one.sub (Matrix.posSemidef_conjTranspose_mul_self _).isHermitian,
      fun w => ?_⟩
  have hvec : vec (Matrix.of fun k l => w (k, l)) = w := rfl
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, form_conjTranspose_mul_self,
    ← hvec, star_vec_dotProduct_vec, contraction_mulVec_vec, star_vec_dotProduct_vec]
  exact hsInner_contractionMap_le hΦ hσ _

omit [DecidableEq ι] [DecidableEq κ] in
private theorem form_conj_mul {p q : Type} [Fintype p] [Fintype q] (M : Matrix p p ℂ)
    (V : Matrix p q ℂ) (u : q → ℂ) :
    star u ⬝ᵥ ((Vᴴ * M * V) *ᵥ u) = star (V *ᵥ u) ⬝ᵥ (M *ᵥ (V *ᵥ u)) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_conjTranspose, star_star]

variable {ρ : Matrix ι ι ℂ}

set_option linter.unusedVariables false in
/-- HMPB Lemma 4.2, eq. (4.3): `V† Δ V ≤ Δ'`. The support inclusion is not consumed: the
compression `σ^{1/2} σ⁻¹ σ^{1/2} = σ^0` is bounded by `1` on its own. -/
theorem posSemidef_Delta_sub_conj (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : SuppLE ρ σ) :
    (Delta (hΦ.cp.posSemidef hσ).1 (Φ ρ)
      - (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ * Delta hσ.1 ρ
        * contraction Φ σ (hΦ.cp.posSemidef hσ).1).PosSemidef := by
  have hΦσ : (Φ σ).PosSemidef := hΦ.cp.posSemidef hσ
  have hstar := conjTranspose_map_of_posSemidef (fun M hM => hΦ.cp.posSemidef hM)
  have hDelta := Delta_posSemidef hρ hσ
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun w => ?_⟩
  · exact (Delta_posSemidef (hΦ.cp.posSemidef hρ) hΦσ).isHermitian.sub
      (hDelta.conjTranspose_mul_mul_same _).isHermitian
  set X : Matrix κ κ ℂ := Matrix.of fun k l => w (k, l) with hXdef
  have hvec : vec X = w := rfl
  set R : Matrix κ κ ℂ := invSqrt hΦσ.1 with hRdef
  set S : Matrix ι ι ℂ := sqrt σ with hSdef
  set Y : Matrix ι ι ℂ := hsAdjoint Φ (X * R) with hYdef
  have hRh : Rᴴ = R := invSqrt_isHermitian hΦσ.1
  have hSh : Sᴴ = S := sqrt_conjTranspose σ
  have hZZ : (X * R) * (X * R)ᴴ = X * pinv hΦσ.1 * Xᴴ := by
    rw [Matrix.conjTranspose_mul, hRh, hRdef, pinv_eq_invSqrt_mul_invSqrt hΦσ]
    simp only [Matrix.mul_assoc]
  have hI : star w ⬝ᵥ (Delta hΦσ.1 (Φ ρ) *ᵥ w)
      = (ρ * hsAdjoint Φ ((X * R) * (X * R)ᴴ)).trace := by
    calc star w ⬝ᵥ (Delta hΦσ.1 (Φ ρ) *ᵥ w) = (Xᴴ * (Φ ρ * X * pinv hΦσ.1)).trace := by
          rw [← hvec, Delta_mulVec_vec, star_vec_dotProduct_vec, hsInner]
      _ = (X * pinv hΦσ.1 * Xᴴ * Φ ρ).trace := by
          rw [show Xᴴ * (Φ ρ * X * pinv hΦσ.1) = Xᴴ * Φ ρ * (X * pinv hΦσ.1) by
            simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]
      _ = (ρ * hsAdjoint Φ ((X * R) * (X * R)ᴴ)).trace := by
          rw [Matrix.trace_mul_comm ρ, trace_hsAdjoint_mul hstar, hZZ]
  have hII : star w ⬝ᵥ (((contraction Φ σ hΦσ.1)ᴴ * Delta hσ.1 ρ
      * contraction Φ σ hΦσ.1) *ᵥ w) = (ρ * (Y * supportProj hσ.1 * Yᴴ)).trace := by
    rw [form_conj_mul, ← hvec, contraction_mulVec_vec, contractionMap_apply, ← hRdef, ← hSdef,
      ← hYdef, Delta_mulVec_vec, star_vec_dotProduct_vec, hsInner, Matrix.conjTranspose_mul, hSh,
      show S * Yᴴ * (ρ * (Y * S) * pinv hσ.1) = S * Yᴴ * (ρ * Y * S * pinv hσ.1) by
        simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,
      show ρ * Y * S * pinv hσ.1 * (S * Yᴴ) = ρ * Y * (sqrt σ * pinv hσ.1 * sqrt σ) * Yᴴ by
        rw [hSdef]; simp only [Matrix.mul_assoc],
      sqrt_mul_pinv_mul_sqrt hσ]
    simp only [Matrix.mul_assoc]
  have hA : (0 : ℂ) ≤ (ρ * (hsAdjoint Φ ((X * R) * (X * R)ᴴ) - Y * Yᴴ)).trace :=
    trace_mul_nonneg hρ (hΦ.hsAdjoint_schwarz' (X * R))
  have hB : (0 : ℂ) ≤ (ρ * (Y * (1 - supportProj hσ.1) * Yᴴ)).trace :=
    trace_mul_nonneg hρ ((posSemidef_one_sub_supportProj hσ.1).mul_mul_conjTranspose_same Y)
  have hexpA : (ρ * (hsAdjoint Φ ((X * R) * (X * R)ᴴ) - Y * Yᴴ)).trace
      = (ρ * hsAdjoint Φ ((X * R) * (X * R)ᴴ)).trace - (ρ * (Y * Yᴴ)).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub]
  have hexpB : (ρ * (Y * (1 - supportProj hσ.1) * Yᴴ)).trace
      = (ρ * (Y * Yᴴ)).trace - (ρ * (Y * supportProj hσ.1 * Yᴴ)).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]
  calc (0 : ℂ) ≤ (ρ * (hsAdjoint Φ ((X * R) * (X * R)ᴴ) - Y * Yᴴ)).trace
        + (ρ * (Y * (1 - supportProj hσ.1) * Yᴴ)).trace := add_nonneg hA hB
    _ = star w ⬝ᵥ ((Delta hΦσ.1 (Φ ρ) - (contraction Φ σ hΦσ.1)ᴴ * Delta hσ.1 ρ
          * contraction Φ σ hΦσ.1) *ᵥ w) := by
        rw [Matrix.sub_mulVec, dotProduct_sub, hI, hII, hexpA, hexpB]
        ring

/-- Lemma 12(c): the resolvent form is monotone under channels. -/
theorem resolventForm_map_le (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : SuppLE ρ σ) {t : ℝ} (ht : 0 < t) :
    resolventForm (hΦ.cp.posSemidef hσ).1 (Φ ρ) t ≤ resolventForm hσ.1 ρ t := by
  have hΦσ : (Φ σ).PosSemidef := hΦ.cp.posSemidef hσ
  have hpsd := posSemidef_resolvent_compare (contraction_contractive hΦ hσ)
    (Delta_posSemidef hρ hσ) (Delta_posSemidef (hΦ.cp.posSemidef hρ) hΦσ)
    (posSemidef_Delta_sub_conj hΦ hρ hσ h) ht
  have hkey := PosSemidef.re_form_nonneg hpsd (vec (sqrt (Φ σ)))
  have hVw := contraction_mulVec_vec_sqrt hΦ hσ
  have hnorm : star (vec (sqrt (Φ σ))) ⬝ᵥ vec (sqrt (Φ σ))
      - star (vec (sqrt σ)) ⬝ᵥ vec (sqrt σ) = 0 := by
    rw [star_vec_dotProduct_vec, star_vec_dotProduct_vec, hsInner, hsInner, sqrt_conjTranspose,
      sqrt_conjTranspose, sqrt_mul_self hΦσ, sqrt_mul_self hσ, hΦ.tp σ, sub_self]
  have hform : star (vec (sqrt (Φ σ))) ⬝ᵥ
      (((t : ℂ) • ((contraction Φ σ hΦσ.1)ᴴ * (Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹
          * contraction Φ σ hΦσ.1)
        + (1 - (contraction Φ σ hΦσ.1)ᴴ * contraction Φ σ hΦσ.1)
        - (t : ℂ) • (Delta hΦσ.1 (Φ ρ) + (t : ℂ) • 1)⁻¹) *ᵥ vec (sqrt (Φ σ)))
      = (t : ℂ) * (star (vec (sqrt σ)) ⬝ᵥ ((Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ)))
        + (star (vec (sqrt (Φ σ))) ⬝ᵥ vec (sqrt (Φ σ))
          - star (vec (sqrt σ)) ⬝ᵥ vec (sqrt σ))
        - (t : ℂ) * (star (vec (sqrt (Φ σ))) ⬝ᵥ
            ((Delta hΦσ.1 (Φ ρ) + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt (Φ σ)))) := by
    simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, form_conj_mul, form_conjTranspose_mul_self, Matrix.one_mulVec,
      hVw]
  rw [hform, hnorm, add_zero, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    sub_nonneg] at hkey
  exact le_of_mul_le_mul_left hkey ht

/-- Lemma 14: equality of the forms is an operator identity on the reference vector. -/
theorem resolvent_transfer_of_eq (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : SuppLE ρ σ) {t : ℝ} (ht : 0 < t)
    (heq : resolventForm (hΦ.cp.posSemidef hσ).1 (Φ ρ) t = resolventForm hσ.1 ρ t) :
    (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ
        *ᵥ ((Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ))
      = (Delta (hΦ.cp.posSemidef hσ).1 (Φ ρ) + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt (Φ σ)) := by
  have hΦσ : (Φ σ).PosSemidef := hΦ.cp.posSemidef hσ
  have hpsd := posSemidef_resolvent_compare (contraction_contractive hΦ hσ)
    (Delta_posSemidef hρ hσ) (Delta_posSemidef (hΦ.cp.posSemidef hρ) hΦσ)
    (posSemidef_Delta_sub_conj hΦ hρ hσ h) ht
  have hVw := contraction_mulVec_vec_sqrt hΦ hσ
  have hVadj := conjTranspose_contraction_mulVec_vec_sqrt hΦ hσ
  have hnorm : star (vec (sqrt (Φ σ))) ⬝ᵥ vec (sqrt (Φ σ))
      - star (vec (sqrt σ)) ⬝ᵥ vec (sqrt σ) = 0 := by
    rw [star_vec_dotProduct_vec, star_vec_dotProduct_vec, hsInner, hsInner, sqrt_conjTranspose,
      sqrt_conjTranspose, sqrt_mul_self hΦσ, sqrt_mul_self hσ, hΦ.tp σ, sub_self]
  have hform : star (vec (sqrt (Φ σ))) ⬝ᵥ
      (((t : ℂ) • ((contraction Φ σ hΦσ.1)ᴴ * (Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹
          * contraction Φ σ hΦσ.1)
        + (1 - (contraction Φ σ hΦσ.1)ᴴ * contraction Φ σ hΦσ.1)
        - (t : ℂ) • (Delta hΦσ.1 (Φ ρ) + (t : ℂ) • 1)⁻¹) *ᵥ vec (sqrt (Φ σ)))
      = (t : ℂ) * (star (vec (sqrt σ)) ⬝ᵥ ((Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ)))
        + (star (vec (sqrt (Φ σ))) ⬝ᵥ vec (sqrt (Φ σ))
          - star (vec (sqrt σ)) ⬝ᵥ vec (sqrt σ))
        - (t : ℂ) * (star (vec (sqrt (Φ σ))) ⬝ᵥ
            ((Delta hΦσ.1 (Φ ρ) + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt (Φ σ)))) := by
    simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, form_conj_mul, form_conjTranspose_mul_self, Matrix.one_mulVec,
      hVw]
  have hre : (star (vec (sqrt (Φ σ))) ⬝ᵥ
      (((t : ℂ) • ((contraction Φ σ hΦσ.1)ᴴ * (Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹
          * contraction Φ σ hΦσ.1)
        + (1 - (contraction Φ σ hΦσ.1)ᴴ * contraction Φ σ hΦσ.1)
        - (t : ℂ) • (Delta hΦσ.1 (Φ ρ) + (t : ℂ) • 1)⁻¹) *ᵥ vec (sqrt (Φ σ)))).re = 0 := by
    rw [hform, hnorm, add_zero, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    rw [show (star (vec (sqrt σ)) ⬝ᵥ ((Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ))).re
      = resolventForm hσ.1 ρ t from rfl,
      show (star (vec (sqrt (Φ σ))) ⬝ᵥ ((Delta hΦσ.1 (Φ ρ) + (t : ℂ) • 1)⁻¹
        *ᵥ vec (sqrt (Φ σ)))).re = resolventForm hΦσ.1 (Φ ρ) t from rfl, heq, sub_self]
  have hzero := PosSemidef.mulVec_eq_zero_of_form hpsd
    (w := vec (sqrt (Φ σ)))
    (by rw [← PosSemidef.form_ofReal_re hpsd, hre, Complex.ofReal_zero])
  have hexp : ((t : ℂ) • ((contraction Φ σ hΦσ.1)ᴴ * (Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹
          * contraction Φ σ hΦσ.1)
        + (1 - (contraction Φ σ hΦσ.1)ᴴ * contraction Φ σ hΦσ.1)
        - (t : ℂ) • (Delta hΦσ.1 (Φ ρ) + (t : ℂ) • 1)⁻¹) *ᵥ vec (sqrt (Φ σ))
      = (t : ℂ) • ((contraction Φ σ hΦσ.1)ᴴ
            *ᵥ ((Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ)))
        - (t : ℂ) • ((Delta hΦσ.1 (Φ ρ) + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt (Φ σ))) := by
    simp only [add_mulVec, sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ← Matrix.mulVec_mulVec, hVw, hVadj]
    abel
  rw [hexp, sub_eq_zero] at hzero
  exact smul_right_injective _ (by exact_mod_cast ne_of_gt ht : (t : ℂ) ≠ 0) hzero

end Contraction

end Anamnesis
