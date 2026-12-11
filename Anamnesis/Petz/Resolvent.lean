module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Resolvent operator inequalities

Quadratic-form proofs of the two operator inequalities the monotonicity route needs for the
resolvent family `phi_t (x) = -x / (x + t) = -1 + t (x + t)⁻¹`, `t > 0`.

`Anamnesis.posSemidef_inv_sub_inv` is antitonicity of the inverse, `0 < P ≤ Q → Q⁻¹ ≤ P⁻¹`, and
`Anamnesis.posSemidef_resolvent_jensen` is the operator Jensen inequality for a contraction `V`,
`t (Vᴴ X V + t)⁻¹ ≤ t Vᴴ (X + t)⁻¹ V + (1 - Vᴴ V)`. The additive term `1 - Vᴴ V` is exactly
`phi_t (0) = 0` at work, and `Anamnesis.exists_not_posSemidef_resolvent_jensen_of_no_defect` shows
that without it the inequality is false for `x ↦ (x + t)⁻¹`, which does not vanish at `0`.
Both come from Cauchy–Schwarz for the form of a positive semidefinite matrix,
`Anamnesis.PosSemidef.norm_form_sq_le`, and neither imports the operator norm on matrices.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder MatrixOrder

namespace Anamnesis

section Form

variable {p : Type} [Fintype p]

/-- Conjugate symmetry of the sesquilinear form of a Hermitian matrix. -/
private theorem star_form {Z : Matrix p p ℂ} (hZ : Z.IsHermitian) (u v : p → ℂ) :
    star (star u ⬝ᵥ (Z *ᵥ v)) = star v ⬝ᵥ (Z *ᵥ u) := by
  rw [← star_dotProduct_star, star_star, star_mulVec, hZ.eq, dotProduct_mulVec]

/-- The form of a Hermitian matrix at a single vector is real. -/
private theorem form_im {Z : Matrix p p ℂ} (hZ : Z.IsHermitian) (u : p → ℂ) :
    (star u ⬝ᵥ (Z *ᵥ u)).im = 0 :=
  Complex.conj_eq_iff_im.mp (star_form hZ u u)

/-- The form of a positive semidefinite matrix is the real number that is its real part. -/
theorem PosSemidef.form_ofReal_re {M : Matrix p p ℂ} (hM : M.PosSemidef) (x : p → ℂ) :
    (((star x ⬝ᵥ (M *ᵥ x)).re : ℝ) : ℂ) = star x ⬝ᵥ (M *ᵥ x) :=
  Complex.conj_eq_iff_re.mp (star_form hM.1 x x)

/-- The real part of the form of a positive semidefinite matrix is nonnegative. -/
theorem PosSemidef.re_form_nonneg {M : Matrix p p ℂ} (hM : M.PosSemidef) (x : p → ℂ) :
    0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re :=
  (Complex.nonneg_iff.mp (hM.dotProduct_mulVec_nonneg x)).1

/-- A matrix over `ℂ` is positive semidefinite exactly when it is Hermitian and the real part of
its form is nonnegative. -/
theorem posSemidef_iff_re_form_nonneg {Z : Matrix p p ℂ} :
    Z.PosSemidef ↔ Z.IsHermitian ∧ ∀ u : p → ℂ, 0 ≤ (star u ⬝ᵥ (Z *ᵥ u)).re := by
  refine ⟨fun h => ⟨h.1, PosSemidef.re_form_nonneg h⟩, fun ⟨hZ, h⟩ => ?_⟩
  exact .of_dotProduct_mulVec_nonneg hZ fun x => Complex.nonneg_iff.mpr ⟨h x, (form_im hZ x).symm⟩

/-- A positive semidefinite matrix annihilates any vector on which its form vanishes. -/
theorem PosSemidef.mulVec_eq_zero_of_form {M : Matrix p p ℂ} (hM : M.PosSemidef) {w : p → ℂ}
    (h : star w ⬝ᵥ (M *ᵥ w) = 0) : M *ᵥ w = 0 :=
  (hM.dotProduct_mulVec_zero_iff (x := w)).mp h

/-- Expansion of the form of a matrix at a linear combination of two vectors. -/
private theorem form_sub_smul {Z : Matrix p p ℂ} (u v : p → ℂ) (β γ : ℂ) :
    star (β • u - γ • v) ⬝ᵥ (Z *ᵥ (β • u - γ • v))
      = (starRingEnd ℂ β) * β * (star u ⬝ᵥ (Z *ᵥ u))
        - (starRingEnd ℂ β) * γ * (star u ⬝ᵥ (Z *ᵥ v))
        - (starRingEnd ℂ γ) * β * (star v ⬝ᵥ (Z *ᵥ u))
        + (starRingEnd ℂ γ) * γ * (star v ⬝ᵥ (Z *ᵥ v)) := by
  simp only [mulVec_sub, mulVec_smul, star_sub, star_smul, sub_dotProduct, dotProduct_sub,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, RCLike.star_def]
  ring

/-- The scalar step of Cauchy–Schwarz: nonnegativity of the expanded form at the optimal
combination bounds the squared norm. -/
private theorem cs_of_expand {a b : ℝ} {z : ℂ} (hbpos : 0 < b)
    (hE : (0 : ℂ) ≤ (b : ℂ) * (b : ℂ) * (a : ℂ) - (b : ℂ) * (starRingEnd ℂ z) * z
      - z * (b : ℂ) * (starRingEnd ℂ z) + z * (starRingEnd ℂ z) * (b : ℂ)) :
    ‖z‖ ^ 2 ≤ a * b := by
  have hzz : (starRingEnd ℂ) z * z = ((‖z‖ : ℝ) : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have h2 : ((b : ℂ) * (b : ℂ) * (a : ℂ) - (b : ℂ) * (starRingEnd ℂ z) * z
      - z * (b : ℂ) * (starRingEnd ℂ z) + z * (starRingEnd ℂ z) * (b : ℂ))
      = ((b * b * a - b * ‖z‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    linear_combination (-(b : ℂ)) * hzz
  rw [h2] at hE
  have h3 : (0 : ℝ) ≤ b * b * a - b * ‖z‖ ^ 2 := by
    exact_mod_cast (Complex.nonneg_iff.mp hE).1
  nlinarith

/-- Cauchy–Schwarz for the form of a positive semidefinite matrix. -/
theorem PosSemidef.norm_form_sq_le {Z : Matrix p p ℂ} (hZ : Z.PosSemidef) (u v : p → ℂ) :
    ‖star u ⬝ᵥ (Z *ᵥ v)‖ ^ 2 ≤ (star u ⬝ᵥ (Z *ᵥ u)).re * (star v ⬝ᵥ (Z *ᵥ v)).re := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, star u ⬝ᵥ (Z *ᵥ u) = (a : ℂ) :=
    ⟨_, (PosSemidef.form_ofReal_re hZ u).symm⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, star v ⬝ᵥ (Z *ᵥ v) = (b : ℂ) :=
    ⟨_, (PosSemidef.form_ofReal_re hZ v).symm⟩
  have hbnn : 0 ≤ b := by
    have := PosSemidef.re_form_nonneg hZ v
    rwa [hb, Complex.ofReal_re] at this
  rw [ha, hb, Complex.ofReal_re, Complex.ofReal_re]
  rcases eq_or_lt_of_le hbnn with hb0 | hbpos
  · have h0 : star v ⬝ᵥ (Z *ᵥ v) = 0 := by rw [hb, ← hb0, Complex.ofReal_zero]
    rw [(hZ.dotProduct_mulVec_zero_iff (x := v)).mp h0]
    simp [← hb0]
  · refine cs_of_expand hbpos ?_
    have hE := hZ.dotProduct_mulVec_nonneg ((b : ℂ) • u - (starRingEnd ℂ (star u ⬝ᵥ Z *ᵥ v)) • v)
    rwa [form_sub_smul, (star_form hZ.1 u v).symm, ha, hb, Complex.conj_ofReal,
      Complex.conj_conj] at hE

end Form

section Inverse

variable {p : Type} [Fintype p] [DecidableEq p]

/-- Cauchy–Schwarz between a positive definite form and its inverse form. -/
theorem PosDef.norm_dotProduct_sq_le {Z : Matrix p p ℂ} (hZ : Z.PosDef) (u v : p → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ (star u ⬝ᵥ (Z *ᵥ u)).re * (star v ⬝ᵥ (Z⁻¹ *ᵥ v)).re := by
  have hdet : IsUnit Z.det := (Matrix.isUnit_iff_isUnit_det Z).mp hZ.isUnit
  have hZv : Z *ᵥ (Z⁻¹ *ᵥ v) = v := by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec]
  have hsym : star (Z⁻¹ *ᵥ v) ⬝ᵥ v = star v ⬝ᵥ (Z⁻¹ *ᵥ v) := by
    rw [star_mulVec, hZ.inv.isHermitian.eq, ← dotProduct_mulVec]
  have h := PosSemidef.norm_form_sq_le hZ.posSemidef u (Z⁻¹ *ᵥ v)
  rwa [hZv, hsym] at h

/-- Shifting a positive semidefinite matrix by a positive multiple of the identity gives a
positive definite matrix. -/
theorem posDef_add_smul_one {X : Matrix p p ℂ} (hX : X.PosSemidef) {t : ℝ} (ht : 0 < t) :
    (X + (t : ℂ) • (1 : Matrix p p ℂ)).PosDef := by
  have hone : ((t : ℂ) • (1 : Matrix p p ℂ)).PosSemidef :=
    Matrix.PosSemidef.smul Matrix.PosSemidef.one (by exact_mod_cast ht.le)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (hX.1.add hone.1) fun x hx => ?_
  have hsplit : star x ⬝ᵥ ((X + (t : ℂ) • (1 : Matrix p p ℂ)) *ᵥ x)
      = star x ⬝ᵥ (X *ᵥ x) + (t : ℂ) * (star x ⬝ᵥ x) := by
    simp [add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul]
  rw [hsplit]
  refine add_pos_of_nonneg_of_pos (hX.dotProduct_mulVec_nonneg x) (mul_pos ?_ ?_)
  · exact_mod_cast ht
  · exact Matrix.dotProduct_star_self_pos_iff.mpr hx

/-- Operator antitonicity of the inverse: `0 < P ≤ Q` implies `Q⁻¹ ≤ P⁻¹`. -/
theorem posSemidef_inv_sub_inv {P Q : Matrix p p ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    (h : (Q - P).PosSemidef) : (P⁻¹ - Q⁻¹).PosSemidef := by
  refine posSemidef_iff_re_form_nonneg.mpr
    ⟨hP.inv.isHermitian.sub hQ.inv.isHermitian, fun x => ?_⟩
  have hsplit : star x ⬝ᵥ ((P⁻¹ - Q⁻¹) *ᵥ x)
      = star x ⬝ᵥ (P⁻¹ *ᵥ x) - star x ⬝ᵥ (Q⁻¹ *ᵥ x) := by
    simp [sub_mulVec, dotProduct_sub]
  rw [hsplit, Complex.sub_re, sub_nonneg]
  have hdet : IsUnit Q.det := (Matrix.isUnit_iff_isUnit_det Q).mp hQ.isUnit
  obtain ⟨u, hu, hu'⟩ : ∃ u, Q *ᵥ u = x ∧ Q⁻¹ *ᵥ x = u :=
    ⟨Q⁻¹ *ᵥ x, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec], rfl⟩
  have hxQ : star x ⬝ᵥ (Q⁻¹ *ᵥ x) = star u ⬝ᵥ (Q *ᵥ u) := by
    rw [hu', ← hu, star_mulVec, hQ.isHermitian.eq, ← dotProduct_mulVec]
  rw [hxQ]
  have hqnn : 0 ≤ (star u ⬝ᵥ (Q *ᵥ u)).re := PosSemidef.re_form_nonneg hQ.posSemidef u
  have hrnn : 0 ≤ (star x ⬝ᵥ (P⁻¹ *ᵥ x)).re := PosSemidef.re_form_nonneg hP.inv.posSemidef x
  have hPQ : (star u ⬝ᵥ (P *ᵥ u)).re ≤ (star u ⬝ᵥ (Q *ᵥ u)).re := by
    have hd := PosSemidef.re_form_nonneg h u
    rw [show star u ⬝ᵥ ((Q - P) *ᵥ u) = star u ⬝ᵥ (Q *ᵥ u) - star u ⬝ᵥ (P *ᵥ u) by
      simp [sub_mulVec, dotProduct_sub], Complex.sub_re, sub_nonneg] at hd
    exact hd
  have hcs := PosDef.norm_dotProduct_sq_le hP u x
  rw [show star u ⬝ᵥ x = star u ⬝ᵥ (Q *ᵥ u) by rw [hu],
    show ‖star u ⬝ᵥ (Q *ᵥ u)‖ ^ 2 = (star u ⬝ᵥ (Q *ᵥ u)).re ^ 2 by
      conv_lhs => rw [← PosSemidef.form_ofReal_re hQ.posSemidef u]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]] at hcs
  nlinarith [PosSemidef.re_form_nonneg hP.posSemidef u]

end Inverse

section Resolvent

variable {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- Cauchy–Schwarz in two real dimensions. -/
private theorem two_dim_cauchy {a₁ a₂ b₁ b₂ : ℝ} (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    a₁ * b₁ + a₂ * b₂ ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  calc a₁ * b₁ + a₂ * b₂ = Real.sqrt ((a₁ * b₁ + a₂ * b₂) ^ 2) :=
        (Real.sqrt_sq (by positivity)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)])

/-- The scalar inequality behind the resolvent Jensen inequality. -/
private theorem resolvent_scalar {α β α' β' t : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hα' : 0 ≤ α') (hβ' : 0 ≤ β') (ht : 0 < t)
    (h : α + t * β ≤ Real.sqrt (α * α') + Real.sqrt (β * β')) :
    t * (α + t * β) ≤ t * α' + β' := by
  have htne : t ≠ 0 := ne_of_gt ht
  have hS : (0 : ℝ) ≤ α + t * β := by positivity
  have hT : (0 : ℝ) ≤ α' + β' / t := by positivity
  have e₁ : Real.sqrt α * Real.sqrt α' = Real.sqrt (α * α') := (Real.sqrt_mul hα α').symm
  have e₂ : Real.sqrt (t * β) * Real.sqrt (β' / t) = Real.sqrt (β * β') := by
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have hcs := two_dim_cauchy (Real.sqrt_nonneg α) (Real.sqrt_nonneg (t * β))
    (Real.sqrt_nonneg α') (Real.sqrt_nonneg (β' / t))
  rw [e₁, e₂, Real.sq_sqrt hα, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ t * β), Real.sq_sqrt hα',
    Real.sq_sqrt (by positivity : (0 : ℝ) ≤ β' / t)] at hcs
  have hmain : α + t * β ≤ Real.sqrt (α + t * β) * Real.sqrt (α' + β' / t) := h.trans hcs
  have hle : α + t * β ≤ α' + β' / t := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (α + t * β)) with h0 | hpos
    · have hz : α + t * β = 0 := by
        rw [← Real.sq_sqrt hS, ← h0]
        ring
      linarith
    · have hstep : Real.sqrt (α + t * β) * Real.sqrt (α + t * β)
          ≤ Real.sqrt (α + t * β) * Real.sqrt (α' + β' / t) := by
        rw [Real.mul_self_sqrt hS]
        exact hmain
      have h1 := le_of_mul_le_mul_left hstep hpos
      nlinarith [Real.sq_sqrt hS, Real.sq_sqrt hT, Real.sqrt_nonneg (α' + β' / t)]
  calc t * (α + t * β) ≤ t * (α' + β' / t) := by nlinarith
    _ = t * α' + β' := by field_simp

omit [DecidableEq p] [DecidableEq q] in
/-- The form of a conjugated matrix is the form of the matrix at the conjugated vectors. -/
private theorem form_conj_mul {Z : Matrix p p ℂ} (V : Matrix p q ℂ) (y x : q → ℂ) :
    star y ⬝ᵥ ((Vᴴ * Z * V) *ᵥ x) = star (V *ᵥ y) ⬝ᵥ (Z *ᵥ (V *ᵥ x)) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]

omit [DecidableEq p] [DecidableEq q] in
/-- The form of `Vᴴ V` is the Euclidean form at the conjugated vectors. -/
private theorem form_conjTranspose_mul_self (V : Matrix p q ℂ) (y x : q → ℂ) :
    star y ⬝ᵥ ((Vᴴ * V) *ᵥ x) = star (V *ᵥ y) ⬝ᵥ (V *ᵥ x) := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]

/-- The quadratic form of the resolvent Jensen inequality, with the three matrices abstracted:
`A` is the shifted matrix, `C` the defect of the contraction, and `B = Vᴴ A V + t C`. -/
private theorem jensen_form_le {V : Matrix p q ℂ} {A : Matrix p p ℂ} {B C : Matrix q q ℂ}
    {t : ℝ} (ht : 0 < t) (hA : A.PosDef) (hB : B.PosDef) (hC : C.PosSemidef)
    (hone : (1 : Matrix q q ℂ) = Vᴴ * V + C) (hBsplit : B = Vᴴ * A * V + (t : ℂ) • C)
    (x : q → ℂ) :
    t * (star x ⬝ᵥ (B⁻¹ *ᵥ x)).re
      ≤ t * (star (V *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ (V *ᵥ x))).re + (star x ⬝ᵥ (C *ᵥ x)).re := by
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit
  obtain ⟨y, hy, hy'⟩ : ∃ y, B *ᵥ y = x ∧ B⁻¹ *ᵥ x = y :=
    ⟨B⁻¹ *ᵥ x, by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, one_mulVec], rfl⟩
  have hkey : star x ⬝ᵥ (B⁻¹ *ᵥ x) = star y ⬝ᵥ (B *ᵥ y) := by
    rw [hy', ← hy, star_mulVec, hB.isHermitian.eq, ← dotProduct_mulVec]
  have hBy : star y ⬝ᵥ (B *ᵥ y)
      = star (V *ᵥ y) ⬝ᵥ (A *ᵥ (V *ᵥ y)) + (t : ℂ) * (star y ⬝ᵥ (C *ᵥ y)) := by
    rw [hBsplit]
    simp only [add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      form_conj_mul]
  have hyx : star y ⬝ᵥ x = star (V *ᵥ y) ⬝ᵥ (V *ᵥ x) + star y ⬝ᵥ (C *ᵥ x) := by
    conv_lhs => rw [← one_mulVec x, hone]
    rw [add_mulVec, dotProduct_add, form_conjTranspose_mul_self]
  have hchain : (star (V *ᵥ y) ⬝ᵥ (A *ᵥ (V *ᵥ y))).re + t * (star y ⬝ᵥ (C *ᵥ y)).re
      ≤ Real.sqrt ((star (V *ᵥ y) ⬝ᵥ (A *ᵥ (V *ᵥ y))).re
            * (star (V *ᵥ x) ⬝ᵥ (A⁻¹ *ᵥ (V *ᵥ x))).re)
        + Real.sqrt ((star y ⬝ᵥ (C *ᵥ y)).re * (star x ⬝ᵥ (C *ᵥ x)).re) := by
    have hre : (star (V *ᵥ y) ⬝ᵥ (A *ᵥ (V *ᵥ y))).re + t * (star y ⬝ᵥ (C *ᵥ y)).re
        = (star y ⬝ᵥ x).re := by
      rw [← hy, hBy, Complex.add_re, Complex.re_ofReal_mul]
    rw [hre, hyx, Complex.add_re]
    refine add_le_add ?_ ?_
    · calc (star (V *ᵥ y) ⬝ᵥ (V *ᵥ x)).re ≤ ‖star (V *ᵥ y) ⬝ᵥ (V *ᵥ x)‖ := Complex.re_le_norm _
        _ = Real.sqrt (‖star (V *ᵥ y) ⬝ᵥ (V *ᵥ x)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (PosDef.norm_dotProduct_sq_le hA _ _)
    · calc (star y ⬝ᵥ (C *ᵥ x)).re ≤ ‖star y ⬝ᵥ (C *ᵥ x)‖ := Complex.re_le_norm _
        _ = Real.sqrt (‖star y ⬝ᵥ (C *ᵥ x)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (PosSemidef.norm_form_sq_le hC y x)
  have hfin := resolvent_scalar (PosSemidef.re_form_nonneg hA.posSemidef (V *ᵥ y))
    (PosSemidef.re_form_nonneg hC y) (PosSemidef.re_form_nonneg hA.inv.posSemidef (V *ᵥ x))
    (PosSemidef.re_form_nonneg hC x) ht hchain
  rw [hkey, hBy, Complex.add_re, Complex.re_ofReal_mul]
  exact hfin

/-- The resolvent operator Jensen inequality for a contraction `V`:
`t (Vᴴ X V + t)⁻¹ ≤ t Vᴴ (X + t)⁻¹ V + (1 - Vᴴ V)`. -/
theorem posSemidef_resolvent_jensen {V : Matrix p q ℂ} (hV : (1 - Vᴴ * V).PosSemidef)
    {X : Matrix p p ℂ} (hX : X.PosSemidef) {t : ℝ} (ht : 0 < t) :
    ((t : ℂ) • (Vᴴ * (X + (t : ℂ) • 1)⁻¹ * V) + (1 - Vᴴ * V)
      - (t : ℂ) • (Vᴴ * X * V + (t : ℂ) • 1)⁻¹).PosSemidef := by
  have htC : (0 : ℂ) ≤ (t : ℂ) := by exact_mod_cast ht.le
  have hA : (X + (t : ℂ) • (1 : Matrix p p ℂ)).PosDef := posDef_add_smul_one hX ht
  have hB : (Vᴴ * X * V + (t : ℂ) • (1 : Matrix q q ℂ)).PosDef :=
    posDef_add_smul_one (hX.conjTranspose_mul_mul_same V) ht
  have hone : (1 : Matrix q q ℂ) = Vᴴ * V + ((1 : Matrix q q ℂ) - Vᴴ * V) := by abel
  have hBsplit : Vᴴ * X * V + (t : ℂ) • (1 : Matrix q q ℂ)
      = Vᴴ * (X + (t : ℂ) • (1 : Matrix p p ℂ)) * V
        + (t : ℂ) • ((1 : Matrix q q ℂ) - Vᴴ * V) := by
    simp [Matrix.add_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  refine posSemidef_iff_re_form_nonneg.mpr ⟨?_, fun x => ?_⟩
  · refine (Matrix.IsHermitian.add ?_ hV.1).sub ?_
    · exact (Matrix.PosSemidef.smul (hA.inv.posSemidef.conjTranspose_mul_mul_same V) htC).1
    · exact (Matrix.PosSemidef.smul hB.inv.posSemidef htC).1
  · have hform : star x ⬝ᵥ (((t : ℂ) • (Vᴴ * (X + (t : ℂ) • 1)⁻¹ * V) + (1 - Vᴴ * V)
        - (t : ℂ) • (Vᴴ * X * V + (t : ℂ) • 1)⁻¹) *ᵥ x)
        = (t : ℂ) * (star (V *ᵥ x) ⬝ᵥ ((X + (t : ℂ) • (1 : Matrix p p ℂ))⁻¹ *ᵥ (V *ᵥ x)))
          + star x ⬝ᵥ (((1 : Matrix q q ℂ) - Vᴴ * V) *ᵥ x)
          - (t : ℂ) * (star x ⬝ᵥ ((Vᴴ * X * V + (t : ℂ) • (1 : Matrix q q ℂ))⁻¹ *ᵥ x)) := by
      simp only [add_mulVec, sub_mulVec, dotProduct_add, dotProduct_sub, Matrix.smul_mulVec,
        dotProduct_smul, smul_eq_mul, form_conj_mul]
    rw [hform, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      sub_nonneg]
    exact jensen_form_le ht hA hB hV hone hBsplit x

/-- The defect term `1 - Vᴴ V` cannot be dropped: for `x ↦ (x + t)⁻¹`, which does not vanish at
`0`, the operator Jensen inequality fails at the contraction `V = 0`. -/
theorem exists_not_posSemidef_resolvent_jensen_of_no_defect [Nonempty q] {t : ℝ} (ht : 0 < t) :
    ∃ (V : Matrix p q ℂ) (X : Matrix p p ℂ), (1 - Vᴴ * V).PosSemidef ∧ X.PosSemidef ∧
      ¬ ((t : ℂ) • (Vᴴ * (X + (t : ℂ) • 1)⁻¹ * V)
          - (t : ℂ) • (Vᴴ * X * V + (t : ℂ) • 1)⁻¹).PosSemidef := by
  have hz : (0 : Matrix p q ℂ)ᴴ * (0 : Matrix p p ℂ) * (0 : Matrix p q ℂ)
      = (0 : Matrix q q ℂ) := by simp
  refine ⟨0, 0, by simpa using Matrix.PosSemidef.one, Matrix.PosSemidef.zero, fun hcon => ?_⟩
  have hB : ((0 : Matrix p q ℂ)ᴴ * (0 : Matrix p p ℂ) * (0 : Matrix p q ℂ)
      + (t : ℂ) • (1 : Matrix q q ℂ))⁻¹.PosDef :=
    (posDef_add_smul_one (hz ▸ Matrix.PosSemidef.zero) ht).inv
  have htC : (0 : ℂ) < (t : ℂ) := by exact_mod_cast ht
  rw [show (t : ℂ) • ((0 : Matrix p q ℂ)ᴴ * ((0 : Matrix p p ℂ) + (t : ℂ) • 1)⁻¹
      * (0 : Matrix p q ℂ)) = 0 by simp, zero_sub] at hcon
  have hd := hcon.diag_nonneg (i := Classical.arbitrary q)
  have hp := (Matrix.PosDef.smul hB htC).diag_pos (i := Classical.arbitrary q)
  rw [Matrix.neg_apply] at hd
  exact absurd (lt_of_lt_of_le hp (neg_nonneg.mp hd)) (lt_irrefl 0)

/-- The resolvent Jensen inequality combined with antitonicity of the inverse: a dominating
`Y ≥ Vᴴ X V` may be substituted on the right. -/
theorem posSemidef_resolvent_compare {V : Matrix p q ℂ} (hV : (1 - Vᴴ * V).PosSemidef)
    {X : Matrix p p ℂ} (hX : X.PosSemidef) {Y : Matrix q q ℂ} (hY : Y.PosSemidef)
    (hXY : (Y - Vᴴ * X * V).PosSemidef) {t : ℝ} (ht : 0 < t) :
    ((t : ℂ) • (Vᴴ * (X + (t : ℂ) • 1)⁻¹ * V) + (1 - Vᴴ * V)
      - (t : ℂ) • (Y + (t : ℂ) • 1)⁻¹).PosSemidef := by
  have htC : (0 : ℂ) ≤ (t : ℂ) := by exact_mod_cast ht.le
  have hB : (Vᴴ * X * V + (t : ℂ) • (1 : Matrix q q ℂ)).PosDef :=
    posDef_add_smul_one (hX.conjTranspose_mul_mul_same V) ht
  have hQ : (Y + (t : ℂ) • (1 : Matrix q q ℂ)).PosDef := posDef_add_smul_one hY ht
  have hsub : (Y + (t : ℂ) • (1 : Matrix q q ℂ)
      - (Vᴴ * X * V + (t : ℂ) • (1 : Matrix q q ℂ))).PosSemidef := by
    rw [show Y + (t : ℂ) • (1 : Matrix q q ℂ) - (Vᴴ * X * V + (t : ℂ) • (1 : Matrix q q ℂ))
      = Y - Vᴴ * X * V by abel]
    exact hXY
  have h2 := Matrix.PosSemidef.smul (posSemidef_inv_sub_inv hB hQ hsub) htC
  have h1 := posSemidef_resolvent_jensen hV hX ht
  rw [show (t : ℂ) • (Vᴴ * (X + (t : ℂ) • 1)⁻¹ * V) + (1 - Vᴴ * V)
      - (t : ℂ) • (Y + (t : ℂ) • 1)⁻¹
      = ((t : ℂ) • (Vᴴ * (X + (t : ℂ) • 1)⁻¹ * V) + (1 - Vᴴ * V)
          - (t : ℂ) • (Vᴴ * X * V + (t : ℂ) • 1)⁻¹)
        + (t : ℂ) • ((Vᴴ * X * V + (t : ℂ) • 1)⁻¹ - (Y + (t : ℂ) • 1)⁻¹) by
    rw [smul_sub]; abel]
  exact h1.add h2

end Resolvent

end Anamnesis
