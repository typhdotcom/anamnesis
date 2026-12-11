module

public import Anamnesis.Adjoint
public import Anamnesis.Channel
public import Anamnesis.Petz.Modular
public import Anamnesis.Quantum.Matrix
public import Anamnesis.Spectral
public import Anamnesis.Support
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# From the resolvent identity to the Petz fixed point

The equality case of monotonicity is transferred from the resolvent family to the individual
spectral projections of the relative modular operators, and from there to the Petz map.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

/-! ## Finite spectral separation -/

/-- A family indexed by a finite set of nonnegative reals whose resolvent combinations vanish for
every positive parameter is identically zero. -/
theorem eq_zero_of_forall_sum_inv_add_smul {S : Finset ℝ} (hS : ∀ x ∈ S, 0 ≤ x) {n : Type}
    (v : ℝ → n → ℂ)
    (h : ∀ t : ℝ, 0 < t → ∑ x ∈ S, ((x + t : ℝ) : ℂ)⁻¹ • v x = 0) : ∀ x ∈ S, v x = 0 := by
  intro x hx
  funext i
  set w : ℝ → ℂ := fun y => v y i with hw
  set p : Polynomial ℂ :=
    ∑ y ∈ S, Polynomial.C (w y) * ∏ z ∈ S.erase y, (Polynomial.C (z : ℂ) + Polynomial.X) with hp
  have heval : ∀ u : ℂ, p.eval u = ∑ y ∈ S, w y * ∏ z ∈ S.erase y, ((z : ℂ) + u) := by
    intro u
    rw [hp]
    simp [Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have hroot : ∀ t : ℝ, 0 < t → p.eval ((t : ℝ) : ℂ) = 0 := by
    intro t ht
    have hne : ∀ y ∈ S, ((y : ℂ) + (t : ℂ)) ≠ 0 := by
      intro y hy
      have : (0 : ℝ) < y + t := by have := hS y hy; linarith
      rw [show ((y : ℂ) + (t : ℂ)) = ((y + t : ℝ) : ℂ) by push_cast; ring]
      exact_mod_cast ne_of_gt this
    have hsplit : ∀ y ∈ S, (w y * ∏ z ∈ S.erase y, ((z : ℂ) + (t : ℂ)))
        = ((y + t : ℝ) : ℂ)⁻¹ * w y * ∏ z ∈ S, ((z : ℂ) + (t : ℂ)) := by
      intro y hy
      have hyt : ((y + t : ℝ) : ℂ) = (y : ℂ) + (t : ℂ) := by push_cast; ring
      rw [← Finset.prod_erase_mul S _ hy, hyt,
        show ((y : ℂ) + (t : ℂ))⁻¹ * w y
            * ((∏ z ∈ S.erase y, ((z : ℂ) + (t : ℂ))) * ((y : ℂ) + (t : ℂ)))
          = (((y : ℂ) + (t : ℂ))⁻¹ * ((y : ℂ) + (t : ℂ)))
            * (w y * ∏ z ∈ S.erase y, ((z : ℂ) + (t : ℂ))) by ring,
        inv_mul_cancel₀ (hne y hy), one_mul]
    rw [heval, Finset.sum_congr rfl hsplit, ← Finset.sum_mul]
    have hzero : ∑ y ∈ S, ((y + t : ℝ) : ℂ)⁻¹ * w y = 0 := by
      have := congrFun (h t ht) i
      simpa [hw, Finset.sum_apply, smul_eq_mul] using this
    rw [hzero, zero_mul]
  have hpz : p = 0 :=
    Polynomial.eq_zero_of_infinite_isRoot p
      (Set.infinite_of_injective_forall_mem (α := Set.Ioi (0 : ℝ))
        (f := fun t : Set.Ioi (0 : ℝ) => ((t : ℝ) : ℂ))
        (fun a b hab => Subtype.ext (by
          have : ((a : ℝ) : ℂ) = ((b : ℝ) : ℂ) := hab
          exact_mod_cast this))
        (fun t => hroot (t : ℝ) t.2))
  have hfin : p.eval (-(x : ℂ)) = 0 := by rw [hpz, Polynomial.eval_zero]
  rw [heval] at hfin
  have honly : ∀ y ∈ S, y ≠ x → w y * ∏ z ∈ S.erase y, ((z : ℂ) + -(x : ℂ)) = 0 := by
    intro y _ hyx
    have hmem : x ∈ S.erase y := Finset.mem_erase.mpr ⟨fun hc => hyx hc.symm, hx⟩
    rw [Finset.prod_eq_zero hmem (by ring), mul_zero]
  rw [Finset.sum_eq_single_of_mem x hx honly] at hfin
  have hprod : (∏ z ∈ S.erase x, ((z : ℂ) + -(x : ℂ))) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun z hz => ?_
    have hzx : z ≠ x := (Finset.mem_erase.mp hz).1
    rw [show ((z : ℂ) + -(x : ℂ)) = ((z - x : ℝ) : ℂ) by push_cast; ring]
    exact_mod_cast sub_ne_zero.mpr hzx
  exact (mul_eq_zero.mp hfin).resolve_right hprod

/-! ## The spectral set of the two relative modular operators -/

section Spectrum

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The union of the spectra of two relative modular operators. -/
noncomputable def spectralSet {A B : Matrix ι ι ℂ} {A' B' : Matrix κ κ ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (hA' : A'.IsHermitian) (hB' : B'.IsHermitian) : Finset ℝ :=
  Finset.image (deltaEigen hA hB) Finset.univ ∪ Finset.image (deltaEigen hA' hB') Finset.univ

variable {A B : Matrix ι ι ℂ} {A' B' : Matrix κ κ ℂ}

theorem image_deltaEigen_subset_spectralSet (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA' : A'.IsHermitian) (hB' : B'.IsHermitian) :
    Finset.image (deltaEigen hA hB) Finset.univ ⊆ spectralSet hA hB hA' hB' :=
  Finset.subset_union_left

theorem image_deltaEigen_subset_spectralSet' (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hA' : A'.IsHermitian) (hB' : B'.IsHermitian) :
    Finset.image (deltaEigen hA' hB') Finset.univ ⊆ spectralSet hA hB hA' hB' :=
  Finset.subset_union_right

theorem nonneg_of_mem_spectralSet (hA : A.PosSemidef) (hB : B.PosSemidef) (hA' : A'.PosSemidef)
    (hB' : B'.PosSemidef) {x : ℝ} (hx : x ∈ spectralSet hA.1 hB.1 hA'.1 hB'.1) : 0 ≤ x := by
  rcases Finset.mem_union.mp hx with hm | hm
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm
    exact deltaEigen_nonneg hA hB p
  · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm
    exact deltaEigen_nonneg hA' hB' p

end Spectrum

/-! ## Transfer of the spectral projections -/

section Transfer

private theorem star_mulVec_dotProduct {p q : Type} [Fintype p] [Fintype q] (M : Matrix p q ℂ)
    (u : q → ℂ) (z : p → ℂ) : star (M *ᵥ u) ⬝ᵥ z = star u ⬝ᵥ (Mᴴ *ᵥ z) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec]

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} {ρ σ : Matrix ι ι ℂ}

/-- The adjoint of the contraction transfers each spectral projection of the relative modular
operator, evaluated at the reference vector. -/
theorem conjTranspose_contraction_mulVec_deltaProj (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef)
    (hres : ∀ t : ℝ, 0 < t →
      (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ
          *ᵥ ((Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ))
        = (Delta (hΦ.cp.posSemidef hσ).1 (Φ ρ) + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt (Φ σ)))
    (x : ℝ) :
    (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ *ᵥ (deltaProj hρ.1 hσ.1 x *ᵥ vec (sqrt σ))
      = deltaProj (hΦ.cp.posSemidef hρ).1 (hΦ.cp.posSemidef hσ).1 x *ᵥ vec (sqrt (Φ σ)) := by
  classical
  have hΦσ : (Φ σ).PosSemidef := hΦ.cp.posSemidef hσ
  have hΦρ : (Φ ρ).PosSemidef := hΦ.cp.posSemidef hρ
  set V := contraction Φ σ hΦσ.1
  set S := spectralSet hρ.1 hσ.1 hΦρ.1 hΦσ.1 with hS
  by_cases hx : x ∈ S
  · have hsum : ∀ t : ℝ, 0 < t → ∑ y ∈ S, ((y + t : ℝ) : ℂ)⁻¹ •
        (Vᴴ *ᵥ (deltaProj hρ.1 hσ.1 y *ᵥ vec (sqrt σ))
          - deltaProj hΦρ.1 hΦσ.1 y *ᵥ vec (sqrt (Φ σ))) = 0 := by
      intro t ht
      have h1 : (Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ)
          = ∑ y ∈ S, ((y + t : ℝ) : ℂ)⁻¹ • (deltaProj hρ.1 hσ.1 y *ᵥ vec (sqrt σ)) := by
        rw [resolvent_eq_deltaFun hρ hσ ht, hS,
          deltaFun_eq_sum_deltaProj_of_subset hρ.1 hσ.1
            (image_deltaEigen_subset_spectralSet hρ.1 hσ.1 hΦρ.1 hΦσ.1) _,
          Matrix.sum_mulVec]
        exact Finset.sum_congr rfl fun y _ => by
          rw [Matrix.smul_mulVec, Complex.ofReal_inv]
      have h2 : (Delta hΦσ.1 (Φ ρ) + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt (Φ σ))
          = ∑ y ∈ S, ((y + t : ℝ) : ℂ)⁻¹ • (deltaProj hΦρ.1 hΦσ.1 y *ᵥ vec (sqrt (Φ σ))) := by
        rw [resolvent_eq_deltaFun hΦρ hΦσ ht, hS,
          deltaFun_eq_sum_deltaProj_of_subset hΦρ.1 hΦσ.1
            (image_deltaEigen_subset_spectralSet' hρ.1 hσ.1 hΦρ.1 hΦσ.1) _,
          Matrix.sum_mulVec]
        exact Finset.sum_congr rfl fun y _ => by
          rw [Matrix.smul_mulVec, Complex.ofReal_inv]
      have h3 := hres t ht
      rw [h1, Matrix.mulVec_sum, h2] at h3
      simp only [Matrix.mulVec_smul] at h3
      rw [Finset.sum_congr rfl fun y _ => smul_sub (((y + t : ℝ) : ℂ)⁻¹) _ _,
        Finset.sum_sub_distrib, h3, sub_self]
    have hzero := eq_zero_of_forall_sum_inv_add_smul
      (fun y hy => nonneg_of_mem_spectralSet hρ hσ hΦρ hΦσ (hS ▸ hy)) _ hsum x hx
    rwa [sub_eq_zero] at hzero
  · have hx1 : x ∉ Finset.image (deltaEigen hρ.1 hσ.1) Finset.univ := fun hc =>
      hx (image_deltaEigen_subset_spectralSet hρ.1 hσ.1 hΦρ.1 hΦσ.1 hc)
    have hx2 : x ∉ Finset.image (deltaEigen hΦρ.1 hΦσ.1) Finset.univ := fun hc =>
      hx (image_deltaEigen_subset_spectralSet' hρ.1 hσ.1 hΦρ.1 hΦσ.1 hc)
    rw [deltaProj_eq_zero_of_not_mem hρ.1 hσ.1 hx1, deltaProj_eq_zero_of_not_mem hΦρ.1 hΦσ.1 hx2,
      Matrix.zero_mulVec, Matrix.zero_mulVec, Matrix.mulVec_zero]

/-- The contraction transfers each spectral projection of the image relative modular operator
back to the reference vector. -/
theorem contraction_mulVec_deltaProj (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hres : ∀ t : ℝ, 0 < t →
      (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ
          *ᵥ ((Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ))
        = (Delta (hΦ.cp.posSemidef hσ).1 (Φ ρ) + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt (Φ σ)))
    (x : ℝ) :
    contraction Φ σ (hΦ.cp.posSemidef hσ).1
        *ᵥ (deltaProj (hΦ.cp.posSemidef hρ).1 (hΦ.cp.posSemidef hσ).1 x *ᵥ vec (sqrt (Φ σ)))
      = deltaProj hρ.1 hσ.1 x *ᵥ vec (sqrt σ) := by
  have hΦσ : (Φ σ).PosSemidef := hΦ.cp.posSemidef hσ
  have hΦρ : (Φ ρ).PosSemidef := hΦ.cp.posSemidef hρ
  set V := contraction Φ σ hΦσ.1
  set E := deltaProj hρ.1 hσ.1 x
  set F := deltaProj hΦρ.1 hΦσ.1 x
  set ξ := vec (sqrt σ)
  set w := vec (sqrt (Φ σ))
  set y := E *ᵥ ξ with hy
  set u := Vᴴ *ᵥ y with hu
  have hi : u = F *ᵥ w := conjTranspose_contraction_mulVec_deltaProj hΦ hρ hσ hres x
  have hVw : V *ᵥ w = ξ := contraction_mulVec_vec_sqrt hΦ hσ
  have hEh : Eᴴ = E := deltaProj_isHermitian hρ.1 hσ.1 x
  have hFh : Fᴴ = F := deltaProj_isHermitian hΦρ.1 hΦσ.1 x
  have hEE : E * E = E := deltaProj_mul_self hρ.1 hσ.1 x
  have hFF : F * F = F := deltaProj_mul_self hΦρ.1 hΦσ.1 x
  have hnorm : star u ⬝ᵥ u = star y ⬝ᵥ y := by
    have e1 : star u ⬝ᵥ u = star w ⬝ᵥ (F *ᵥ w) := by
      rw [hi, star_mulVec_dotProduct, hFh, Matrix.mulVec_mulVec, hFF]
    have e2 : star u ⬝ᵥ w = star w ⬝ᵥ (F *ᵥ w) := by
      rw [hi, star_mulVec_dotProduct, hFh]
    have e3 : star u ⬝ᵥ w = star y ⬝ᵥ ξ := by
      rw [hu, star_mulVec_dotProduct, Matrix.conjTranspose_conjTranspose, hVw]
    have e4 : star y ⬝ᵥ ξ = star ξ ⬝ᵥ (E *ᵥ ξ) := by
      rw [hy, star_mulVec_dotProduct, hEh]
    have e5 : star y ⬝ᵥ y = star ξ ⬝ᵥ (E *ᵥ ξ) := by
      rw [hy, star_mulVec_dotProduct, hEh, Matrix.mulVec_mulVec, hEE]
    rw [e1, ← e2, e3, e4, ← e5]
  have ha : star (V *ᵥ u) ⬝ᵥ (V *ᵥ u) = star u ⬝ᵥ ((Vᴴ * V) *ᵥ u) := by
    rw [star_mulVec_dotProduct, Matrix.mulVec_mulVec]
  have hb : star (V *ᵥ u) ⬝ᵥ y = star u ⬝ᵥ u := by
    rw [star_mulVec_dotProduct, ← hu]
  have hc : star y ⬝ᵥ (V *ᵥ u) = star u ⬝ᵥ u := by
    have hh := star_mulVec_dotProduct Vᴴ y u
    rw [Matrix.conjTranspose_conjTranspose, ← hu] at hh
    exact hh.symm
  have hexp : star (V *ᵥ u - y) ⬝ᵥ (V *ᵥ u - y)
      = star u ⬝ᵥ ((Vᴴ * V) *ᵥ u) - star u ⬝ᵥ u := by
    rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, ha, hb, hc,
      ← hnorm]
    ring
  have hcontr : (0 : ℂ) ≤ star u ⬝ᵥ (((1 : Matrix (κ × κ) (κ × κ) ℂ) - Vᴴ * V) *ᵥ u) :=
    (contraction_contractive hΦ hσ).dotProduct_mulVec_nonneg u
  have hle : star u ⬝ᵥ ((Vᴴ * V) *ᵥ u) - star u ⬝ᵥ u ≤ 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at hcontr
    exact sub_nonpos.mpr (sub_nonneg.mp hcontr)
  have h0 : star (V *ᵥ u - y) ⬝ᵥ (V *ᵥ u - y) = 0 :=
    le_antisymm (by rw [hexp]; exact hle) (dotProduct_star_self_nonneg _)
  have hd : V *ᵥ u - y = 0 := dotProduct_star_self_eq_zero.mp h0
  rw [hi, sub_eq_zero] at hd
  exact hd

/-! ## The canonical Petz identity at one square root -/

/-- The square-root transfer identity `Φ†((Φρ)^{1/2} (Φσ)^{-1/2}) σ^{1/2} = ρ^{1/2}`. -/
theorem hsAdjoint_sqrt_mul_invSqrt_mul_sqrt (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (h : SuppLE ρ σ)
    (hres : ∀ t : ℝ, 0 < t →
      (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ
          *ᵥ ((Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ))
        = (Delta (hΦ.cp.posSemidef hσ).1 (Φ ρ) + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt (Φ σ))) :
    hsAdjoint Φ (sqrt (Φ ρ) * invSqrt (hΦ.cp.posSemidef hσ).1) * sqrt σ = sqrt ρ := by
  have hΦσ : (Φ σ).PosSemidef := hΦ.cp.posSemidef hσ
  have hΦρ : (Φ ρ).PosSemidef := hΦ.cp.posSemidef hρ
  have hmap : SuppLE (Φ ρ) (Φ σ) := h.map (fun M hM => hΦ.cp.posSemidef hM) hρ hσ
  refine vec_injective ?_
  have key : vec (sqrt ρ) = contraction Φ σ hΦσ.1 *ᵥ vec (sqrt (Φ ρ)) := by
    rw [← deltaFun_sqrt_mulVec_vec_sqrt hρ hσ h, ← deltaFun_sqrt_mulVec_vec_sqrt hΦρ hΦσ hmap,
      deltaFun_eq_sum_deltaProj_of_subset hρ.1 hσ.1
        (image_deltaEigen_subset_spectralSet hρ.1 hσ.1 hΦρ.1 hΦσ.1) _,
      deltaFun_eq_sum_deltaProj_of_subset hΦρ.1 hΦσ.1
        (image_deltaEigen_subset_spectralSet' hρ.1 hσ.1 hΦρ.1 hΦσ.1) _,
      Matrix.sum_mulVec, Matrix.sum_mulVec, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul,
      contraction_mulVec_deltaProj hΦ hρ hσ hres x]
  rw [key, contraction_mulVec_vec, contractionMap_apply]

omit [Fintype ι] [DecidableEq ι] in
private theorem conjTranspose_invSqrt_mul_sqrt (hΦσ : (Φ σ).IsHermitian) :
    (invSqrt hΦσ * sqrt (Φ ρ))ᴴ = sqrt (Φ ρ) * invSqrt hΦσ := by
  rw [Matrix.conjTranspose_mul, sqrt_conjTranspose, invSqrt_isHermitian hΦσ]

omit [Fintype ι] [DecidableEq ι] in
private theorem invSqrt_mul_sqrt_mul_self (hΦρ : (Φ ρ).PosSemidef) (hΦσ : (Φ σ).IsHermitian) :
    invSqrt hΦσ * sqrt (Φ ρ) * (invSqrt hΦσ * sqrt (Φ ρ))ᴴ
      = invSqrt hΦσ * Φ ρ * invSqrt hΦσ := by
  rw [conjTranspose_invSqrt_mul_sqrt]
  calc invSqrt hΦσ * sqrt (Φ ρ) * (sqrt (Φ ρ) * invSqrt hΦσ)
      = invSqrt hΦσ * (sqrt (Φ ρ) * sqrt (Φ ρ)) * invSqrt hΦσ := by simp only [Matrix.mul_assoc]
    _ = invSqrt hΦσ * Φ ρ * invSqrt hΦσ := by rw [sqrt_mul_self hΦρ]

private theorem hsAdjoint_mul_supportProj (hσ : σ.PosSemidef) (hΦσ : (Φ σ).IsHermitian)
    (h17a : hsAdjoint Φ (sqrt (Φ ρ) * invSqrt hΦσ) * sqrt σ = sqrt ρ) :
    hsAdjoint Φ (sqrt (Φ ρ) * invSqrt hΦσ) * supportProj hσ.1 = sqrt ρ * invSqrt hσ.1 := by
  rw [← sqrt_mul_invSqrt hσ, ← Matrix.mul_assoc, h17a]

/-- The adjoint form of the square-root transfer identity. -/
theorem supportProj_mul_hsAdjoint_invSqrt_mul_sqrt (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (h : SuppLE ρ σ)
    (hres : ∀ t : ℝ, 0 < t →
      (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ
          *ᵥ ((Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ))
        = (Delta (hΦ.cp.posSemidef hσ).1 (Φ ρ) + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt (Φ σ))) :
    supportProj hσ.1 * hsAdjoint Φ (invSqrt (hΦ.cp.posSemidef hσ).1 * sqrt (Φ ρ))
      = invSqrt hσ.1 * sqrt ρ := by
  have hΦσ : (Φ σ).PosSemidef := hΦ.cp.posSemidef hσ
  have hstar := conjTranspose_map_of_posSemidef (fun M hM => hΦ.cp.posSemidef hM)
  have hb := hsAdjoint_mul_supportProj hσ hΦσ.1
    (hsAdjoint_sqrt_mul_invSqrt_mul_sqrt hΦ hρ hσ h hres)
  have hY : (sqrt (Φ ρ) * invSqrt hΦσ.1)ᴴ = invSqrt hΦσ.1 * sqrt (Φ ρ) := by
    rw [Matrix.conjTranspose_mul, invSqrt_isHermitian hΦσ.1, sqrt_conjTranspose]
  have hc : (hsAdjoint Φ (sqrt (Φ ρ) * invSqrt hΦσ.1) * supportProj hσ.1)ᴴ
      = supportProj hσ.1 * hsAdjoint Φ (invSqrt hΦσ.1 * sqrt (Φ ρ)) := by
    rw [Matrix.conjTranspose_mul, supportProj_isHermitian hσ.1,
      ← hsAdjoint_conjTranspose hstar, hY]
  have hd : (sqrt ρ * invSqrt hσ.1)ᴴ = invSqrt hσ.1 * sqrt ρ := by
    rw [Matrix.conjTranspose_mul, invSqrt_isHermitian hσ.1, sqrt_conjTranspose]
  rw [← hc, ← hd, hb]

private theorem compressed_adjoint_left (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ)
    (hΦσ : (Φ σ).IsHermitian)
    (h17b : supportProj hσ.1 * hsAdjoint Φ (invSqrt hΦσ * sqrt (Φ ρ)) = invSqrt hσ.1 * sqrt ρ) :
    supportProj hσ.1 * hsAdjoint Φ (invSqrt hΦσ * sqrt (Φ ρ)) * supportProj hσ.1
      = invSqrt hσ.1 * sqrt ρ := by
  rw [h17b, Matrix.mul_assoc, h.sqrt_mul_supportProj hρ hσ.1]

private theorem compressed_adjoint_right (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ)
    (hΦσ : (Φ σ).IsHermitian)
    (h17a : hsAdjoint Φ (sqrt (Φ ρ) * invSqrt hΦσ) * sqrt σ = sqrt ρ) :
    supportProj hσ.1 * hsAdjoint Φ (sqrt (Φ ρ) * invSqrt hΦσ) * supportProj hσ.1
      = sqrt ρ * invSqrt hσ.1 := by
  rw [Matrix.mul_assoc, hsAdjoint_mul_supportProj hσ hΦσ h17a, ← Matrix.mul_assoc,
    h.supportProj_mul_sqrt hρ hσ.1]

private theorem invSqrt_mul_sqrt_mul_sqrt_mul_invSqrt (hρ : ρ.PosSemidef) (hσ : σ.IsHermitian) :
    invSqrt hσ * sqrt ρ * (sqrt ρ * invSqrt hσ) = invSqrt hσ * ρ * invSqrt hσ := by
  calc invSqrt hσ * sqrt ρ * (sqrt ρ * invSqrt hσ)
      = invSqrt hσ * (sqrt ρ * sqrt ρ) * invSqrt hσ := by simp only [Matrix.mul_assoc]
    _ = invSqrt hσ * ρ * invSqrt hσ := by rw [sqrt_mul_self hρ]

/-! ## Multiplicativity of the compressed adjoint -/

/-- The compression of the adjoint of a channel by a Hermitian idempotent is a Schwarz map. -/
private theorem psd_compressed_schwarz (hΦ : IsChannel Φ) {P : Matrix ι ι ℂ} (hP : P.IsHermitian)
    (hPP : P * P = P) (hone : ((1 : Matrix ι ι ℂ) - P).PosSemidef) (Y : Matrix κ κ ℂ) :
    (P * hsAdjoint Φ (Y * Yᴴ) * P
      - (P * hsAdjoint Φ Y * P) * (P * hsAdjoint Φ Yᴴ * P)).PosSemidef := by
  have hstar := conjTranspose_map_of_posSemidef (fun M hM => hΦ.cp.posSemidef hM)
  have hYH : hsAdjoint Φ Yᴴ = (hsAdjoint Φ Y)ᴴ := hsAdjoint_conjTranspose hstar Y
  have hmid : (hsAdjoint Φ (Y * Yᴴ) - hsAdjoint Φ Y * P * (hsAdjoint Φ Y)ᴴ).PosSemidef := by
    have hid : hsAdjoint Φ (Y * Yᴴ) - hsAdjoint Φ Y * P * (hsAdjoint Φ Y)ᴴ
        = (hsAdjoint Φ (Y * Yᴴ) - hsAdjoint Φ Y * (hsAdjoint Φ Y)ᴴ)
          + hsAdjoint Φ Y * ((1 : Matrix ι ι ℂ) - P) * (hsAdjoint Φ Y)ᴴ := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
      abel
    rw [hid]
    exact (hΦ.hsAdjoint_schwarz' Y).add (hone.mul_mul_conjTranspose_same _)
  have hconj := hmid.conjTranspose_mul_mul_same P
  rw [hP] at hconj
  have hprod : (P * hsAdjoint Φ Y * P) * (P * (hsAdjoint Φ Y)ᴴ * P)
      = P * (hsAdjoint Φ Y * P * (hsAdjoint Φ Y)ᴴ) * P := by
    calc (P * hsAdjoint Φ Y * P) * (P * (hsAdjoint Φ Y)ᴴ * P)
        = P * hsAdjoint Φ Y * (P * P) * (hsAdjoint Φ Y)ᴴ * P := by simp only [Matrix.mul_assoc]
      _ = P * (hsAdjoint Φ Y * P * (hsAdjoint Φ Y)ᴴ) * P := by
          rw [hPP]
          simp only [Matrix.mul_assoc]
  have hexp : P * (hsAdjoint Φ (Y * Yᴴ) - hsAdjoint Φ Y * P * (hsAdjoint Φ Y)ᴴ) * P
      = P * hsAdjoint Φ (Y * Yᴴ) * P
        - (P * hsAdjoint Φ Y * P) * (P * hsAdjoint Φ Yᴴ * P) := by
    rw [hYH, hprod, Matrix.mul_sub, Matrix.sub_mul]
  rwa [hexp] at hconj

/-- The compressed adjoint sends `(Φσ)^{-1/2} Φρ (Φσ)^{-1/2}` to `σ^{-1/2} ρ σ^{-1/2}`. -/
private theorem compressed_adjoint_eq (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : SuppLE ρ σ) (hΦσ : (Φ σ).IsHermitian)
    (hres : ∀ t : ℝ, 0 < t →
      (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ
          *ᵥ ((Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ))
        = (Delta (hΦ.cp.posSemidef hσ).1 (Φ ρ) + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt (Φ σ))) :
    supportProj hσ.1 * hsAdjoint Φ (invSqrt hΦσ * Φ ρ * invSqrt hΦσ) * supportProj hσ.1
      = invSqrt hσ.1 * ρ * invSqrt hσ.1 := by
  have hΦρ : (Φ ρ).PosSemidef := hΦ.cp.posSemidef hρ
  have hmap : SuppLE (Φ ρ) (Φ σ) := h.map (fun M hM => hΦ.cp.posSemidef hM) hρ hσ
  have hstar := conjTranspose_map_of_posSemidef (fun M hM => hΦ.cp.posSemidef hM)
  have h17a : hsAdjoint Φ (sqrt (Φ ρ) * invSqrt hΦσ) * sqrt σ = sqrt ρ :=
    hsAdjoint_sqrt_mul_invSqrt_mul_sqrt hΦ hρ hσ h hres
  have h17b : supportProj hσ.1 * hsAdjoint Φ (invSqrt hΦσ * sqrt (Φ ρ)) = invSqrt hσ.1 * sqrt ρ :=
    supportProj_mul_hsAdjoint_invSqrt_mul_sqrt hΦ hρ hσ h hres
  have hD := psd_compressed_schwarz hΦ (supportProj_isHermitian hσ.1) (supportProj_mul_self hσ.1)
    (posSemidef_one_sub_supportProj hσ.1) (invSqrt hΦσ * sqrt (Φ ρ))
  rw [invSqrt_mul_sqrt_mul_self hΦρ hΦσ, conjTranspose_invSqrt_mul_sqrt hΦσ,
    compressed_adjoint_left hρ hσ h hΦσ h17b, compressed_adjoint_right hρ hσ h hΦσ h17a,
    invSqrt_mul_sqrt_mul_sqrt_mul_invSqrt hρ hσ.1] at hD
  rw [← sub_eq_zero]
  set X := hsAdjoint Φ (invSqrt hΦσ * Φ ρ * invSqrt hΦσ) with hXdef
  set D := supportProj hσ.1 * X * supportProj hσ.1 - invSqrt hσ.1 * ρ * invSqrt hσ.1 with hDdef
  have hPDP : supportProj hσ.1 * D * supportProj hσ.1 = D := by
    rw [hDdef, Matrix.mul_sub, Matrix.sub_mul]
    congr 1
    · calc supportProj hσ.1 * (supportProj hσ.1 * X * supportProj hσ.1) * supportProj hσ.1
          = supportProj hσ.1 * supportProj hσ.1 * X * (supportProj hσ.1 * supportProj hσ.1) := by
            simp only [Matrix.mul_assoc]
        _ = supportProj hσ.1 * X * supportProj hσ.1 := by rw [supportProj_mul_self hσ.1]
    · calc supportProj hσ.1 * (invSqrt hσ.1 * ρ * invSqrt hσ.1) * supportProj hσ.1
          = supportProj hσ.1 * invSqrt hσ.1 * ρ * (invSqrt hσ.1 * supportProj hσ.1) := by
            simp only [Matrix.mul_assoc]
        _ = invSqrt hσ.1 * ρ * invSqrt hσ.1 := by
            rw [supportProj_mul_invSqrt hσ.1, invSqrt_mul_supportProj hσ.1]
  have htr : (sqrt σ * D * sqrt σ).trace = 0 := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, sqrt_mul_self hσ, hDdef,
      Matrix.sub_mul, Matrix.trace_sub]
    have hinv : invSqrt hΦσ * Φ σ * invSqrt hΦσ = supportProj hΦσ :=
      invSqrt_mul_self_mul_invSqrt (hΦ.cp.posSemidef hσ)
    have t1 : (supportProj hσ.1 * X * supportProj hσ.1 * σ).trace = ρ.trace := by
      rw [show supportProj hσ.1 * X * supportProj hσ.1 * σ
            = supportProj hσ.1 * (X * (supportProj hσ.1 * σ)) by simp only [Matrix.mul_assoc],
        supportProj_mul hσ.1, Matrix.trace_mul_comm, Matrix.mul_assoc, mul_supportProj hσ.1,
        hXdef, trace_hsAdjoint_mul hstar,
        show invSqrt hΦσ * Φ ρ * invSqrt hΦσ * Φ σ
            = invSqrt hΦσ * (Φ ρ * invSqrt hΦσ * Φ σ) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm,
        show Φ ρ * invSqrt hΦσ * Φ σ * invSqrt hΦσ
            = Φ ρ * (invSqrt hΦσ * Φ σ * invSqrt hΦσ) by simp only [Matrix.mul_assoc],
        hinv, hmap.mul_supportProj hΦσ, hΦ.tp ρ]
    have t2 : (invSqrt hσ.1 * ρ * invSqrt hσ.1 * σ).trace = ρ.trace := by
      rw [show invSqrt hσ.1 * ρ * invSqrt hσ.1 * σ = invSqrt hσ.1 * (ρ * invSqrt hσ.1 * σ) by
            simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm,
        show ρ * invSqrt hσ.1 * σ * invSqrt hσ.1 = ρ * (invSqrt hσ.1 * σ * invSqrt hσ.1) by
            simp only [Matrix.mul_assoc],
        invSqrt_mul_self_mul_invSqrt hσ, h.mul_supportProj hσ.1]
    rw [t1, t2, sub_self]
  have hpsdS : (sqrt σ * D * sqrt σ).PosSemidef := by
    have hcs := hD.conjTranspose_mul_mul_same (sqrt σ)
    rwa [sqrt_conjTranspose] at hcs
  have hzero : sqrt σ * D * sqrt σ = 0 := hpsdS.trace_eq_zero_iff.mp htr
  have hz2 : invSqrt hσ.1 * (sqrt σ * D * sqrt σ) * invSqrt hσ.1 = 0 := by
    rw [hzero, Matrix.mul_zero, Matrix.zero_mul]
  rwa [show invSqrt hσ.1 * (sqrt σ * D * sqrt σ) * invSqrt hσ.1
        = invSqrt hσ.1 * sqrt σ * D * (sqrt σ * invSqrt hσ.1) by simp only [Matrix.mul_assoc],
    invSqrt_mul_sqrt hσ, sqrt_mul_invSqrt hσ, hPDP] at hz2

/-- Multiplicativity of the compressed adjoint at `a = (Φσ)^{-1/2} (Φρ)^{1/2}`. -/
theorem compressed_adjoint_multiplicative (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (h : SuppLE ρ σ)
    (hres : ∀ t : ℝ, 0 < t →
      (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ
          *ᵥ ((Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ))
        = (Delta (hΦ.cp.posSemidef hσ).1 (Φ ρ) + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt (Φ σ))) :
    let a := invSqrt (hΦ.cp.posSemidef hσ).1 * sqrt (Φ ρ)
    supportProj hσ.1 * hsAdjoint Φ (a * aᴴ) * supportProj hσ.1
      = (supportProj hσ.1 * hsAdjoint Φ a * supportProj hσ.1)
        * (supportProj hσ.1 * hsAdjoint Φ aᴴ * supportProj hσ.1) := by
  intro a
  have hΦσ : (Φ σ).PosSemidef := hΦ.cp.posSemidef hσ
  have hΦρ : (Φ ρ).PosSemidef := hΦ.cp.posSemidef hρ
  have ha : a = invSqrt hΦσ.1 * sqrt (Φ ρ) := rfl
  have h17a : hsAdjoint Φ (sqrt (Φ ρ) * invSqrt hΦσ.1) * sqrt σ = sqrt ρ :=
    hsAdjoint_sqrt_mul_invSqrt_mul_sqrt hΦ hρ hσ h hres
  have h17b : supportProj hσ.1 * hsAdjoint Φ (invSqrt hΦσ.1 * sqrt (Φ ρ))
      = invSqrt hσ.1 * sqrt ρ :=
    supportProj_mul_hsAdjoint_invSqrt_mul_sqrt hΦ hρ hσ h hres
  rw [ha, invSqrt_mul_sqrt_mul_self hΦρ hΦσ.1, conjTranspose_invSqrt_mul_sqrt hΦσ.1,
    compressed_adjoint_left hρ hσ h hΦσ.1 h17b, compressed_adjoint_right hρ hσ h hΦσ.1 h17a,
    invSqrt_mul_sqrt_mul_sqrt_mul_invSqrt hρ hσ.1]
  exact compressed_adjoint_eq hΦ hρ hσ h hΦσ.1 hres

/-! ## The Petz fixed point -/

/-- The Petz map at `σ` returns `ρ` from `Φ ρ` in the equality case. -/
theorem petzMap_apply_eq_of_resolvent (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : SuppLE ρ σ)
    (hres : ∀ t : ℝ, 0 < t →
      (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ
          *ᵥ ((Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ))
        = (Delta (hΦ.cp.posSemidef hσ).1 (Φ ρ) + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt (Φ σ))) :
    petzMap Φ σ (hΦ.cp.posSemidef hσ).1 (Φ ρ) = ρ := by
  have hΦσ : (Φ σ).PosSemidef := hΦ.cp.posSemidef hσ
  have h18 := compressed_adjoint_eq hΦ hρ hσ h hΦσ.1 hres
  rw [petzMap_apply]
  calc sqrt σ * hsAdjoint Φ (invSqrt hΦσ.1 * Φ ρ * invSqrt hΦσ.1) * sqrt σ
      = sqrt σ * (supportProj hσ.1 * hsAdjoint Φ (invSqrt hΦσ.1 * Φ ρ * invSqrt hΦσ.1)
          * supportProj hσ.1) * sqrt σ := by
        rw [show sqrt σ * (supportProj hσ.1
              * hsAdjoint Φ (invSqrt hΦσ.1 * Φ ρ * invSqrt hΦσ.1) * supportProj hσ.1) * sqrt σ
            = sqrt σ * supportProj hσ.1
              * hsAdjoint Φ (invSqrt hΦσ.1 * Φ ρ * invSqrt hΦσ.1)
              * (supportProj hσ.1 * sqrt σ) by simp only [Matrix.mul_assoc],
          sqrt_mul_supportProj hσ, supportProj_mul_sqrt hσ]
    _ = sqrt σ * (invSqrt hσ.1 * ρ * invSqrt hσ.1) * sqrt σ := by rw [h18]
    _ = ρ := by
        rw [show sqrt σ * (invSqrt hσ.1 * ρ * invSqrt hσ.1) * sqrt σ
              = sqrt σ * invSqrt hσ.1 * ρ * (invSqrt hσ.1 * sqrt σ) by simp only [Matrix.mul_assoc],
          sqrt_mul_invSqrt hσ, invSqrt_mul_sqrt hσ, h.supportProj_mul hσ.1 hρ.1,
          h.mul_supportProj hσ.1]

end Transfer

end Anamnesis
