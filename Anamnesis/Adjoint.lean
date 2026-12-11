module

public import Anamnesis.Channel
public import Anamnesis.Marginal
public import Anamnesis.Quantum.Matrix
public import Anamnesis.Support
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Basis
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The Hilbert–Schmidt adjoint of a linear map on matrices

`Anamnesis.hsInner X Y = Tr (Xᴴ Y)` is the Hilbert–Schmidt pairing and `Anamnesis.vec` is the
vectorization `X ↦ fun (i, j) => X i j`, an isometry for it. `Anamnesis.vecOf` is the matrix of a
linear map on matrices in the standard basis, and `Anamnesis.hsAdjoint` is the Hilbert–Schmidt
adjoint, characterized by `⟨Φ† Y, X⟩ = ⟨Y, Φ X⟩` and represented by the conjugate transpose of
`vecOf`.

Unitality of the adjoint is trace preservation of the map, positivity and complete positivity
transfer to the adjoint, and the adjoint of a channel satisfies the Kadison–Schwarz inequality.
`Anamnesis.petzMap` is the Petz map at a reference state, completely positive, and it fixes the
reference state unconditionally.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

/-! ## Vectorization and the Hilbert–Schmidt pairing -/

section Vectorization

variable {ι κ : Type}

/-- Vectorization of a matrix as a function on the product index. -/
def vec (X : Matrix ι κ ℂ) : ι × κ → ℂ := fun p => X p.1 p.2

@[simp]
theorem vec_apply (X : Matrix ι κ ℂ) (p : ι × κ) : vec X p = X p.1 p.2 := rfl

@[simp]
theorem vec_add (X Y : Matrix ι κ ℂ) : vec (X + Y) = vec X + vec Y := rfl

@[simp]
theorem vec_smul (c : ℂ) (X : Matrix ι κ ℂ) : vec (c • X) = c • vec X := rfl

@[simp]
theorem vec_zero : vec (0 : Matrix ι κ ℂ) = 0 := rfl

theorem vec_injective : Function.Injective (vec : Matrix ι κ ℂ → ι × κ → ℂ) := by
  intro X Y h
  ext i j
  exact congrFun h (i, j)

end Vectorization

section Pairing

variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-- Hilbert–Schmidt inner product `⟨X, Y⟩ = Tr (Xᴴ Y)`, antilinear in the first slot. -/
noncomputable def hsInner (X Y : Matrix ι κ ℂ) : ℂ := (Xᴴ * Y).trace

/-- Vectorization is an isometry for the Hilbert–Schmidt pairing. -/
theorem star_vec_dotProduct_vec (X Y : Matrix ι κ ℂ) :
    star (vec X) ⬝ᵥ vec Y = hsInner X Y := by
  simp only [hsInner, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, vec, Pi.star_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem hsInner_eq_sum (X Y : Matrix ι κ ℂ) :
    hsInner X Y = ∑ i : ι, ∑ j : κ, star (X i j) * Y i j := by
  rw [← star_vec_dotProduct_vec]
  simp [dotProduct, Fintype.sum_prod_type]

theorem hsInner_add_right (X Y Z : Matrix ι κ ℂ) :
    hsInner X (Y + Z) = hsInner X Y + hsInner X Z := by
  rw [hsInner, hsInner, hsInner, Matrix.mul_add, Matrix.trace_add]

theorem hsInner_smul_right (c : ℂ) (X Y : Matrix ι κ ℂ) :
    hsInner X (c • Y) = c * hsInner X Y := by
  rw [hsInner, hsInner, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem hsInner_sub_left (X Y Z : Matrix ι κ ℂ) :
    hsInner (X - Y) Z = hsInner X Z - hsInner Y Z := by
  rw [hsInner, hsInner, hsInner, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem hsInner_sum_right {n : Type} (s : Finset n) (X : Matrix ι κ ℂ)
    (f : n → Matrix ι κ ℂ) : hsInner X (∑ a ∈ s, f a) = ∑ a ∈ s, hsInner X (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [hsInner]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, hsInner_add_right, ih]

theorem hsInner_conj (X Y : Matrix ι κ ℂ) : star (hsInner X Y) = hsInner Y X := by
  rw [hsInner, hsInner, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem hsInner_self (X : Matrix ι κ ℂ) :
    hsInner X X = ((∑ i : ι, ∑ j : κ, Complex.normSq (X i j) : ℝ) : ℂ) := by
  rw [hsInner_eq_sum]
  push_cast
  exact Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => Complex.normSq_eq_conj_mul_self.symm

theorem hsInner_self_re_nonneg (X : Matrix ι κ ℂ) : 0 ≤ (hsInner X X).re := by
  rw [hsInner_self, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _

theorem hsInner_self_eq_zero_iff (X : Matrix ι κ ℂ) : hsInner X X = 0 ↔ X = 0 := by
  rw [hsInner_self, Complex.ofReal_eq_zero]
  constructor
  · intro h
    ext i j
    have hj : ∀ i' ∈ Finset.univ, (0 : ℝ) ≤ ∑ j' : κ, Complex.normSq (X i' j') :=
      fun i' _ => Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg _
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hj).mp h i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j' _ => Complex.normSq_nonneg (X i j'))).mp h1 j (Finset.mem_univ j)
    simpa using Complex.normSq_eq_zero.mp h2
  · intro h
    subst h
    simp

/-- A matrix is determined by its Hilbert–Schmidt pairings. -/
theorem hsInner_ext {A B : Matrix ι κ ℂ} (h : ∀ X, hsInner A X = hsInner B X) : A = B := by
  have hz : hsInner (A - B) (A - B) = 0 := by
    rw [hsInner_sub_left, h (A - B), sub_self]
  have := (hsInner_self_eq_zero_iff (A - B)).mp hz
  rwa [sub_eq_zero] at this

end Pairing

/-! ## The matrix of a linear map on matrices -/

section VecOf

variable {ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]

/-- The matrix of a linear map on matrices in the standard basis. -/
noncomputable def vecOf (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : Matrix (κ × κ) (ι × ι) ℂ :=
  Matrix.of fun p q => Φ (Matrix.single q.1 q.2 1) p.1 p.2

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem vecOf_apply (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (p : κ × κ) (q : ι × ι) :
    vecOf Φ p q = Φ (Matrix.single q.1 q.2 1) p.1 p.2 := rfl

omit [Fintype κ] [DecidableEq κ] in
/-- A linear map on matrices is the sum of its values on the standard basis. -/
theorem map_eq_sum_single (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix ι ι ℂ) :
    Φ X = ∑ i : ι, ∑ j : ι, X i j • Φ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← LinearMap.map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

omit [Fintype κ] [DecidableEq κ] in
theorem vecOf_mulVec (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix ι ι ℂ) :
    vecOf Φ *ᵥ vec X = vec (Φ X) := by
  funext p
  rw [Matrix.mulVec, dotProduct]
  conv_rhs => rw [vec, map_eq_sum_single Φ X]
  rw [Fintype.sum_prod_type]
  simp only [vecOf_apply, vec_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

omit [Fintype κ] [DecidableEq κ] in
theorem vecOf_injective : Function.Injective
    (vecOf : (Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) → Matrix (κ × κ) (ι × ι) ℂ) := by
  intro Φ Ψ h
  refine LinearMap.ext fun X => vec_injective ?_
  rw [← vecOf_mulVec, ← vecOf_mulVec, h]

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem vecOf_add (Φ Ψ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    vecOf (Φ + Ψ) = vecOf Φ + vecOf Ψ := rfl

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem vecOf_smul (c : ℂ) (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    vecOf (c • Φ) = c • vecOf Φ := rfl

omit [Fintype ι] [Fintype ν] [DecidableEq ν] in
theorem vecOf_comp (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Ψ : Matrix κ κ ℂ →ₗ[ℂ] Matrix ν ν ℂ) : vecOf (Ψ ∘ₗ Φ) = vecOf Ψ * vecOf Φ := by
  ext p q
  have h := congrFun (vecOf_mulVec Ψ (Φ (Matrix.single q.1 q.2 1))) p
  rw [Matrix.mulVec, dotProduct] at h
  rw [Matrix.mul_apply, vecOf_apply, LinearMap.comp_apply,
    show Ψ (Φ (Matrix.single q.1 q.2 1)) p.1 p.2
      = vec (Ψ (Φ (Matrix.single q.1 q.2 1))) p from rfl, ← h]
  exact Finset.sum_congr rfl fun r _ => rfl

omit [Fintype ι] in
@[simp]
theorem vecOf_id : vecOf (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = 1 := by
  ext p q
  rw [vecOf_apply, LinearMap.id_apply, Matrix.one_apply, Matrix.single_apply]
  by_cases h : p = q
  · subst h
    simp
  · rw [ite_eq_right (fun hc : q.1 = p.1 ∧ q.2 = p.2 => h (Prod.ext hc.1.symm hc.2.symm)), ite_eq_right h]

omit [DecidableEq κ] in
theorem hsInner_vecOf_mulVec (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix ι ι ℂ)
    (Y : Matrix κ κ ℂ) : star (vec Y) ⬝ᵥ (vecOf Φ *ᵥ vec X) = hsInner Y (Φ X) := by
  rw [vecOf_mulVec, star_vec_dotProduct_vec]

end VecOf

/-! ## The Hilbert–Schmidt adjoint -/

section Adjoint

variable {ι κ ν : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ν] [DecidableEq ν]

/-- The Hilbert–Schmidt adjoint, characterized by `⟨Φ† Y, X⟩ = ⟨Y, Φ X⟩`. -/
noncomputable def hsAdjoint (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ where
  toFun Y := Matrix.of fun k l => hsInner (Φ (Matrix.single k l 1)) Y
  map_add' Y Z := by
    ext k l
    simp only [Matrix.of_apply, Matrix.add_apply]
    exact hsInner_add_right _ Y Z
  map_smul' c Y := by
    ext k l
    simp only [Matrix.of_apply, Matrix.smul_apply, RingHom.id_apply, smul_eq_mul]
    exact hsInner_smul_right c _ Y

omit [Fintype ι] [DecidableEq κ] in
theorem hsAdjoint_apply (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Y : Matrix κ κ ℂ) (k l : ι) :
    hsAdjoint Φ Y k l = hsInner (Φ (Matrix.single k l 1)) Y := rfl

omit [DecidableEq κ] in
theorem hsInner_hsAdjoint (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Y : Matrix κ κ ℂ)
    (X : Matrix ι ι ℂ) : hsInner (hsAdjoint Φ Y) X = hsInner Y (Φ X) := by
  conv_rhs => rw [map_eq_sum_single Φ X]
  rw [hsInner_eq_sum, hsInner_sum_right]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hsInner_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hsAdjoint_apply, hsInner_conj, hsInner_smul_right, mul_comm]

omit [DecidableEq κ] in
theorem hsAdjoint_unique (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Ψ : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (h : ∀ Y X, hsInner (Ψ Y) X = hsInner Y (Φ X)) : Ψ = hsAdjoint Φ :=
  LinearMap.ext fun Y => hsInner_ext fun X => by rw [h, hsInner_hsAdjoint]

/-- The pairing against a standard basis matrix reads off one entry. -/
theorem hsInner_single (Z : Matrix ι κ ℂ) (i : ι) (j : κ) :
    hsInner Z (Matrix.single i j 1) = star (Z i j) := by
  rw [hsInner_eq_sum]
  simp [Matrix.single_apply, ite_and, Finset.sum_ite_eq]

omit [Fintype ι] in
theorem vecOf_hsAdjoint (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    vecOf (hsAdjoint Φ) = (vecOf Φ)ᴴ := by
  ext p q
  rw [vecOf_apply, Matrix.conjTranspose_apply, vecOf_apply, hsAdjoint_apply, hsInner_single]

theorem hsAdjoint_hsAdjoint (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    hsAdjoint (hsAdjoint Φ) = Φ :=
  (hsAdjoint_unique (hsAdjoint Φ) Φ fun Y X => by
    have h := congrArg star (hsInner_hsAdjoint Φ X Y)
    rw [hsInner_conj, hsInner_conj] at h
    exact h.symm).symm

omit [DecidableEq ν] in
theorem hsAdjoint_comp (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (Ψ : Matrix κ κ ℂ →ₗ[ℂ] Matrix ν ν ℂ) :
    hsAdjoint (Ψ ∘ₗ Φ) = hsAdjoint Φ ∘ₗ hsAdjoint Ψ :=
  (hsAdjoint_unique (Ψ ∘ₗ Φ) (hsAdjoint Φ ∘ₗ hsAdjoint Ψ) fun Y X => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hsInner_hsAdjoint, hsInner_hsAdjoint]).symm

@[simp]
theorem hsAdjoint_id :
    hsAdjoint (LinearMap.id : Matrix ι ι ℂ →ₗ[ℂ] Matrix ι ι ℂ) = LinearMap.id :=
  (hsAdjoint_unique LinearMap.id LinearMap.id fun _ _ => rfl).symm

theorem hsInner_one_left (X : Matrix ι ι ℂ) : hsInner (1 : Matrix ι ι ℂ) X = X.trace := by
  rw [hsInner, Matrix.conjTranspose_one, Matrix.one_mul]

/-- Unitality of the adjoint is trace preservation of the map. -/
theorem hsAdjoint_one_iff (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    hsAdjoint Φ 1 = 1 ↔ ∀ M, (Φ M).trace = M.trace := by
  constructor
  · intro h M
    have hp := hsInner_hsAdjoint Φ 1 M
    rw [h, hsInner_one_left, hsInner_one_left] at hp
    exact hp.symm
  · intro h
    refine hsInner_ext fun X => ?_
    rw [hsInner_hsAdjoint, hsInner_one_left, hsInner_one_left, h]

theorem IsChannel.hsAdjoint_one {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (h : IsChannel Φ) :
    Anamnesis.hsAdjoint Φ 1 = 1 :=
  (hsAdjoint_one_iff Φ).mpr h.tp

/-! ### Positivity -/

/-- A Hermitian matrix is a difference of two positive semidefinite matrices. -/
theorem exists_posSemidef_sub {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ∃ P N : Matrix ι ι ℂ, P.PosSemidef ∧ N.PosSemidef ∧ A = P - N := by
  refine ⟨cfc (fun x : ℝ => max x 0) A, cfc (fun x : ℝ => max (-x) 0) A,
    Matrix.LE.le.posSemidef (cfc_nonneg fun x _ => le_max_right _ _),
    Matrix.LE.le.posSemidef (cfc_nonneg fun x _ => le_max_right _ _), ?_⟩
  rw [← cfc_sub _ _ A (Matrix.finite_real_spectrum.continuousOn _)
    (Matrix.finite_real_spectrum.continuousOn _),
    cfc_congr (f := fun x : ℝ => max x 0 - max (-x) 0) (g := fun x : ℝ => x) fun x _ => by
      show max x 0 - max (-x) 0 = x
      rcases le_total 0 x with hx | hx
      · rw [max_eq_left hx, max_eq_right (by linarith), sub_zero]
      · rw [max_eq_right hx, max_eq_left (by linarith), zero_sub, neg_neg]]
  exact (cfc_id' ℝ A hA).symm

omit [Fintype κ] [DecidableEq κ] in
/-- A positive map is `*`-preserving. -/
theorem conjTranspose_map_of_posSemidef {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hΦ : ∀ M : Matrix ι ι ℂ, M.PosSemidef → (Φ M).PosSemidef) (X : Matrix ι ι ℂ) :
    Φ Xᴴ = (Φ X)ᴴ := by
  have hherm : ∀ A : Matrix ι ι ℂ, A.IsHermitian → (Φ A).IsHermitian := by
    intro A hA
    obtain ⟨P, N, hP, hN, rfl⟩ := exists_posSemidef_sub hA
    rw [map_sub]
    exact (hΦ P hP).isHermitian.sub (hΦ N hN).isHermitian
  obtain ⟨A, B, hA, hB, hX, hXh⟩ : ∃ A B : Matrix ι ι ℂ, A.IsHermitian ∧ B.IsHermitian ∧
      (2 : ℂ) • X = A - Complex.I • B ∧ (2 : ℂ) • Xᴴ = A + Complex.I • B := by
    refine ⟨X + Xᴴ, Complex.I • (X - Xᴴ), ?_, ?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose,
        add_comm]
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_I,
        neg_smul, ← smul_neg, neg_sub]
    · rw [smul_smul, Complex.I_mul_I]
      module
    · rw [smul_smul, Complex.I_mul_I]
      module
  have hstar2 : star (2 : ℂ) = 2 := by norm_num
  have e1 : (2 : ℂ) • Φ Xᴴ = Φ A + Complex.I • Φ B := by
    rw [← LinearMap.map_smul, hXh, map_add, LinearMap.map_smul]
  have e2 : (2 : ℂ) • (Φ X)ᴴ = ((2 : ℂ) • Φ X)ᴴ := by
    rw [Matrix.conjTranspose_smul, hstar2]
  have e3 : (2 : ℂ) • Φ X = Φ A - Complex.I • Φ B := by
    rw [← LinearMap.map_smul, hX, map_sub, LinearMap.map_smul]
  have key : (2 : ℂ) • Φ Xᴴ = (2 : ℂ) • (Φ X)ᴴ := by
    rw [e1, e2, e3, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I, hherm A hA, hherm B hB, neg_smul, sub_neg_eq_add]
  exact smul_right_injective _ two_ne_zero key

omit [Fintype ι] [DecidableEq κ] in
theorem hsAdjoint_conjTranspose {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hΦ : ∀ X, Φ Xᴴ = (Φ X)ᴴ) (Y : Matrix κ κ ℂ) :
    hsAdjoint Φ Yᴴ = (hsAdjoint Φ Y)ᴴ := by
  ext k l
  rw [Matrix.conjTranspose_apply, hsAdjoint_apply, hsAdjoint_apply, hsInner_conj,
    show Matrix.single l k (1 : ℂ) = (Matrix.single k l (1 : ℂ))ᴴ by
      rw [Matrix.conjTranspose_single, star_one],
    hΦ, hsInner, hsInner, ← Matrix.conjTranspose_mul, ← Matrix.conjTranspose_mul,
    Matrix.trace_conjTranspose, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]

omit [DecidableEq κ] in
/-- The bilinear trace pairing form of the adjoint, for `*`-preserving maps. -/
theorem trace_hsAdjoint_mul {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hΦ : ∀ X, Φ Xᴴ = (Φ X)ᴴ) (Y : Matrix κ κ ℂ) (X : Matrix ι ι ℂ) :
    (hsAdjoint Φ Y * X).trace = (Y * Φ X).trace := by
  have hp := hsInner_hsAdjoint Φ Yᴴ X
  rw [hsInner, hsInner, hsAdjoint_conjTranspose hΦ, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose] at hp
  exact hp

omit [DecidableEq ι] in
theorem dotProduct_mulVec_eq_trace (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    star v ⬝ᵥ A *ᵥ v = (A * Matrix.vecMulVec v (star v)).trace := by
  simp only [dotProduct, Matrix.mulVec, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The trace pairing of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace := by
  have h : (A * B).trace = ((sqrt A)ᴴ * B * sqrt A).trace := by
    conv_lhs => rw [← sqrt_mul_self hA]
    rw [sqrt_conjTranspose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [h]
  exact (hB.conjTranspose_mul_mul_same _).trace_nonneg

/-- Positivity transfers to the adjoint. -/
theorem hsAdjoint_posSemidef {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hΦ : ∀ M : Matrix ι ι ℂ, M.PosSemidef → (Φ M).PosSemidef) {Y : Matrix κ κ ℂ}
    (hY : Y.PosSemidef) : (hsAdjoint Φ Y).PosSemidef := by
  have hstar := conjTranspose_map_of_posSemidef hΦ
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun v => ?_⟩
  · have h := hsAdjoint_conjTranspose hstar Y
    rw [hY.isHermitian] at h
    exact h.symm
  · rw [dotProduct_mulVec_eq_trace, trace_hsAdjoint_mul hstar]
    exact trace_mul_nonneg hY (hΦ _ (Matrix.posSemidef_vecMulVec_self_star v))

end Adjoint

/-! ### Blocks of a matrix on a product index -/

section Blocks

variable {ι ι' ιE : Type} [Fintype ι] [Fintype ι'] [Fintype ιE]

/-- The `(e, e')` block of a matrix on a product index. -/
def blockOf (M : Matrix (ιE × ι) (ιE × ι) ℂ) (e e' : ιE) : Matrix ι ι ℂ :=
  Matrix.of fun i i' => M (e, i) (e', i')

/-- A family of blocks assembled into a matrix whose row index is a product. -/
def ofBlockCol (C : ιE → Matrix ι ι' ℂ) : Matrix (ιE × ι) ι' ℂ :=
  Matrix.of fun p j => C p.1 p.2 j

omit [Fintype ι] [Fintype ιE] in
theorem blockOf_ofBlockCol_mul_conjTranspose (N : ιE → Matrix ι ι' ℂ) (a b : ιE) :
    blockOf (ofBlockCol N * (ofBlockCol N)ᴴ) a b = N a * (N b)ᴴ := by
  ext i j
  simp [blockOf, ofBlockCol, Matrix.mul_apply, Matrix.conjTranspose_apply]

omit [Fintype ι'] in
/-- A conjugation of a matrix on a product index by a column of blocks, blockwise. -/
theorem conjTranspose_ofBlockCol_mul_mul (K : Matrix (ιE × ι) (ιE × ι) ℂ)
    (C D : ιE → Matrix ι ι' ℂ) :
    (ofBlockCol C)ᴴ * K * ofBlockCol D
      = ∑ a : ιE, ∑ b : ιE, (C a)ᴴ * blockOf K a b * D b := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.conjTranspose_apply, blockOf, ofBlockCol,
    Matrix.of_apply, Fintype.sum_prod_type, Finset.sum_mul]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm

end Blocks

/-! ### Ampliation of the adjoint -/

section Ampliation

variable {ι κ ιE : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype ιE] [DecidableEq ιE]

omit [DecidableEq ι] [DecidableEq ιE] in
theorem hsInner_eq_sum_blockOf (A B : Matrix (ιE × ι) (ιE × ι) ℂ) :
    hsInner A B = ∑ e : ιE, ∑ e' : ιE, hsInner (blockOf A e e') (blockOf B e e') := by
  rw [hsInner_eq_sum]
  simp only [Fintype.sum_prod_type, hsInner_eq_sum, blockOf, Matrix.of_apply]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem blockOf_ampliate (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ)
    (M : Matrix (ιE × ι) (ιE × ι) ℂ) (e e' : ιE) :
    blockOf (ampliate ιE Φ M) e e' = Φ (blockOf M e e') := rfl

end Ampliation

theorem ampliate_hsAdjoint {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (ιE : Type) [Fintype ιE] [DecidableEq ιE] :
    ampliate ιE (hsAdjoint Φ) = hsAdjoint (ampliate ιE Φ) := by
  refine hsAdjoint_unique _ _ fun Y X => ?_
  rw [hsInner_eq_sum_blockOf, hsInner_eq_sum_blockOf]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => by
    rw [blockOf_ampliate, blockOf_ampliate, hsInner_hsAdjoint]

theorem IsCompletelyPositive.hsAdjoint {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (h : IsCompletelyPositive Φ) :
    IsCompletelyPositive (Anamnesis.hsAdjoint Φ) := by
  intro k M hM
  rw [ampliate_hsAdjoint]
  exact hsAdjoint_posSemidef (fun N hN => h k N hN) hM

/-! ## Kadison–Schwarz -/

section Schwarz

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Kadison–Schwarz for a unital 2-positive map. -/
theorem kadison_schwarz {Ψ : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h1 : Ψ 1 = 1)
    (h2 : ∀ M : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ, M.PosSemidef →
      (ampliate (Fin 2) Ψ M).PosSemidef)
    (Y : Matrix κ κ ℂ) : (Ψ (Yᴴ * Y) - (Ψ Y)ᴴ * Ψ Y).PosSemidef := by
  have hpos : ∀ X : Matrix κ κ ℂ, X.PosSemidef → (Ψ X).PosSemidef := fun X hX =>
    (h2 _ (hX.submatrix (Prod.snd : Fin 2 × κ → κ))).submatrix fun i : ι => ((0 : Fin 2), i)
  have hstar := conjTranspose_map_of_posSemidef hpos
  have hK := h2 _ (Matrix.posSemidef_self_mul_conjTranspose
    (ofBlockCol (fun a : Fin 2 => if a = 0 then Yᴴ else (1 : Matrix κ κ ℂ))))
  have hcong := hK.conjTranspose_mul_mul_same
    (ofBlockCol (fun a : Fin 2 => if a = 0 then (1 : Matrix ι ι ℂ) else -(Ψ Y)))
  rw [conjTranspose_ofBlockCol_mul_mul] at hcong
  simp only [Fin.sum_univ_two, blockOf_ampliate, blockOf_ofBlockCol_mul_conjTranspose] at hcong
  norm_num [h1, Matrix.conjTranspose_conjTranspose] at hcong
  rw [hstar Y, ← sub_eq_add_neg] at hcong
  exact hcong

variable {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}

/-- The adjoint of a channel is a Schwarz map. -/
theorem IsChannel.hsAdjoint_schwarz (h : IsChannel Φ) (Y : Matrix κ κ ℂ) :
    (Anamnesis.hsAdjoint Φ (Yᴴ * Y)
      - (Anamnesis.hsAdjoint Φ Y)ᴴ * Anamnesis.hsAdjoint Φ Y).PosSemidef :=
  kadison_schwarz h.hsAdjoint_one (fun M hM => h.cp.hsAdjoint 2 M hM) Y

theorem IsChannel.hsAdjoint_schwarz' (h : IsChannel Φ) (Y : Matrix κ κ ℂ) :
    (Anamnesis.hsAdjoint Φ (Y * Yᴴ)
      - Anamnesis.hsAdjoint Φ Y * (Anamnesis.hsAdjoint Φ Y)ᴴ).PosSemidef := by
  have hs := h.hsAdjoint_schwarz Yᴴ
  rwa [Matrix.conjTranspose_conjTranspose,
    hsAdjoint_conjTranspose (conjTranspose_map_of_posSemidef fun M hM => h.cp.posSemidef hM),
    Matrix.conjTranspose_conjTranspose] at hs

end Schwarz

/-! ## Adjoints of the partial traces -/

section PartialTrace

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem hsAdjoint_traceRightₗ :
    hsAdjoint (traceRightₗ : Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℂ] Matrix ι ι ℂ)
      = kroneckerOneMap κ := by
  refine (hsAdjoint_unique _ _ fun Y X => ?_).symm
  rw [kroneckerOneMap_apply, traceRightₗ_apply, hsInner, hsInner,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    Matrix.trace_mul_comm Yᴴ (traceRight X), trace_traceRight_mul X Yᴴ]
  exact Matrix.trace_mul_comm _ _

theorem hsAdjoint_traceLeftₗ_apply (Y : Matrix κ κ ℂ) :
    hsAdjoint (traceLeftₗ : Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℂ] Matrix κ κ ℂ) Y
      = (1 : Matrix ι ι ℂ) ⊗ₖ Y := by
  refine hsInner_ext fun X => ?_
  rw [hsInner_hsAdjoint, traceLeftₗ_apply, hsInner, hsInner, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.trace_mul_comm Yᴴ (traceLeft X), trace_traceLeft_mul X Yᴴ]
  exact (Matrix.trace_mul_comm _ _).symm

end PartialTrace

/-! ## The Petz map -/

section Petz

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The complement of a support projection is positive semidefinite. -/
theorem posSemidef_one_sub_supportProj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ((1 : Matrix ι ι ℂ) - supportProj hA).PosSemidef := by
  have hH : ((1 : Matrix ι ι ℂ) - supportProj hA)ᴴ = (1 : Matrix ι ι ℂ) - supportProj hA :=
    Matrix.isHermitian_one.sub (supportProj_isHermitian hA)
  have hI : ((1 : Matrix ι ι ℂ) - supportProj hA) * ((1 : Matrix ι ι ℂ) - supportProj hA)
      = (1 : Matrix ι ι ℂ) - supportProj hA := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, supportProj_mul_self]
    simp
  have h := Matrix.posSemidef_conjTranspose_mul_self ((1 : Matrix ι ι ℂ) - supportProj hA)
  rwa [hH, hI] at h

/-- A Hermitian `T` below the identity whose trace pairing with a state `σ` returns all of
`Tr σ` fixes the square root of `σ`. -/
theorem mul_sqrt_eq_self_of_trace {σ T : Matrix ι ι ℂ} (hσ : σ.PosSemidef)
    (hT : T.IsHermitian) (hsub : ((1 : Matrix ι ι ℂ) - T).PosSemidef)
    (htr : (T * σ).trace = σ.trace) : T * sqrt σ = sqrt σ := by
  have hz : (sqrt σ * ((1 : Matrix ι ι ℂ) - T) * sqrt σ).trace = 0 := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, sqrt_mul_self hσ, Matrix.mul_sub,
      Matrix.mul_one, Matrix.trace_sub, Matrix.trace_mul_comm σ T, htr, sub_self]
  have hpsd : (sqrt σ * ((1 : Matrix ι ι ℂ) - T) * sqrt σ).PosSemidef := by
    have h := hsub.conjTranspose_mul_mul_same (sqrt σ)
    rwa [sqrt_conjTranspose] at h
  have hzero := hpsd.trace_eq_zero_iff.mp hz
  have hR : sqrt ((1 : Matrix ι ι ℂ) - T) * sqrt σ = 0 := by
    refine Matrix.conjTranspose_mul_self_eq_zero.mp ?_
    rw [Matrix.conjTranspose_mul, sqrt_conjTranspose, sqrt_conjTranspose, ← Matrix.mul_assoc,
      Matrix.mul_assoc (sqrt σ), sqrt_mul_self hsub]
    exact hzero
  have hR' : sqrt σ * sqrt ((1 : Matrix ι ι ℂ) - T) = 0 := by
    have h := congrArg Matrix.conjTranspose hR
    rwa [Matrix.conjTranspose_mul, sqrt_conjTranspose, sqrt_conjTranspose,
      Matrix.conjTranspose_zero] at h
  have hfin : sqrt σ * ((1 : Matrix ι ι ℂ) - T) = 0 := by
    rw [← sqrt_mul_self hsub, ← Matrix.mul_assoc, hR', Matrix.zero_mul]
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at hfin
  have h2 := congrArg Matrix.conjTranspose hfin
  rw [Matrix.conjTranspose_mul, sqrt_conjTranspose, hT] at h2
  exact h2.symm

variable {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} {σ : Matrix ι ι ℂ}

/-- The adjoint of a channel sends the support projection of `Φ σ` to an operator fixing
`σ^{1/2}`. -/
theorem IsChannel.hsAdjoint_supportProj_mul_sqrt (h : IsChannel Φ) (hσ : σ.PosSemidef) :
    Anamnesis.hsAdjoint Φ (supportProj (h.cp.posSemidef hσ).1) * sqrt σ = sqrt σ := by
  have hp : ∀ M : Matrix ι ι ℂ, M.PosSemidef → (Φ M).PosSemidef := fun M hM =>
    h.cp.posSemidef hM
  have hstar := conjTranspose_map_of_posSemidef hp
  refine mul_sqrt_eq_self_of_trace hσ
    (hsAdjoint_posSemidef hp (supportProj_posSemidef _)).isHermitian ?_ ?_
  · have he : Anamnesis.hsAdjoint Φ ((1 : Matrix κ κ ℂ) - supportProj (h.cp.posSemidef hσ).1)
        = 1 - Anamnesis.hsAdjoint Φ (supportProj (h.cp.posSemidef hσ).1) := by
      rw [map_sub, h.hsAdjoint_one]
    rw [← he]
    exact hsAdjoint_posSemidef hp (posSemidef_one_sub_supportProj _)
  · rw [trace_hsAdjoint_mul hstar, supportProj_mul, h.tp]

/-- The Petz map of `Φ` at the reference state `σ`:
`Y ↦ σ^{1/2} Φ†((Φ σ)^{-1/2} Y (Φ σ)^{-1/2}) σ^{1/2}`. -/
noncomputable def petzMap (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (σ : Matrix ι ι ℂ)
    (hΦσ : (Φ σ).IsHermitian) : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ :=
  conjMap (sqrt σ) ∘ₗ (hsAdjoint Φ ∘ₗ conjMap (invSqrt hΦσ))

theorem petzMap_apply (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (σ : Matrix ι ι ℂ)
    (hΦσ : (Φ σ).IsHermitian) (Y : Matrix κ κ ℂ) :
    petzMap Φ σ hΦσ Y = sqrt σ * hsAdjoint Φ (invSqrt hΦσ * Y * invSqrt hΦσ) * sqrt σ := by
  rw [petzMap, LinearMap.comp_apply, LinearMap.comp_apply, conjMap_apply, conjMap_apply,
    sqrt_conjTranspose, invSqrt_isHermitian hΦσ]

/-- The Petz map fixes the reference state, unconditionally. -/
theorem petzMap_map_self (h : IsChannel Φ) (hσ : σ.PosSemidef) :
    petzMap Φ σ (h.cp.posSemidef hσ).1 (Φ σ) = σ := by
  have key : invSqrt (h.cp.posSemidef hσ).1 * Φ σ * invSqrt (h.cp.posSemidef hσ).1
      = supportProj (h.cp.posSemidef hσ).1 :=
    invSqrt_mul_self_mul_invSqrt (h.cp.posSemidef hσ)
  rw [petzMap_apply, key, Matrix.mul_assoc, h.hsAdjoint_supportProj_mul_sqrt hσ,
    sqrt_mul_self hσ]

theorem petzMap_isCompletelyPositive (h : IsCompletelyPositive Φ) (σ : Matrix ι ι ℂ)
    (hΦσ : (Φ σ).IsHermitian) : IsCompletelyPositive (petzMap Φ σ hΦσ) :=
  (isCompletelyPositive_conjMap (sqrt σ)).comp
    (h.hsAdjoint.comp (isCompletelyPositive_conjMap (invSqrt hΦσ)))

end Petz

end Anamnesis
