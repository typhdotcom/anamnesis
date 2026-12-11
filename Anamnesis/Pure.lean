module

public import Anamnesis.Marginal
public import Anamnesis.State
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Prod

/-!
# Pure states and the pure-marginal extension theorem

A state is pure when its matrix is the rank-one projection `|ψ⟩⟨ψ|` of a vector, which the unit
trace forces to be a unit vector. `Anamnesis.IsPure` says exactly that, and
`Anamnesis.Density.ofVector` builds the state of a unit vector.

`Anamnesis.pure_extension_factors` is the extension theorem: if the `AB` marginal of a joint
state is pure, then the joint state is that pure state tensored with a state on `C`, along the
associator of the right-associated tripartite index. Nothing is assumed about the joint state
beyond positivity and unit trace; the factorization is a conclusion, not a hypothesis.

`Anamnesis.marginalBC_of_pure_extension` reads off the `BC` marginal of such an extension.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker

namespace Anamnesis

/-! ## Rank-one states -/

section Vectors

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The trace of `|ψ⟩⟨ψ|` is the squared norm of `ψ`. -/
theorem trace_vecMulVec_self_star (ψ : ι → ℂ) :
    (Matrix.vecMulVec ψ (star ψ)).trace = star ψ ⬝ᵥ ψ := by
  simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct, mul_comm]

omit [DecidableEq ι] in
/-- `|ψ⟩⟨ψ|` composed with itself rescales by the squared norm of `ψ`. -/
theorem vecMulVec_self_star_mul_self (ψ : ι → ℂ) :
    Matrix.vecMulVec ψ (star ψ) * Matrix.vecMulVec ψ (star ψ)
      = (star ψ ⬝ᵥ ψ) • Matrix.vecMulVec ψ (star ψ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
    dotProduct, Pi.star_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- A state is pure when its matrix is the rank-one operator `|ψ⟩⟨ψ|` of a vector. Unit trace
forces `ψ` to be a unit vector, so no normalization hypothesis is carried here. -/
def IsPure (σ : Density ι) : Prop :=
  ∃ ψ : ι → ℂ, σ.val = Matrix.vecMulVec ψ (star ψ)

/-- The vector witnessing purity is a unit vector. -/
theorem IsPure.exists_unit_vector {σ : Density ι} (hσ : IsPure σ) :
    ∃ ψ : ι → ℂ, σ.val = Matrix.vecMulVec ψ (star ψ) ∧ star ψ ⬝ᵥ ψ = 1 := by
  obtain ⟨ψ, hψ⟩ := hσ
  refine ⟨ψ, hψ, ?_⟩
  rw [← trace_vecMulVec_self_star, ← hψ, σ.trace_eq_one]

/-- A pure state is idempotent: it is the projection onto the line it names. -/
theorem IsPure.mul_self {σ : Density ι} (hσ : IsPure σ) : σ.val * σ.val = σ.val := by
  obtain ⟨ψ, hψ, hnorm⟩ := hσ.exists_unit_vector
  rw [hψ, vecMulVec_self_star_mul_self, hnorm, one_smul]

namespace Density

/-- The state of a unit vector: the rank-one projection `|ψ⟩⟨ψ|`. -/
def ofVector (ψ : ι → ℂ) (h : star ψ ⬝ᵥ ψ = 1) : Density ι where
  val := Matrix.vecMulVec ψ (star ψ)
  posSemidef := Matrix.posSemidef_vecMulVec_self_star ψ
  trace_eq_one := (trace_vecMulVec_self_star ψ).trans h

@[simp]
theorem ofVector_val (ψ : ι → ℂ) (h : star ψ ⬝ᵥ ψ = 1) :
    (ofVector ψ h).val = Matrix.vecMulVec ψ (star ψ) :=
  rfl

end Density

/-- The state of a unit vector is pure. -/
theorem isPure_ofVector (ψ : ι → ℂ) (h : star ψ ⬝ᵥ ψ = 1) : IsPure (Density.ofVector ψ h) :=
  ⟨ψ, rfl⟩

end Vectors

/-! ## The extension theorem -/

section Extension

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

omit [DecidableEq ιA] [DecidableEq ιB] in
/-- Identity extension on `C` pairs with `traceC` under the trace form, after the associator. -/
private theorem trace_mul_reindex_kronecker_one
    (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (M * Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
        (X ⊗ₖ (1 : Matrix ιC ιC ℂ))).trace = (traceC M * X).trace := by
  have hsub : (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
        (X ⊗ₖ (1 : Matrix ιC ιC ℂ))).submatrix
        ⇑(Equiv.prodAssoc ιA ιB ιC) ⇑(Equiv.prodAssoc ιA ιB ιC)
      = X ⊗ₖ (1 : Matrix ιC ιC ℂ) := by
    rw [Matrix.reindex_apply, Matrix.submatrix_submatrix]
    simp
  rw [traceC, trace_traceRight_mul]
  conv_rhs => rw [← hsub]
  rw [Matrix.submatrix_mul_equiv, trace_submatrix_equiv]

omit [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC] in
/-- The `A` marginal of a product across the associator is the `A` marginal of the `AB` factor. -/
theorem traceA_reindex_kronecker (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) (Y : Matrix ιC ιC ℂ) :
    traceA (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC) (X ⊗ₖ Y))
      = traceLeft X ⊗ₖ Y := by
  ext x y
  obtain ⟨b, c⟩ := x
  obtain ⟨b', c'⟩ := y
  simp only [traceA_apply, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
    Matrix.kronecker_apply, traceLeft_apply, Finset.sum_mul]

/-- The isometry `c ↦ ψ ⊗ eᶜ` from `C` into the tripartite space. -/
private def vecIso (ψ : ιA × ιB → ℂ) : Matrix (ιA × ιB × ιC) ιC ℂ :=
  Matrix.of fun x c => if x.2.2 = c then ψ (x.1, x.2.1) else 0

omit [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] in
private theorem vecIso_apply (ψ : ιA × ιB → ℂ) (a : ιA) (b : ιB) (c c' : ιC) :
    vecIso (ιC := ιC) ψ (a, b, c) c' = if c = c' then ψ (a, b) else 0 :=
  rfl

omit [DecidableEq ιA] [DecidableEq ιB] in
/-- The isometry law: `Vᴴ V` is the squared norm of `ψ` times the identity. -/
private theorem conjTranspose_mul_vecIso (ψ : ιA × ιB → ℂ) :
    (vecIso (ιC := ιC) ψ)ᴴ * vecIso ψ = (star ψ ⬝ᵥ ψ) • (1 : Matrix ιC ιC ℂ) := by
  ext c c'
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hin : ∀ a : ιA, ∑ p : ιB × ιC,
      (vecIso (ιC := ιC) ψ)ᴴ c (a, p) * vecIso ψ (a, p) c'
        = if c = c' then ∑ b : ιB, star (ψ (a, b)) * ψ (a, b) else 0 := by
    intro a
    rw [Fintype.sum_prod_type]
    rcases eq_or_ne c c' with rfl | hne
    · rw [ite_eq_left rfl]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Matrix.conjTranspose_apply, vecIso_apply, apply_ite (star : ℂ → ℂ), star_zero,
        ite_mul, zero_mul, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ c]
      simp
    · rw [ite_eq_right hne]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun d _ => ?_
      simp only [Matrix.conjTranspose_apply, vecIso_apply]
      split_ifs with h1 h2 <;> simp_all
  simp only [hin]
  rcases eq_or_ne c c' with rfl | hne
  · simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rw [dotProduct, Fintype.sum_prod_type]
    simp
  · simp [hne, Matrix.one_apply_ne hne]

omit [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] in
/-- Conjugating a `C` matrix by the isometry is the product state across the associator. -/
private theorem vecIso_mul_mul_conjTranspose (ψ : ιA × ιB → ℂ) (ω : Matrix ιC ιC ℂ) :
    vecIso (ιC := ιC) ψ * ω * (vecIso ψ)ᴴ
      = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
          (Matrix.vecMulVec ψ (star ψ) ⊗ₖ ω) := by
  ext x y
  obtain ⟨a, b, c⟩ := x
  obtain ⟨a', b', c'⟩ := y
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecIso_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, apply_ite (star : ℂ → ℂ), star_zero,
    Finset.sum_ite_eq Finset.univ, Finset.mem_univ, ite_true]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodAssoc_symm_apply,
    Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  ring

/-- Any extension of a pure `AB` state is that state tensored with a state on `C`. The
factorization is proved, not assumed: only positivity and unit trace of the joint state and
purity of its `AB` marginal are used. -/
theorem pure_extension_factors {σ : Density (ιA × ιB)} (hσ : IsPure σ)
    (ρ : Density (ιA × ιB × ιC)) (h : marginalAB ρ = σ) :
    ∃ ω : Density ιC, ρ.val = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
      (σ.val ⊗ₖ ω.val) := by
  classical
  obtain ⟨ψ, hψ, hnorm⟩ := hσ.exists_unit_vector
  set V : Matrix (ιA × ιB × ιC) ιC ℂ := vecIso ψ with hV
  set P : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ := V * Vᴴ with hP
  have hVV : Vᴴ * V = 1 := by
    rw [hV, conjTranspose_mul_vecIso, hnorm, one_smul]
  have hPP : P * P = P := by
    rw [hP, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V Vᴴ, hVV, Matrix.one_mul]
  have hPH : Pᴴ = P := by
    rw [hP, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPval : P = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
      (σ.val ⊗ₖ (1 : Matrix ιC ιC ℂ)) := by
    have := vecIso_mul_mul_conjTranspose (ιC := ιC) ψ (1 : Matrix ιC ιC ℂ)
    rw [Matrix.mul_one] at this
    rw [hP, hV, this, hψ]
  -- The projection carries all of the mass of `ρ`.
  have htrP : (P * ρ.val).trace = 1 := by
    rw [Matrix.trace_mul_comm, hPval, trace_mul_reindex_kronecker_one,
      show traceC ρ.val = σ.val from congrArg Density.val h, hσ.mul_self, σ.trace_eq_one]
  set Q : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ := 1 - P with hQ
  have hQρQ : Q * ρ.val * Q = 0 := by
    refine (Matrix.PosSemidef.trace_eq_zero_iff ?_).mp ?_
    · have := ρ.posSemidef.conjTranspose_mul_mul_same Q
      rwa [show Qᴴ = Q by rw [hQ, Matrix.conjTranspose_sub, hPH, Matrix.conjTranspose_one]] at this
    · rw [Matrix.trace_mul_comm (Q * ρ.val) Q, ← Matrix.mul_assoc]
      have hQQ : Q * Q = Q := by
        rw [hQ]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
        abel
      rw [hQQ, hQ, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, htrP, ρ.trace_eq_one,
        sub_self]
  -- Hence `ρ` is supported on the range of the projection.
  have hρQ : ρ.val * Q = 0 := by
    have hzero : ∀ x : ιA × ιB × ιC → ℂ, (ρ.val * Q) *ᵥ x = 0 := by
      intro x
      have hQH : Qᴴ = Q := by
        rw [hQ, Matrix.conjTranspose_sub, hPH, Matrix.conjTranspose_one]
      have hdot : star (Q *ᵥ x) ⬝ᵥ ρ.val *ᵥ (Q *ᵥ x) = 0 := by
        rw [Matrix.star_mulVec, Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_vecMul, hQH, ← Matrix.mul_assoc, hQρQ]
        simp
      have := (ρ.posSemidef.dotProduct_mulVec_zero_iff (x := Q *ᵥ x)).mp hdot
      rwa [Matrix.mulVec_mulVec] at this
    have := Matrix.mulVec_injective (α := ℂ) (m := ιA × ιB × ιC) (n := ιA × ιB × ιC)
    apply this
    funext x
    rw [hzero x]
    simp
  have hρP : ρ.val * P = ρ.val := by
    have := hρQ
    rw [hQ, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
    exact this.symm
  have hPρ : P * ρ.val = ρ.val := by
    have := congrArg Matrix.conjTranspose hρP
    rwa [Matrix.conjTranspose_mul, hPH, ρ.posSemidef.isHermitian.eq] at this
  have hsandwich : P * ρ.val * P = ρ.val := by rw [hPρ, hρP]
  -- The `C` block that remains.
  refine ⟨⟨Vᴴ * ρ.val * V, ρ.posSemidef.conjTranspose_mul_mul_same V, ?_⟩, ?_⟩
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← hP, htrP]
  · have hexp : ρ.val = V * (Vᴴ * ρ.val * V) * Vᴴ := by
      rw [show V * (Vᴴ * ρ.val * V) * Vᴴ = (V * Vᴴ) * ρ.val * (V * Vᴴ) by
        simp only [Matrix.mul_assoc], ← hP, hsandwich]
    show ρ.val = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
      (σ.val ⊗ₖ (Vᴴ * ρ.val * V))
    conv_lhs => rw [hexp]
    rw [hV, vecIso_mul_mul_conjTranspose, hψ]

/-- The `BC` marginal of an extension of a pure `AB` state is the `B` marginal of that state
tensored with the `C` block. -/
theorem marginalBC_of_pure_extension {σ : Density (ιA × ιB)} (hσ : IsPure σ)
    (ρ : Density (ιA × ιB × ιC)) (h : marginalAB ρ = σ) :
    ∃ ω : Density ιC, ρ.val = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC)
        (Equiv.prodAssoc ιA ιB ιC) (σ.val ⊗ₖ ω.val) ∧
      (marginalBC ρ).val = traceLeft σ.val ⊗ₖ ω.val := by
  obtain ⟨ω, hω⟩ := pure_extension_factors hσ ρ h
  exact ⟨ω, hω, by rw [marginalBC_val, hω, traceA_reindex_kronecker]⟩

end Extension

end Anamnesis
