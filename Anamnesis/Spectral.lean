module

public import Anamnesis.Marginal
public import Anamnesis.Quantum.Matrix
public import Anamnesis.Support
public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Algebra.Star.UnitaryStarAlgAut
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Support inclusion and spectral functions of products

`Anamnesis.SuppLE ρ σ` says that the kernel of `σ` is contained in the kernel of `ρ`, the
support inclusion `supp ρ ⊆ supp σ` written without reference to a subspace.
`Anamnesis.suppLE_iff_mul_supportProj` identifies it with the algebraic form
`ρ * supportProj hσ = ρ`, `Anamnesis.SuppLE.exists_le_smul` upgrades it to Loewner domination
`ρ ≤ c • σ`, and `Anamnesis.SuppLE.map` transports it along a positive linear map.

`Anamnesis.supportProj_kronecker` and `Anamnesis.invSqrt_kronecker` split the two spectral
operators of `Anamnesis/Support.lean` across a Kronecker product, and
`Anamnesis.supportProj_submatrix_equiv`, `Anamnesis.invSqrt_submatrix_equiv` commute them with
reindexing. `Anamnesis.suppLE_kronecker_marginals` places a positive semidefinite matrix on a
product inside the product of the supports of its two marginals.

`Anamnesis.cfc_unitary_conj_diagonal` evaluates the continuous functional calculus through an
arbitrary unitary diagonalization rather than the canonical one, by Lagrange interpolation on the
finite spectrum; `Anamnesis.cfc_diagonal` and `Anamnesis.cfc_kronecker` are its two
specializations.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ρ σ τ : Matrix ι ι ℂ}

/-! ## Support inclusion as kernel inclusion -/

private theorem eq_zero_of_mulVec_eq_zero {M : Matrix ι ι ℂ} (h : ∀ v, M *ᵥ v = 0) : M = 0 := by
  ext i j
  simpa [Matrix.mulVec_single] using congrFun (h (Pi.single j 1)) i

/-- `supp ρ ⊆ supp σ`, stated as `ker σ ⊆ ker ρ`. -/
def SuppLE (ρ σ : Matrix ι ι ℂ) : Prop := ∀ v, σ *ᵥ v = 0 → ρ *ᵥ v = 0

omit [DecidableEq ι] in
theorem suppLE_refl (ρ : Matrix ι ι ℂ) : SuppLE ρ ρ := fun _ hv => hv

omit [DecidableEq ι] in
theorem suppLE_trans (h₁ : SuppLE ρ σ) (h₂ : SuppLE σ τ) : SuppLE ρ τ := fun v hv => h₁ v (h₂ v hv)

omit [DecidableEq ι] in
theorem suppLE_zero_left (σ : Matrix ι ι ℂ) : SuppLE (0 : Matrix ι ι ℂ) σ := fun _ _ => by simp

theorem SuppLE.eq_zero (h : SuppLE ρ 0) : ρ = 0 :=
  eq_zero_of_mulVec_eq_zero fun v => h v (by simp)

/-- The support projection annihilates the kernel of its matrix. -/
theorem supportProj_mulVec_eq_zero (hσ : σ.IsHermitian) {v : ι → ℂ} (hv : σ *ᵥ v = 0) :
    supportProj hσ *ᵥ v = 0 := by
  have hP : supportProj hσ = (cfc (fun x : ℝ => if x = 0 then 0 else x⁻¹) σ)ᴴ * σ := by
    have h := congrArg Matrix.conjTranspose (mul_pinv_eq_supportProj hσ)
    rw [Matrix.conjTranspose_mul, hσ, supportProj_isHermitian hσ] at h
    exact h.symm
  rw [hP, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]

protected theorem SuppLE.mul_supportProj (h : SuppLE ρ σ) (hσ : σ.IsHermitian) :
    ρ * supportProj hσ = ρ := by
  have hσP : σ * (1 - supportProj hσ) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, mul_supportProj hσ, sub_self]
  have key : ρ * (1 - supportProj hσ) = 0 := by
    refine eq_zero_of_mulVec_eq_zero fun v => ?_
    rw [← Matrix.mulVec_mulVec]
    exact h _ (by rw [Matrix.mulVec_mulVec, hσP, Matrix.zero_mulVec])
  rwa [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, eq_comm] at key

protected theorem SuppLE.supportProj_mul (h : SuppLE ρ σ) (hσ : σ.IsHermitian)
    (hρ : ρ.IsHermitian) : supportProj hσ * ρ = ρ := by
  have hc := congrArg Matrix.conjTranspose (h.mul_supportProj hσ)
  rwa [Matrix.conjTranspose_mul, supportProj_isHermitian hσ, hρ] at hc

theorem suppLE_of_mul_supportProj (hσ : σ.IsHermitian) (h : ρ * supportProj hσ = ρ) :
    SuppLE ρ σ := fun v hv => by
  rw [← h, ← Matrix.mulVec_mulVec, supportProj_mulVec_eq_zero hσ hv, Matrix.mulVec_zero]

theorem suppLE_iff_mul_supportProj (hσ : σ.IsHermitian) :
    SuppLE ρ σ ↔ ρ * supportProj hσ = ρ :=
  ⟨fun h => h.mul_supportProj hσ, suppLE_of_mul_supportProj hσ⟩

theorem suppLE_supportProj (hσ : σ.IsHermitian) : SuppLE (supportProj hσ) σ :=
  fun _ hv => supportProj_mulVec_eq_zero hσ hv

theorem suppLE_sqrt_self (hρ : ρ.PosSemidef) : SuppLE (sqrt ρ) ρ :=
  suppLE_of_mul_supportProj hρ.isHermitian (sqrt_mul_supportProj hρ)

protected theorem SuppLE.sqrt (h : SuppLE ρ σ) (hρ : ρ.PosSemidef) : SuppLE (sqrt ρ) σ :=
  suppLE_trans (suppLE_sqrt_self hρ) h

protected theorem SuppLE.sqrt_mul_supportProj (h : SuppLE ρ σ) (hρ : ρ.PosSemidef)
    (hσ : σ.IsHermitian) : sqrt ρ * supportProj hσ = sqrt ρ :=
  (h.sqrt hρ).mul_supportProj hσ

protected theorem SuppLE.supportProj_mul_sqrt (h : SuppLE ρ σ) (hρ : ρ.PosSemidef)
    (hσ : σ.IsHermitian) : supportProj hσ * sqrt ρ = sqrt ρ :=
  (h.sqrt hρ).supportProj_mul hσ (sqrt_isHermitian ρ)

/-- Support inclusion is inclusion of the support projections in the Loewner order. -/
protected theorem SuppLE.supportProj_le (h : SuppLE ρ σ) (hρ : ρ.IsHermitian)
    (hσ : σ.IsHermitian) : supportProj hρ ≤ supportProj hσ := by
  have h₁ : SuppLE (supportProj hρ) σ := suppLE_trans (suppLE_supportProj hρ) h
  have hmul : supportProj hρ * supportProj hσ = supportProj hρ := h₁.mul_supportProj hσ
  have hmul' : supportProj hσ * supportProj hρ = supportProj hρ :=
    h₁.supportProj_mul hσ (supportProj_isHermitian hρ)
  have hD : (supportProj hσ - supportProj hρ) * (supportProj hσ - supportProj hρ)
      = supportProj hσ - supportProj hρ := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, supportProj_mul_self hσ,
      supportProj_mul_self hρ, hmul, hmul']
    abel
  have hDH : (supportProj hσ - supportProj hρ).IsHermitian :=
    (supportProj_isHermitian hσ).sub (supportProj_isHermitian hρ)
  refine Matrix.le_iff.mpr ?_
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self (supportProj hσ - supportProj hρ)
  rwa [hDH, hD] at hpsd

/-- A Hermitian matrix is dominated in the Loewner order by a nonnegative multiple of the
identity. -/
theorem exists_smul_one_sub_posSemidef {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    ∃ c : ℝ, 0 ≤ c ∧ ((c : ℂ) • (1 : Matrix ι ι ℂ) - X).PosSemidef := by
  refine ⟨∑ i, |hX.eigenvalues i|, Finset.sum_nonneg fun i _ => abs_nonneg _, ?_⟩
  set c : ℝ := ∑ i, |hX.eigenvalues i| with hc
  have hle : ∀ i, 0 ≤ c - hX.eigenvalues i := fun i => by
    have h1 : hX.eigenvalues i ≤ |hX.eigenvalues i| := le_abs_self _
    have h2 : |hX.eigenvalues i| ≤ c :=
      Finset.single_le_sum (f := fun j => |hX.eigenvalues j|) (fun j _ => abs_nonneg _)
        (Finset.mem_univ i)
    linarith
  set U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  have hUU : U * star U = 1 := hX.eigenvectorUnitary.2.2
  have hspec : X = U * Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star U := by
    conv_lhs => rw [hX.spectral_theorem]
    rfl
  have hrew : (c : ℂ) • (1 : Matrix ι ι ℂ) - X
      = U * (Matrix.diagonal fun i => ((c - hX.eigenvalues i : ℝ) : ℂ)) * star U := by
    have hd : (Matrix.diagonal fun i => ((c - hX.eigenvalues i : ℝ) : ℂ))
        = (c : ℂ) • (1 : Matrix ι ι ℂ) - Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      exact congrArg Matrix.diagonal (funext fun i => by simp)
    rw [hd, Matrix.mul_sub, Matrix.sub_mul, ← hspec, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, hUU]
  rw [hrew, Matrix.star_eq_conjTranspose]
  exact (posSemidef_diagonal_ofReal hle).mul_mul_conjTranspose_same U

/-- Loewner domination: on `supp σ`, a positive semidefinite `ρ` is bounded by a multiple
of `σ`. -/
protected theorem SuppLE.exists_le_smul (h : SuppLE ρ σ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ∃ c : ℝ, 0 ≤ c ∧ ((c : ℂ) • σ - ρ).PosSemidef := by
  have hXpsd : (invSqrt hσ.isHermitian * ρ * invSqrt hσ.isHermitian).PosSemidef := by
    have hc := hρ.conjTranspose_mul_mul_same (invSqrt hσ.isHermitian)
    rwa [invSqrt_isHermitian hσ.isHermitian] at hc
  obtain ⟨c, hc0, hcX⟩ := exists_smul_one_sub_posSemidef hXpsd.isHermitian
  refine ⟨c, hc0, ?_⟩
  have key := hcX.mul_mul_conjTranspose_same (sqrt σ)
  rw [sqrt_conjTranspose] at key
  have hexp : sqrt σ * ((c : ℂ) • (1 : Matrix ι ι ℂ)
        - invSqrt hσ.isHermitian * ρ * invSqrt hσ.isHermitian) * sqrt σ = (c : ℂ) • σ - ρ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      sqrt_mul_self hσ]
    congr 1
    calc sqrt σ * (invSqrt hσ.isHermitian * ρ * invSqrt hσ.isHermitian) * sqrt σ
        = sqrt σ * invSqrt hσ.isHermitian * ρ * (invSqrt hσ.isHermitian * sqrt σ) := by
          simp only [Matrix.mul_assoc]
      _ = supportProj hσ.isHermitian * ρ * supportProj hσ.isHermitian := by
          rw [sqrt_mul_invSqrt hσ, invSqrt_mul_sqrt hσ]
      _ = ρ := by
          rw [h.supportProj_mul hσ.isHermitian hρ.isHermitian, h.mul_supportProj hσ.isHermitian]
  rwa [hexp] at key

omit [DecidableEq κ] in
/-- Support inclusion transfers along positive linear maps. -/
protected theorem SuppLE.map {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hΦ : ∀ M, M.PosSemidef → (Φ M).PosSemidef) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : SuppLE ρ σ) : SuppLE (Φ ρ) (Φ σ) := by
  obtain ⟨c, _, hc⟩ := h.exists_le_smul hρ hσ
  have hmap : ((c : ℂ) • Φ σ - Φ ρ).PosSemidef := by
    have hs := hΦ _ hc
    rwa [map_sub, map_smul] at hs
  intro v hv
  refine ((hΦ _ hρ).dotProduct_mulVec_zero_iff (x := v)).mp ?_
  have hne : (0 : ℂ) ≤ -(star v ⬝ᵥ (Φ ρ) *ᵥ v) := by
    have hle := hmap.dotProduct_mulVec_nonneg v
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, hv, smul_zero, zero_sub, dotProduct_neg] at hle
  exact le_antisymm (neg_nonneg.mp hne) ((hΦ _ hρ).dotProduct_mulVec_nonneg v)

/-! ## Kronecker products and reindexings -/

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem isHermitian_kronecker {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA, hB]

theorem supportProj_kronecker {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    supportProj (isHermitian_kronecker hA hB) = supportProj hA ⊗ₖ supportProj hB := by
  refine eq_supportProj_of _
    (isHermitian_kronecker (supportProj_isHermitian hA) (supportProj_isHermitian hB)) ?_
    (R := cfc (fun x : ℝ => if x = 0 then 0 else x⁻¹) A
      ⊗ₖ cfc (fun x : ℝ => if x = 0 then 0 else x⁻¹) B) ?_
  · rw [← Matrix.mul_kronecker_mul, supportProj_mul hA, supportProj_mul hB]
  · rw [← Matrix.mul_kronecker_mul, mul_pinv_eq_supportProj hA, mul_pinv_eq_supportProj hB]

theorem invSqrt_kronecker {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) :
    invSqrt (isHermitian_kronecker hA.1 hB.1) = invSqrt hA.1 ⊗ₖ invSqrt hB.1 := by
  refine (eq_invSqrt_of (hA.kronecker hB) ?_ ?_).symm
  · rw [sqrt_kronecker hA hB, ← Matrix.mul_kronecker_mul, sqrt_mul_invSqrt hA,
      sqrt_mul_invSqrt hB, supportProj_kronecker hA.1 hB.1]
  · rw [supportProj_kronecker hA.1 hB.1, ← Matrix.mul_kronecker_mul, supportProj_mul_invSqrt hA.1,
      supportProj_mul_invSqrt hB.1]

theorem supportProj_submatrix_equiv {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (e : κ ≃ ι) :
    supportProj (hA.submatrix e) = (supportProj hA).submatrix e e := by
  refine eq_supportProj_of _ ((supportProj_isHermitian hA).submatrix e) ?_
    (R := (cfc (fun x : ℝ => if x = 0 then 0 else x⁻¹) A).submatrix e e) ?_
  · rw [Matrix.submatrix_mul_equiv, supportProj_mul hA]
  · rw [Matrix.submatrix_mul_equiv, mul_pinv_eq_supportProj hA]

theorem invSqrt_submatrix_equiv {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (e : κ ≃ ι) :
    invSqrt (hA.1.submatrix e) = (invSqrt hA.1).submatrix e e := by
  refine (eq_invSqrt_of ((Matrix.posSemidef_submatrix_equiv e).mpr hA) ?_ ?_).symm
  · rw [sqrt_submatrix_equiv hA, Matrix.submatrix_mul_equiv, sqrt_mul_invSqrt hA,
      supportProj_submatrix_equiv hA.1 e]
  · rw [supportProj_submatrix_equiv hA.1 e, Matrix.submatrix_mul_equiv,
      supportProj_mul_invSqrt hA.1]

theorem suppLE_kronecker {ρ₁ σ₁ : Matrix ι ι ℂ} {ρ₂ σ₂ : Matrix κ κ ℂ} (h₁ : SuppLE ρ₁ σ₁)
    (h₂ : SuppLE ρ₂ σ₂) (hσ₁ : σ₁.IsHermitian) (hσ₂ : σ₂.IsHermitian) :
    SuppLE (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) := by
  refine suppLE_of_mul_supportProj (isHermitian_kronecker hσ₁ hσ₂) ?_
  rw [supportProj_kronecker hσ₁ hσ₂, ← Matrix.mul_kronecker_mul, h₁.mul_supportProj hσ₁,
    h₂.mul_supportProj hσ₂]

omit [DecidableEq ι] [DecidableEq κ] in
theorem suppLE_submatrix_equiv (h : SuppLE ρ σ) (e : κ ≃ ι) :
    SuppLE (ρ.submatrix e e) (σ.submatrix e e) := by
  intro v hv
  rw [Matrix.submatrix_mulVec_equiv] at hv ⊢
  have hker : σ *ᵥ (v ∘ ⇑e.symm) = 0 := by
    funext i
    simpa using congrFun hv (e.symm i)
  rw [h _ hker]
  rfl

/-- A positive semidefinite matrix on a product is supported in the product of the supports of
its two marginals. -/
theorem suppLE_kronecker_marginals {M : Matrix (ι × κ) (ι × κ) ℂ} (hM : M.PosSemidef) :
    SuppLE M (traceRight M ⊗ₖ traceLeft M) := by
  have hr : (traceRight M).IsHermitian := traceRight_isHermitian hM.isHermitian
  have hl : (traceLeft M).IsHermitian := traceLeft_isHermitian hM.isHermitian
  refine suppLE_of_mul_supportProj (isHermitian_kronecker hr hl) ?_
  have hsplit : supportProj hr ⊗ₖ supportProj hl
      = (supportProj hr ⊗ₖ (1 : Matrix κ κ ℂ))
        * ((1 : Matrix ι ι ℂ) ⊗ₖ supportProj hl) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [supportProj_kronecker hr hl, hsplit, ← Matrix.mul_assoc, mul_supportProj_right hM hr rfl,
    mul_supportProj_left hM hl rfl]

/-! ## The functional calculus through a given unitary diagonalization -/

/-- The real spectrum of a real diagonal matrix is contained in the range of its diagonal. -/
theorem spectrum_real_diagonal_subset (d : ι → ℝ) :
    spectrum ℝ (Matrix.diagonal fun i => ((d i : ℝ) : ℂ)) ⊆ Set.range d := by
  intro x hx
  by_contra hxr
  refine spectrum.mem_iff.mp hx ?_
  have hsub : algebraMap ℝ (Matrix ι ι ℂ) x - Matrix.diagonal (fun i => ((d i : ℝ) : ℂ))
      = Matrix.diagonal fun i => ((x - d i : ℝ) : ℂ) := by
    rw [Matrix.algebraMap_eq_diagonal, Matrix.diagonal_sub]
    exact congrArg Matrix.diagonal (funext fun i => by simp)
  rw [hsub, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  refine fun i => isUnit_iff_ne_zero.mpr ?_
  simp only [ne_eq, Complex.ofReal_eq_zero, sub_eq_zero]
  exact fun hxd => hxr ⟨i, hxd.symm⟩

/-- `Polynomial.aeval` of a real diagonal matrix is entrywise. -/
theorem aeval_diagonal (d : ι → ℝ) (p : Polynomial ℝ) :
    (Polynomial.aeval (Matrix.diagonal fun i => ((d i : ℝ) : ℂ))) p
      = Matrix.diagonal fun i => ((Polynomial.eval (d i) p : ℝ) : ℂ) := by
  have hD : (Matrix.diagonal fun i => ((d i : ℝ) : ℂ))
      = ((Matrix.diagonalAlgHom ℝ).comp (Complex.ofRealAm.compLeft ι)) d := rfl
  rw [hD, Polynomial.aeval_algHom_apply]
  show Matrix.diagonal (fun i => ((Polynomial.aeval d p i : ℝ) : ℂ)) = _
  exact congrArg Matrix.diagonal (funext fun i => by simp [Polynomial.aeval_fn_apply])

/-- The continuous functional calculus through any unitary diagonalization, not only the
canonical one. -/
theorem cfc_unitary_conj_diagonal {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * star U)
      = U * Matrix.diagonal (fun i => ((f (d i) : ℝ) : ℂ)) * star U := by
  classical
  set D : Matrix ι ι ℂ := Matrix.diagonal fun i => ((d i : ℝ) : ℂ) with hDdef
  set p : Polynomial ℝ := Lagrange.interpolate (Finset.image d Finset.univ) id f with hpdef
  have hp : ∀ i, Polynomial.eval (d i) p = f (d i) := fun i =>
    Lagrange.eval_interpolate_at_node (v := id) f (Set.injOn_id _) (by simp)
  have hDsa : IsSelfAdjoint D := isHermitian_diagonal_ofReal d
  have hAsa : IsSelfAdjoint (U * D * star U) := hDsa.conjugate U
  have hspec : spectrum ℝ (U * D * star U) = spectrum ℝ D :=
    Unitary.spectrum_star_right_conjugate (U := (⟨U, hU⟩ : unitary (Matrix ι ι ℂ)))
  have hcongr : cfc f (U * D * star U) = cfc (fun x => Polynomial.eval x p) (U * D * star U) := by
    refine cfc_congr fun x hx => ?_
    rw [hspec] at hx
    obtain ⟨i, rfl⟩ := spectrum_real_diagonal_subset d hx
    exact (hp i).symm
  have haeval : (Polynomial.aeval (U * D * star U)) p = U * (Polynomial.aeval D) p * star U := by
    simpa using Polynomial.aeval_algHom_apply
      (Unitary.conjStarAlgAut ℝ (Matrix ι ι ℂ) (⟨U, hU⟩ : unitary (Matrix ι ι ℂ))) D p
  rw [hcongr, cfc_polynomial p (U * D * star U) hAsa, haeval, hDdef, aeval_diagonal]
  exact congrArg (fun X => U * X * star U) (congrArg Matrix.diagonal (funext fun i => by
    rw [hp i]))

/-- The continuous functional calculus of a real diagonal matrix is entrywise. -/
theorem cfc_diagonal (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i => ((d i : ℝ) : ℂ))
      = Matrix.diagonal fun i => ((f (d i) : ℝ) : ℂ) := by
  simpa using cfc_unitary_conj_diagonal (Submonoid.one_mem (Matrix.unitaryGroup ι ℂ)) d f

theorem unitaryGroup_kronecker {U : Matrix ι ι ℂ} {W : Matrix κ κ ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hW : W ∈ Matrix.unitaryGroup κ ℂ) :
    U ⊗ₖ W ∈ Matrix.unitaryGroup (ι × κ) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hU hW ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, ← Matrix.mul_kronecker_mul,
    hU, hW, Matrix.one_kronecker_one]

/-- Diagonalization of a Kronecker product by the Kronecker product of the canonical eigenvector
unitaries. -/
theorem kronecker_eq_conj_diagonal {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    A ⊗ₖ B = ((hA.eigenvectorUnitary : Matrix ι ι ℂ) ⊗ₖ (hB.eigenvectorUnitary : Matrix κ κ ℂ))
        * Matrix.diagonal (fun q : ι × κ => ((hA.eigenvalues q.1 * hB.eigenvalues q.2 : ℝ) : ℂ))
        * star ((hA.eigenvectorUnitary : Matrix ι ι ℂ)
          ⊗ₖ (hB.eigenvectorUnitary : Matrix κ κ ℂ)) := by
  have hsA : A = (hA.eigenvectorUnitary : Matrix ι ι ℂ)
      * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
      * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  have hsB : B = (hB.eigenvectorUnitary : Matrix κ κ ℂ)
      * Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues)
      * star (hB.eigenvectorUnitary : Matrix κ κ ℂ) := by
    conv_lhs => rw [hB.spectral_theorem]
    rfl
  have hstar : star ((hA.eigenvectorUnitary : Matrix ι ι ℂ)
        ⊗ₖ (hB.eigenvectorUnitary : Matrix κ κ ℂ))
      = star (hA.eigenvectorUnitary : Matrix ι ι ℂ)
        ⊗ₖ star (hB.eigenvectorUnitary : Matrix κ κ ℂ) := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)
        ⊗ₖ Matrix.diagonal (RCLike.ofReal ∘ hB.eigenvalues)
      = Matrix.diagonal
        (fun q : ι × κ => ((hA.eigenvalues q.1 * hB.eigenvalues q.2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_kronecker_diagonal]
    exact congrArg Matrix.diagonal (funext fun q => by simp)
  conv_lhs => rw [hsA, hsB]
  rw [hstar, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul, hdiag]

/-- The continuous functional calculus of a Kronecker product of Hermitian matrices, computed on
the product eigenbasis. -/
theorem cfc_kronecker {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) (f : ℝ → ℝ) :
    cfc f (A ⊗ₖ B)
      = ((hA.eigenvectorUnitary : Matrix ι ι ℂ) ⊗ₖ (hB.eigenvectorUnitary : Matrix κ κ ℂ))
        * Matrix.diagonal
          (fun q : ι × κ => ((f (hA.eigenvalues q.1 * hB.eigenvalues q.2) : ℝ) : ℂ))
        * star ((hA.eigenvectorUnitary : Matrix ι ι ℂ)
          ⊗ₖ (hB.eigenvectorUnitary : Matrix κ κ ℂ)) := by
  rw [kronecker_eq_conj_diagonal hA hB]
  exact cfc_unitary_conj_diagonal
    (unitaryGroup_kronecker hA.eigenvectorUnitary.2 hB.eigenvectorUnitary.2)
    (fun q : ι × κ => hA.eigenvalues q.1 * hB.eigenvalues q.2) f

end Anamnesis
