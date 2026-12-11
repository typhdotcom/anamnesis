module

public import Anamnesis.Marginal
public import Anamnesis.Pure
public import Anamnesis.Quantum.Matrix
public import Anamnesis.State
public import Anamnesis.Support
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Entropy

`Anamnesis.matLog` is the matrix logarithm of the continuous functional calculus, with
`log 0 = 0`, and `Anamnesis.vonNeumannEntropy` is the spectral von Neumann entropy
`S(ρ) = ∑ i, negMulLog λ_i`, shown equal to `-Tr (ρ log ρ)`, nonnegative, invariant under
reindexing, and zero on pure states.

`Anamnesis.relEntropy ρ σ = Tr (ρ (log ρ - log σ))` is the Umegaki relative entropy, meaningful
on pairs with `supp ρ ⊆ supp σ`, and `Anamnesis.cmi` is conditional mutual information built from
the four actual marginals of a tripartite state.

`Anamnesis.overlapWeight` collects the transition weights `|⟨u_i, v_j⟩|²` between the eigenbases
of two Hermitian matrices. They form a doubly stochastic array
(`Anamnesis.sum_overlapWeight_left`, `Anamnesis.sum_overlapWeight_right`), they diagonalize every
trace pairing of two functional calculi (`Anamnesis.trace_cfc_mul_cfc`), and they vanish across a
support inclusion (`Anamnesis.overlapWeight_eq_zero`). The consequence is the spectral form
`Anamnesis.relEntropy_eq_sum` of relative entropy.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]
variable {A ρ σ : Matrix ι ι ℂ}

/-! ## The functional calculus in spectral coordinates -/

section Spectral

/-- Continuity on the real spectrum, which is finite for a matrix. -/
private theorem contOn (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  Matrix.finite_real_spectrum.continuousOn f

/-- The continuous functional calculus written through the spectral theorem. -/
theorem cfc_eq_conj_diagonal (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A = (hA.eigenvectorUnitary : Matrix ι ι ℂ)
      * Matrix.diagonal (fun i => ((f (hA.eigenvalues i) : ℝ) : ℂ))
      * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rw [hA.cfc_eq f, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rfl

/-- The identity function through the functional calculus. -/
private theorem cfc_self (hA : A.IsHermitian) : cfc (fun x : ℝ => x) A = A :=
  cfc_id' ℝ A hA

/-- The cast of a squared modulus is the product with the conjugate. -/
private theorem ofReal_norm_sq (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.sq_norm, Complex.star_def, Complex.mul_conj]

/-- Peeling a unitary off the left of a conjugation. -/
private theorem conj_left {W : Matrix ι ι ℂ} (hW : star W * W = 1) (D : Matrix ι ι ℂ) :
    star W * (W * D * star W) = D * star W := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul]

/-- Peeling a unitary off the right of a conjugation. -/
private theorem conj_right {W : Matrix ι ι ℂ} (hW : star W * W = 1) (D : Matrix ι ι ℂ) :
    W * D * star W * W = W * D := by
  rw [Matrix.mul_assoc, hW, Matrix.mul_one]

/-- The real spectrum of a real diagonal matrix is the range of its diagonal. -/
theorem spectrum_real_diagonal_ofReal (v : ι → ℝ) :
    spectrum ℝ (Matrix.diagonal fun i => ((v i : ℝ) : ℂ)) = Set.range v := by
  rw [← spectrum.preimage_algebraMap ℂ, spectrum_diagonal]
  ext x
  simp [Complex.ofReal_inj, eq_comm]

/-- The continuous functional calculus of a real diagonal matrix is diagonal, entrywise. -/
theorem cfc_diagonal_ofReal (f : ℝ → ℝ) (v : ι → ℝ) :
    cfc f (Matrix.diagonal fun i => ((v i : ℝ) : ℂ))
      = Matrix.diagonal fun i => ((f (v i) : ℝ) : ℂ) := by
  classical
  obtain ⟨p, hp⟩ : ∃ p : Polynomial ℝ, ∀ i : ι, Polynomial.eval (v i) p = f (v i) :=
    ⟨Lagrange.interpolate (Finset.image v Finset.univ) id f, fun i =>
      Lagrange.eval_interpolate_at_node (v := id) f Function.injective_id.injOn
        (Finset.mem_image_of_mem v (Finset.mem_univ i))⟩
  have key : cfc (fun x => Polynomial.eval x p) (Matrix.diagonal fun i => ((v i : ℝ) : ℂ))
      = cfc f (Matrix.diagonal fun i => ((v i : ℝ) : ℂ)) := by
    refine cfc_congr ?_
    intro x hx
    rw [spectrum_real_diagonal_ofReal v] at hx
    obtain ⟨i, rfl⟩ := hx
    exact hp i
  have hpoly := cfc_polynomial p (Matrix.diagonal fun i => ((v i : ℝ) : ℂ))
    (isHermitian_diagonal_ofReal v)
  rw [← key, hpoly,
    show (Matrix.diagonal fun i => ((v i : ℝ) : ℂ))
      = (Matrix.diagonalAlgHom (n := ι) ℝ) (fun i => ((v i : ℝ) : ℂ)) from rfl,
    Polynomial.aeval_algHom_apply]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  have h2 : (Polynomial.aeval (fun i => ((v i : ℝ) : ℂ))) p i
      = (Polynomial.aeval (((v i : ℝ) : ℂ))) p :=
    (Polynomial.aeval_algHom_apply (Pi.evalAlgHom ℝ (fun _ : ι => ℂ) i) _ _).symm
  have h3 : (Polynomial.aeval (((v i : ℝ) : ℂ))) p = ((Polynomial.eval (v i) p : ℝ) : ℂ) := by
    rw [show (((v i : ℝ) : ℂ)) = (algebraMap ℝ ℂ) (v i) from rfl,
      Polynomial.aeval_algebraMap_apply]
    simp
  show (Polynomial.aeval (fun i => ((v i : ℝ) : ℂ))) p i = _
  rw [h2, h3, hp i]

end Spectral

/-! ## The matrix logarithm -/

section MatLog

/-- The matrix logarithm by the functional calculus, with `log 0 = 0`. -/
noncomputable def matLog (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := cfc Real.log A

theorem matLog_def (A : Matrix ι ι ℂ) : matLog A = cfc Real.log A := rfl

/-- The matrix logarithm in spectral coordinates. -/
theorem matLog_eq (hA : A.IsHermitian) :
    matLog A = (hA.eigenvectorUnitary : Matrix ι ι ℂ)
      * Matrix.diagonal (fun i => ((Real.log (hA.eigenvalues i) : ℝ) : ℂ))
      * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) :=
  cfc_eq_conj_diagonal hA Real.log

theorem matLog_isHermitian (_hA : A.IsHermitian) : (matLog A).IsHermitian :=
  cfc_predicate _ A

/-- The logarithm of a real diagonal matrix is diagonal, entrywise. -/
theorem matLog_diagonal (d : ι → ℝ) :
    matLog (Matrix.diagonal fun i => ((d i : ℝ) : ℂ))
      = Matrix.diagonal fun i => ((Real.log (d i) : ℝ) : ℂ) :=
  cfc_diagonal_ofReal Real.log d

@[simp]
theorem matLog_zero : matLog (0 : Matrix ι ι ℂ) = 0 := by
  have h : (0 : Matrix ι ι ℂ) = Matrix.diagonal fun _ : ι => ((0 : ℝ) : ℂ) := by simp
  rw [h, matLog_diagonal]
  simp

@[simp]
theorem matLog_one : matLog (1 : Matrix ι ι ℂ) = 0 := by
  have h : (1 : Matrix ι ι ℂ) = Matrix.diagonal fun _ : ι => ((1 : ℝ) : ℂ) := by
    simp [Matrix.diagonal_one]
  rw [h, matLog_diagonal]
  simp

end MatLog

/-! ## Eigenvalue bounds of a density operator -/

namespace Density

/-- Eigenvalue bounds of a density operator. -/
theorem eigenvalues_nonneg (ρ : Density ι) (i : ι) : 0 ≤ ρ.isHermitian.eigenvalues i :=
  ρ.posSemidef.eigenvalues_nonneg i

theorem sum_eigenvalues (ρ : Density ι) : ∑ i, ρ.isHermitian.eigenvalues i = 1 := by
  have h : (∑ i, ((ρ.isHermitian.eigenvalues i : ℝ) : ℂ)) = 1 :=
    (ρ.isHermitian.trace_eq_sum_eigenvalues).symm.trans ρ.trace_eq_one
  exact_mod_cast h

theorem eigenvalues_le_one (ρ : Density ι) (i : ι) : ρ.isHermitian.eigenvalues i ≤ 1 :=
  ρ.sum_eigenvalues ▸
    Finset.single_le_sum (fun j _ => ρ.eigenvalues_nonneg j) (Finset.mem_univ i)

end Density

/-! ## Trace pairings through the spectral weights -/

section Weights

/-- Transition weights `|⟨u_i, v_j⟩|²` between the eigenbases of two Hermitian matrices. -/
noncomputable def overlapWeight (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (i j : ι) : ℝ :=
  ‖(star (hρ.eigenvectorUnitary : Matrix ι ι ℂ) * (hσ.eigenvectorUnitary : Matrix ι ι ℂ)) i j‖ ^ 2

theorem overlapWeight_nonneg (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (i j : ι) :
    0 ≤ overlapWeight hρ hσ i j :=
  sq_nonneg _

/-- The product of a star and a unitary is unitary. -/
private theorem star_mul_unitary {U V : Matrix ι ι ℂ} (hU : star U * U = 1)
    (hU' : U * star U = 1) (hV : star V * V = 1) (hV' : V * star V = 1) :
    star (star U * V) * (star U * V) = 1 ∧ (star U * V) * star (star U * V) = 1 := by
  have hs : star (star U * V) = star V * U := by rw [star_mul, star_star]
  refine ⟨?_, ?_⟩
  · rw [hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U, hU', Matrix.one_mul, hV]
  · rw [hs]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc V, hV', Matrix.one_mul, hU]

/-- The eigenvector unitaries are unitary. -/
private theorem eigen_unitary (hA : A.IsHermitian) :
    star (hA.eigenvectorUnitary : Matrix ι ι ℂ) * (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1
      ∧ (hA.eigenvectorUnitary : Matrix ι ι ℂ)
        * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) = 1 :=
  ⟨Unitary.coe_star_mul_self _, Unitary.coe_mul_star_self _⟩

theorem sum_overlapWeight_left (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (j : ι) :
    ∑ i, overlapWeight hρ hσ i j = 1 := by
  have h := (star_mul_unitary (eigen_unitary hρ).1 (eigen_unitary hρ).2 (eigen_unitary hσ).1
    (eigen_unitary hσ).2).1
  have hjj := congrFun (congrFun h j) j
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hjj
  have hc : ∑ i, ((overlapWeight hρ hσ i j : ℝ) : ℂ) = 1 := by
    rw [← hjj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [overlapWeight, ofReal_norm_sq, Matrix.star_apply]
    ring
  exact_mod_cast hc

theorem sum_overlapWeight_right (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (i : ι) :
    ∑ j, overlapWeight hρ hσ i j = 1 := by
  have h := (star_mul_unitary (eigen_unitary hρ).1 (eigen_unitary hρ).2 (eigen_unitary hσ).1
    (eigen_unitary hσ).2).2
  have hii := congrFun (congrFun h i) i
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at hii
  have hc : ∑ j, ((overlapWeight hρ hσ i j : ℝ) : ℂ) = 1 := by
    rw [← hii]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [overlapWeight, ofReal_norm_sq, Matrix.star_apply]
  exact_mod_cast hc

theorem overlapWeight_symm (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (i j : ι) :
    overlapWeight hρ hσ i j = overlapWeight hσ hρ j i := by
  rw [overlapWeight, overlapWeight,
    show star (hσ.eigenvectorUnitary : Matrix ι ι ℂ) * (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
      = star (star (hρ.eigenvectorUnitary : Matrix ι ι ℂ)
        * (hσ.eigenvectorUnitary : Matrix ι ι ℂ)) by rw [star_mul, star_star],
    Matrix.star_apply, norm_star]

/-- The trace pairing of two conjugated diagonals, entrywise in the transition array. -/
private theorem trace_conj_diagonal_mul {U V : Matrix ι ι ℂ} (hU : star U * U = 1)
    (hU' : U * star U = 1) (df dg : ι → ℂ) :
    (U * Matrix.diagonal df * star U * (V * Matrix.diagonal dg * star V)).trace
      = ∑ i, ∑ j, df i * dg j * ((star U * V) i j * star ((star U * V) i j)) := by
  have key : star U * (U * Matrix.diagonal df * star U * (V * Matrix.diagonal dg * star V)) * U
      = Matrix.diagonal df * (star U * V) * Matrix.diagonal dg * star (star U * V) := by
    rw [show star (star U * V) = star V * U by rw [star_mul, star_star]]
    calc star U * (U * Matrix.diagonal df * star U * (V * Matrix.diagonal dg * star V)) * U
        = star U * (U * Matrix.diagonal df * star U)
            * (V * Matrix.diagonal dg * star V * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal df * star U * (V * Matrix.diagonal dg * star V * U) := by
            rw [conj_left hU]
      _ = Matrix.diagonal df * (star U * V) * Matrix.diagonal dg * (star V * U) := by
            simp only [Matrix.mul_assoc]
  have hcyc : ∀ M : Matrix ι ι ℂ, (star U * M * U).trace = M.trace := fun M => by
    rw [Matrix.trace_mul_cycle, hU', Matrix.one_mul]
  have htr : (U * Matrix.diagonal df * star U * (V * Matrix.diagonal dg * star V)).trace
      = (Matrix.diagonal df * (star U * V) * Matrix.diagonal dg * star (star U * V)).trace := by
    rw [← hcyc (U * Matrix.diagonal df * star U * (V * Matrix.diagonal dg * star V)), key]
  have hN : ∀ i j : ι,
      (Matrix.diagonal df * (star U * V) * Matrix.diagonal dg) i j
        = df i * (star U * V) i j * dg j := by
    intro i j
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  rw [htr]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hN, Matrix.star_apply]
  ring

/-- The master pairing formula: `Tr (f(ρ) g(σ)) = Σ_{i,j} f(a_i) g(b_j) w_{ij}`. -/
theorem trace_cfc_mul_cfc (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (f g : ℝ → ℝ) :
    (cfc f ρ * cfc g σ).trace
      = ∑ i, ∑ j, ((f (hρ.eigenvalues i) * g (hσ.eigenvalues j)
        * overlapWeight hρ hσ i j : ℝ) : ℂ) := by
  rw [cfc_eq_conj_diagonal hρ f, cfc_eq_conj_diagonal hσ g,
    trace_conj_diagonal_mul (eigen_unitary hρ).1 (eigen_unitary hρ).2]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [overlapWeight, Complex.ofReal_mul, Complex.ofReal_mul, ofReal_norm_sq]

theorem trace_mul_cfc (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (g : ℝ → ℝ) :
    (ρ * cfc g σ).trace
      = ∑ i, ∑ j, ((hρ.eigenvalues i * g (hσ.eigenvalues j)
        * overlapWeight hρ hσ i j : ℝ) : ℂ) := by
  conv_lhs => rw [← cfc_self hρ]
  exact trace_cfc_mul_cfc hρ hσ (fun x => x) g

theorem trace_cfc (hρ : ρ.IsHermitian) (f : ℝ → ℝ) :
    (cfc f ρ).trace = ∑ i, ((f (hρ.eigenvalues i) : ℝ) : ℂ) := by
  rw [cfc_eq_conj_diagonal hρ f, Matrix.trace_mul_cycle, (eigen_unitary hρ).1, Matrix.one_mul,
    Matrix.trace_diagonal]

theorem trace_mul_matLog_self (hρ : ρ.IsHermitian) :
    (ρ * matLog ρ).trace
      = ∑ i, ((hρ.eigenvalues i * Real.log (hρ.eigenvalues i) : ℝ) : ℂ) := by
  have hmul : ρ * matLog ρ = cfc (fun x => x * Real.log x) ρ := by
    rw [matLog_def, cfc_mul _ _ ρ (contOn _) (contOn _), cfc_self hρ]
  rw [hmul, trace_cfc hρ]

end Weights

/-! ## Von Neumann entropy -/

section VonNeumann

/-- von Neumann entropy, spectral, natural logarithm, `0 log 0 = 0`. -/
noncomputable def vonNeumannEntropy (ρ : Density ι) : ℝ :=
  ∑ i, Real.negMulLog (ρ.isHermitian.eigenvalues i)

/-- Entropy is nonnegative. -/
theorem vonNeumannEntropy_nonneg (ρ : Density ι) : 0 ≤ vonNeumannEntropy ρ :=
  Finset.sum_nonneg fun i _ =>
    Real.negMulLog_nonneg (ρ.eigenvalues_nonneg i) (ρ.eigenvalues_le_one i)

theorem vonNeumannEntropy_eq_sum_cfc (ρ : Density ι) :
    vonNeumannEntropy ρ
      = -(∑ i, ρ.isHermitian.eigenvalues i * Real.log (ρ.isHermitian.eigenvalues i)) := by
  rw [vonNeumannEntropy, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.negMulLog, neg_mul]

/-- The trace form `S(ρ) = −Tr (ρ log ρ)`. -/
theorem vonNeumannEntropy_eq_neg_trace (ρ : Density ι) :
    vonNeumannEntropy ρ = -((ρ.val * matLog ρ.val).trace.re) := by
  rw [trace_mul_matLog_self ρ.isHermitian, vonNeumannEntropy_eq_sum_cfc, ← Complex.ofReal_sum,
    Complex.ofReal_re]

/-- The trace of a positive semidefinite matrix is the cast of its own real part. -/
theorem trace_re_of_posSemidef (hA : A.PosSemidef) : ((A.trace.re : ℝ) : ℂ) = A.trace := by
  have h : A.trace = ((∑ i, hA.isHermitian.eigenvalues i : ℝ) : ℂ) := by
    rw [hA.isHermitian.trace_eq_sum_eigenvalues, Complex.ofReal_sum]
    rfl
  rw [h, Complex.ofReal_re]

/-- The eigenvalues of a Hermitian idempotent are idempotent scalars. -/
theorem eigenvalues_mul_self (hA : A.IsHermitian) (h : A * A = A) (i : ι) :
    hA.eigenvalues i * hA.eigenvalues i = hA.eigenvalues i := by
  have h1 : cfc (fun x : ℝ => x * x) A = cfc (fun x : ℝ => x) A := by
    rw [cfc_mul _ _ A (contOn _) (contOn _), cfc_self hA, h]
  exact eqOn_of_cfc_eq_cfc h1 (contOn _) (contOn _) hA (hA.eigenvalues_mem_spectrum_real i)

/-- A pure state has zero entropy. -/
theorem vonNeumannEntropy_of_isPure (ρ : Density ι) (h : IsPure ρ) : vonNeumannEntropy ρ = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hsq : ρ.isHermitian.eigenvalues i * (ρ.isHermitian.eigenvalues i - 1) = 0 := by
    rw [mul_sub, mul_one, eigenvalues_mul_self ρ.isHermitian h.mul_self i, sub_self]
  rcases mul_eq_zero.mp hsq with h0 | h1
  · rw [h0, Real.negMulLog_zero]
  · rw [sub_eq_zero.mp h1, Real.negMulLog_one]

/-- Entropy is a spectral invariant, hence invariant under reindexing the matrix. -/
theorem vonNeumannEntropy_submatrix_equiv (ρ : Density ι) (e : κ ≃ ι) (ρ' : Density κ)
    (h : ρ'.val = ρ.val.submatrix e e) : vonNeumannEntropy ρ' = vonNeumannEntropy ρ := by
  have hchar : ρ'.val.charpoly = ρ.val.charpoly := by
    rw [h, show ρ.val.submatrix e e = Matrix.reindex e.symm e.symm ρ.val from rfl,
      Matrix.charpoly_reindex]
  have hroots : Multiset.map (RCLike.ofReal (K := ℂ) ∘ ρ'.isHermitian.eigenvalues)
      (Finset.univ : Finset κ).val
      = Multiset.map (RCLike.ofReal (K := ℂ) ∘ ρ.isHermitian.eigenvalues)
        (Finset.univ : Finset ι).val := by
    rw [← ρ'.isHermitian.roots_charpoly_eq_eigenvalues,
      ← ρ.isHermitian.roots_charpoly_eq_eigenvalues, hchar]
  have hmap := congrArg (Multiset.map (fun z : ℂ => Real.negMulLog z.re)) hroots
  rw [Multiset.map_map, Multiset.map_map] at hmap
  simp only [Function.comp_def] at hmap
  exact congrArg Multiset.sum hmap

end VonNeumann

/-! ## Relative entropy and conditional mutual information -/

section Relative

/-- Umegaki relative entropy on matrices; meaningful on pairs with `supp ρ ⊆ supp σ`. -/
noncomputable def relEntropy (ρ σ : Matrix ι ι ℂ) : ℝ := (ρ * (matLog ρ - matLog σ)).trace.re

theorem relEntropy_self (ρ : Matrix ι ι ℂ) : relEntropy ρ ρ = 0 := by
  rw [relEntropy, sub_self, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re]

/-- Conditional mutual information from the actual four marginals. -/
noncomputable def cmi (ρ : Density (ιA × ιB × ιC)) : ℝ :=
  vonNeumannEntropy (marginalAB ρ) + vonNeumannEntropy (marginalBC ρ)
    - vonNeumannEntropy (marginalB ρ) - vonNeumannEntropy ρ

/-- Support inclusion kills the weights between the range of `ρ` and the kernel of `σ`. -/
theorem overlapWeight_eq_zero (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : ρ * supportProj hσ.1 = ρ) {i j : ι} (hi : hρ.1.eigenvalues i ≠ 0)
    (hj : hσ.1.eigenvalues j = 0) : overlapWeight hρ.1 hσ.1 i j = 0 := by
  have hspec : ρ = (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
      * Matrix.diagonal (fun i => ((hρ.1.eigenvalues i : ℝ) : ℂ))
      * star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ) := by
    conv_lhs => rw [← cfc_self hρ.1]
    exact cfc_eq_conj_diagonal hρ.1 _
  have hproj : supportProj hσ.1 = (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)
      * Matrix.diagonal
        (fun j => (((if hσ.1.eigenvalues j = 0 then (0 : ℝ) else 1) : ℝ) : ℂ))
      * star (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) := by
    rw [supportProj_def, cfc_eq_conj_diagonal hσ.1]
  have key : Matrix.diagonal (fun i => ((hρ.1.eigenvalues i : ℝ) : ℂ))
      * (star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
        * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ))
      * Matrix.diagonal
        (fun j => (((if hσ.1.eigenvalues j = 0 then (0 : ℝ) else 1) : ℝ) : ℂ))
      = Matrix.diagonal (fun i => ((hρ.1.eigenvalues i : ℝ) : ℂ))
        * (star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
          * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)) := by
    have hL := conj_left (eigen_unitary hρ.1).1
      (Matrix.diagonal (fun i => ((hρ.1.eigenvalues i : ℝ) : ℂ)))
    have hR := conj_right (eigen_unitary hσ.1).1
      (Matrix.diagonal (fun j => (((if hσ.1.eigenvalues j = 0 then (0 : ℝ) else 1) : ℝ) : ℂ)))
    rw [hspec, hproj] at h
    calc Matrix.diagonal (fun i => ((hρ.1.eigenvalues i : ℝ) : ℂ))
          * (star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
            * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ))
          * Matrix.diagonal
            (fun j => (((if hσ.1.eigenvalues j = 0 then (0 : ℝ) else 1) : ℝ) : ℂ))
        = (Matrix.diagonal (fun i => ((hρ.1.eigenvalues i : ℝ) : ℂ))
            * star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ))
          * ((hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal
            (fun j => (((if hσ.1.eigenvalues j = 0 then (0 : ℝ) else 1) : ℝ) : ℂ))) := by
          simp only [Matrix.mul_assoc]
      _ = (star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
            * ((hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
              * Matrix.diagonal (fun i => ((hρ.1.eigenvalues i : ℝ) : ℂ))
              * star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)))
          * ((hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal
              (fun j => (((if hσ.1.eigenvalues j = 0 then (0 : ℝ) else 1) : ℝ) : ℂ))
            * star (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)
            * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)) := by rw [hL, hR]
      _ = star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
          * ((hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
              * Matrix.diagonal (fun i => ((hρ.1.eigenvalues i : ℝ) : ℂ))
              * star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
            * ((hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) * Matrix.diagonal
                (fun j => (((if hσ.1.eigenvalues j = 0 then (0 : ℝ) else 1) : ℝ) : ℂ))
              * star (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)))
          * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) := by simp only [Matrix.mul_assoc]
      _ = star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
          * ((hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
            * Matrix.diagonal (fun i => ((hρ.1.eigenvalues i : ℝ) : ℂ))
            * star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ))
          * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) := by rw [h]
      _ = Matrix.diagonal (fun i => ((hρ.1.eigenvalues i : ℝ) : ℂ))
            * star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
          * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) := by rw [hL]
      _ = Matrix.diagonal (fun i => ((hρ.1.eigenvalues i : ℝ) : ℂ))
          * (star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
            * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)) := by simp only [Matrix.mul_assoc]
  have hentry := congrFun (congrFun key i) j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hj, ite_eq_left rfl] at hentry
  have hane : ((hρ.1.eigenvalues i : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hi
  have hT : (star (hρ.1.eigenvectorUnitary : Matrix ι ι ℂ)
      * (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ)) i j = 0 := by
    simpa [hane] using hentry
  rw [overlapWeight, hT]
  simp

/-- The spectral form of relative entropy: it is the weighted sum of the scalar log differences.
The hypothesis `supp ρ ⊆ supp σ` is what makes the right-hand side finite in the intended sense;
the identity itself is unconditional. -/
theorem relEntropy_eq_sum (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relEntropy ρ σ = ∑ i, ∑ j, overlapWeight hρ.1 hσ.1 i j
      * (hρ.1.eigenvalues i * (Real.log (hρ.1.eigenvalues i)
        - Real.log (hσ.1.eigenvalues j))) := by
  have h2 : (ρ * matLog σ).trace
      = ∑ i, ∑ j, ((hρ.1.eigenvalues i * Real.log (hσ.1.eigenvalues j)
        * overlapWeight hρ.1 hσ.1 i j : ℝ) : ℂ) := by
    rw [matLog_def]
    exact trace_mul_cfc hρ.1 hσ.1 Real.log
  have hfirst : ∑ i, ((hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i) : ℝ) : ℂ)
      = ∑ i, ∑ j, ((hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i)
        * overlapWeight hρ.1 hσ.1 i j : ℝ) : ℂ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Complex.ofReal_sum, ← Finset.mul_sum, sum_overlapWeight_right hρ.1 hσ.1 i, mul_one]
  rw [relEntropy, Matrix.mul_sub, Matrix.trace_sub, trace_mul_matLog_self hρ.1, h2, hfirst]
  rw [← Finset.sum_sub_distrib]
  rw [show (∑ i, (∑ j, ((hρ.1.eigenvalues i * Real.log (hρ.1.eigenvalues i)
      * overlapWeight hρ.1 hσ.1 i j : ℝ) : ℂ)
    - ∑ j, ((hρ.1.eigenvalues i * Real.log (hσ.1.eigenvalues j)
      * overlapWeight hρ.1 hσ.1 i j : ℝ) : ℂ)))
      = ((∑ i, ∑ j, overlapWeight hρ.1 hσ.1 i j
        * (hρ.1.eigenvalues i * (Real.log (hρ.1.eigenvalues i)
          - Real.log (hσ.1.eigenvalues j))) : ℝ) : ℂ) from ?_, Complex.ofReal_re]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

end Relative

end Anamnesis
