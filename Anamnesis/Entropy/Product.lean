module

public import Anamnesis.Entropy
public import Anamnesis.Marginal
public import Anamnesis.Pure
public import Anamnesis.Spectral
public import Anamnesis.State
public import Anamnesis.Support
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Prod

/-!
# Relative entropy against a product reference

`Anamnesis.matLog_kronecker` computes `log (A ⊗ B)` as `(log A ⊗ 1 + 1 ⊗ log B)` compressed to the
support of `A ⊗ B`, and `Anamnesis.trace_mul_matLog_kronecker` turns the resulting trace pairing
into the two marginal pairings. Together with the reindexing laws
`Anamnesis.cfc_submatrix_equiv`, `Anamnesis.matLog_submatrix_equiv` and
`Anamnesis.relEntropy_submatrix_equiv` they give the binary identity
`Anamnesis.relEntropy_marginal_kronecker`: the relative entropy of a state against the product of
its own two marginals is `S(ρ_L) + S(ρ_R) − S(ρ)`.

On a tripartite state the same identity in the two tensor orders `A ⊗ (BC)` and `(AB) ⊗ C`
expresses conditional mutual information as the gap between two relative entropies,
`Anamnesis.cmi_eq_relEntropy_sub` and `Anamnesis.cmi_eq_relEntropy_sub'`, with
`Anamnesis.traceC_marginalA_kronecker_marginalBC` and
`Anamnesis.traceA_reindex_marginalAB_kronecker_marginalC` identifying the partial traces of the
two reference states.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]
variable {A ρ σ : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}

/-! ## The logarithm of a Kronecker product -/

section Kronecker

/-- `log (x y) = (log x + log y) [x ≠ 0] [y ≠ 0]`. -/
private theorem log_mul_indicator (x y : ℝ) :
    Real.log (x * y)
      = (Real.log x + Real.log y)
        * ((if x = 0 then (0 : ℝ) else 1) * (if y = 0 then (0 : ℝ) else 1)) := by
  by_cases hx : x = 0
  · simp [hx]
  · by_cases hy : y = 0
    · simp [hy]
    · rw [Real.log_mul hx hy]
      simp [hx, hy]

/-- A Kronecker product of unitary conjugations of real diagonals is one such conjugation. -/
private theorem kronecker_conj_diagonal {U : Matrix ι ι ℂ} {W : Matrix κ κ ℂ} (d : ι → ℝ)
    (e : κ → ℝ) (g : ι × κ → ℝ) (hg : ∀ q : ι × κ, g q = d q.1 * e q.2) :
    (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * star U)
        ⊗ₖ (W * Matrix.diagonal (fun j => ((e j : ℝ) : ℂ)) * star W)
      = (U ⊗ₖ W) * Matrix.diagonal (fun q : ι × κ => ((g q : ℝ) : ℂ)) * star (U ⊗ₖ W) := by
  have hstar : star (U ⊗ₖ W) = star U ⊗ₖ star W := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
  rw [hstar, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
    Matrix.diagonal_kronecker_diagonal]
  refine congrArg (fun X : Matrix (ι × κ) (ι × κ) ℂ => (U ⊗ₖ W) * X * (star U ⊗ₖ star W)) ?_
  exact congrArg Matrix.diagonal (funext fun q => by rw [hg q, Complex.ofReal_mul])

/-- `log (A ⊗ B) = (log A ⊗ 1 + 1 ⊗ log B) (P_A ⊗ P_B)` for positive semidefinite `A`, `B`. -/
theorem matLog_kronecker (hA : A.PosSemidef) (hB : B.PosSemidef) :
    matLog (A ⊗ₖ B)
      = (matLog A ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ matLog B)
        * (supportProj hA.1 ⊗ₖ supportProj hB.1) := by
  set U : Matrix ι ι ℂ := (hA.1.eigenvectorUnitary : Matrix ι ι ℂ) with hUd
  set W : Matrix κ κ ℂ := (hB.1.eigenvectorUnitary : Matrix κ κ ℂ) with hWd
  set a : ι → ℝ := hA.1.eigenvalues with had
  set b : κ → ℝ := hB.1.eigenvalues with hbd
  have hUWs : star (U ⊗ₖ W) * (U ⊗ₖ W) = 1 := by
    rw [hUd, hWd]
    exact Matrix.mem_unitaryGroup_iff'.mp
      (unitaryGroup_kronecker hA.1.eigenvectorUnitary.2 hB.1.eigenvectorUnitary.2)
  have hIA : (1 : Matrix ι ι ℂ) = U * Matrix.diagonal (fun _ : ι => ((1 : ℝ) : ℂ)) * star U := by
    rw [show (Matrix.diagonal fun _ : ι => ((1 : ℝ) : ℂ)) = 1 by simp, Matrix.mul_one, hUd]
    exact hA.1.eigenvectorUnitary.2.2.symm
  have hIB : (1 : Matrix κ κ ℂ) = W * Matrix.diagonal (fun _ : κ => ((1 : ℝ) : ℂ)) * star W := by
    rw [show (Matrix.diagonal fun _ : κ => ((1 : ℝ) : ℂ)) = 1 by simp, Matrix.mul_one, hWd]
    exact hB.1.eigenvectorUnitary.2.2.symm
  have hLA : matLog A = U * Matrix.diagonal (fun i => ((Real.log (a i) : ℝ) : ℂ)) * star U := by
    rw [hUd, had]
    exact matLog_eq hA.1
  have hLB : matLog B = W * Matrix.diagonal (fun j => ((Real.log (b j) : ℝ) : ℂ)) * star W := by
    rw [hWd, hbd]
    exact matLog_eq hB.1
  have hPA : supportProj hA.1
      = U * Matrix.diagonal (fun i => (((if a i = 0 then (0 : ℝ) else 1) : ℝ) : ℂ)) * star U := by
    rw [hUd, had, supportProj_def, cfc_eq_conj_diagonal hA.1]
  have hPB : supportProj hB.1
      = W * Matrix.diagonal (fun j => (((if b j = 0 then (0 : ℝ) else 1) : ℝ) : ℂ)) * star W := by
    rw [hWd, hbd, supportProj_def, cfc_eq_conj_diagonal hB.1]
  have hkey : ∀ D₁ D₂ D₃ : Matrix (ι × κ) (ι × κ) ℂ,
      ((U ⊗ₖ W) * D₁ * star (U ⊗ₖ W) + (U ⊗ₖ W) * D₂ * star (U ⊗ₖ W))
          * ((U ⊗ₖ W) * D₃ * star (U ⊗ₖ W))
        = (U ⊗ₖ W) * ((D₁ + D₂) * D₃) * star (U ⊗ₖ W) := by
    intro D₁ D₂ D₃
    rw [← Matrix.add_mul, ← Matrix.mul_add]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (star (U ⊗ₖ W)) (U ⊗ₖ W), hUWs, Matrix.one_mul]
  rw [matLog_def, cfc_kronecker hA.1 hB.1 Real.log, hLA, hLB, hIA, hIB, hPA, hPB,
    kronecker_conj_diagonal (fun i => Real.log (a i)) (fun _ : κ => (1 : ℝ))
      (fun q => Real.log (a q.1)) (fun q => (mul_one _).symm),
    kronecker_conj_diagonal (fun _ : ι => (1 : ℝ)) (fun j => Real.log (b j))
      (fun q => Real.log (b q.2)) (fun q => (one_mul _).symm),
    kronecker_conj_diagonal (fun i => if a i = 0 then (0 : ℝ) else 1)
      (fun j => if b j = 0 then (0 : ℝ) else 1)
      (fun q => (if a q.1 = 0 then (0 : ℝ) else 1) * (if b q.2 = 0 then (0 : ℝ) else 1))
      (fun _ => rfl),
    hkey, Matrix.diagonal_add, Matrix.diagonal_mul_diagonal]
  refine congrArg (fun X : Matrix (ι × κ) (ι × κ) ℂ => (U ⊗ₖ W) * X * star (U ⊗ₖ W)) ?_
  refine congrArg Matrix.diagonal (funext fun q => ?_)
  rw [log_mul_indicator]
  push_cast
  ring

/-- The trace pairing with the logarithm of a product reference splits into the two marginal
pairings, on the support of the reference. -/
theorem trace_mul_matLog_kronecker {M : Matrix (ι × κ) (ι × κ) ℂ} (hM : M.PosSemidef)
    (hA : A.PosSemidef) (hB : B.PosSemidef) (h : SuppLE M (A ⊗ₖ B)) :
    (M * matLog (A ⊗ₖ B)).trace
      = (traceRight M * matLog A).trace + (traceLeft M * matLog B).trace := by
  have hPM : (supportProj hA.1 ⊗ₖ supportProj hB.1) * M = M := by
    rw [← supportProj_kronecker hA.1 hB.1]
    exact h.supportProj_mul (isHermitian_kronecker hA.1 hB.1) hM.1
  rw [matLog_kronecker hA hB, ← Matrix.mul_assoc, Matrix.trace_mul_cycle, hPM, Matrix.mul_add,
    Matrix.trace_add, ← trace_traceRight_mul, ← trace_traceLeft_mul]

end Kronecker

/-! ## Reindexing -/

section Reindex

/-- A unitary conjugation of a real diagonal reindexes entrywise. -/
private theorem conj_diagonal_submatrix (U : Matrix ι ι ℂ) (d : ι → ℝ) (e : κ ≃ ι) :
    U.submatrix ⇑e ⇑e * Matrix.diagonal (fun k => ((d (e k) : ℝ) : ℂ))
        * star (U.submatrix ⇑e ⇑e)
      = (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * star U).submatrix ⇑e ⇑e := by
  have hd : Matrix.diagonal (fun k => ((d (e k) : ℝ) : ℂ))
      = (Matrix.diagonal fun i => ((d i : ℝ) : ℂ)).submatrix ⇑e ⇑e := by
    rw [Matrix.submatrix_diagonal_equiv]
    rfl
  have hs : star (U.submatrix ⇑e ⇑e) = (star U).submatrix ⇑e ⇑e := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_submatrix]
  rw [hd, hs, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

/-- The continuous functional calculus commutes with reindexing by an equivalence. -/
theorem cfc_submatrix_equiv (hA : A.IsHermitian) (e : κ ≃ ι) (f : ℝ → ℝ) :
    cfc f (A.submatrix ⇑e ⇑e) = (cfc f A).submatrix ⇑e ⇑e := by
  have hU : (hA.eigenvectorUnitary : Matrix ι ι ℂ).submatrix ⇑e ⇑e ∈ Matrix.unitaryGroup κ ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', show star ((hA.eigenvectorUnitary : Matrix ι ι ℂ).submatrix
        ⇑e ⇑e) = (star (hA.eigenvectorUnitary : Matrix ι ι ℂ)).submatrix ⇑e ⇑e by
      rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_submatrix], Matrix.submatrix_mul_equiv,
      hA.eigenvectorUnitary.2.1, Matrix.submatrix_one_equiv]
  have hAspec : A = (hA.eigenvectorUnitary : Matrix ι ι ℂ)
      * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
      * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  conv_lhs => rw [hAspec]
  rw [← conj_diagonal_submatrix (hA.eigenvectorUnitary : Matrix ι ι ℂ) hA.eigenvalues e,
    cfc_unitary_conj_diagonal hU (fun k => hA.eigenvalues (e k)) f,
    conj_diagonal_submatrix (hA.eigenvectorUnitary : Matrix ι ι ℂ)
      (fun i => f (hA.eigenvalues i)) e, cfc_eq_conj_diagonal hA f]

/-- The matrix logarithm commutes with reindexing by an equivalence. -/
theorem matLog_submatrix_equiv (hA : A.IsHermitian) (e : κ ≃ ι) :
    matLog (A.submatrix ⇑e ⇑e) = (matLog A).submatrix ⇑e ⇑e :=
  cfc_submatrix_equiv hA e Real.log

/-- Relative entropy is invariant under reindexing both arguments by the same equivalence. -/
theorem relEntropy_submatrix_equiv (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (e : κ ≃ ι) :
    relEntropy (ρ.submatrix ⇑e ⇑e) (σ.submatrix ⇑e ⇑e) = relEntropy ρ σ := by
  unfold relEntropy
  rw [matLog_submatrix_equiv hρ, matLog_submatrix_equiv hσ, Matrix.mul_sub, Matrix.mul_sub,
    Matrix.trace_sub, Matrix.trace_sub, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    trace_submatrix_equiv, trace_submatrix_equiv]

end Reindex

/-! ## Relative entropy against the product of the two marginals -/

section Binary

/-- The binary form of the monotonicity identity:
`S(ρ ‖ ρ_L ⊗ ρ_R) = S(ρ_L) + S(ρ_R) − S(ρ)`. -/
theorem relEntropy_marginal_kronecker (ρ : Density (ι × κ)) :
    relEntropy ρ.val ((traceRightDensity ρ).val ⊗ₖ (traceLeftDensity ρ).val)
      = vonNeumannEntropy (traceRightDensity ρ) + vonNeumannEntropy (traceLeftDensity ρ)
        - vonNeumannEntropy ρ := by
  have hcross := trace_mul_matLog_kronecker (A := traceRight ρ.val) (B := traceLeft ρ.val)
    ρ.posSemidef (traceRight_posSemidef ρ.posSemidef) (traceLeft_posSemidef ρ.posSemidef)
    (suppLE_kronecker_marginals ρ.posSemidef)
  have h0 := vonNeumannEntropy_eq_neg_trace ρ
  have h1 := vonNeumannEntropy_eq_neg_trace (traceRightDensity ρ)
  have h2 := vonNeumannEntropy_eq_neg_trace (traceLeftDensity ρ)
  rw [traceRightDensity_val] at h1
  rw [traceLeftDensity_val] at h2
  show (ρ.val * (matLog ρ.val - matLog (traceRight ρ.val ⊗ₖ traceLeft ρ.val))).trace.re = _
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, hcross, Complex.add_re, h0, h1, h2]
  ring

end Binary

/-! ## The tripartite marginals and the two tensor orders -/

section Tripartite

/-- The `A` marginal of a tripartite state. -/
def marginalA (ρ : Density (ιA × ιB × ιC)) : Density ιA := traceRightDensity ρ

/-- The `C` marginal of a tripartite state. -/
def marginalC (ρ : Density (ιA × ιB × ιC)) : Density ιC := traceLeftDensity (marginalBC ρ)

@[simp]
theorem marginalA_val (ρ : Density (ιA × ιB × ιC)) : (marginalA ρ).val = traceRight ρ.val :=
  rfl

@[simp]
theorem marginalC_val (ρ : Density (ιA × ιB × ιC)) :
    (marginalC ρ).val = traceLeft (traceA ρ.val) :=
  rfl

/-- The reassociation of a tripartite state to the binary split `(ιA × ιB) × ιC`. -/
def reassoc (ρ : Density (ιA × ιB × ιC)) : Density ((ιA × ιB) × ιC) where
  val := ρ.val.submatrix ⇑(Equiv.prodAssoc ιA ιB ιC) ⇑(Equiv.prodAssoc ιA ιB ιC)
  posSemidef := (Matrix.posSemidef_submatrix_equiv _).mpr ρ.posSemidef
  trace_eq_one := (trace_submatrix_equiv _ _).trans ρ.trace_eq_one

@[simp]
theorem reassoc_val (ρ : Density (ιA × ιB × ιC)) :
    (reassoc ρ).val
      = ρ.val.submatrix ⇑(Equiv.prodAssoc ιA ιB ιC) ⇑(Equiv.prodAssoc ιA ιB ιC) :=
  rfl

omit [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [DecidableEq ιC] in
/-- Discarding `C` from a product across the `A` and `BC` factors. -/
theorem traceC_kronecker (X : Matrix ιA ιA ℂ) (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    traceC (X ⊗ₖ Y) = X ⊗ₖ traceRight Y := by
  ext p q
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  simp [Finset.mul_sum]

/-- The `A` marginal computed through the `AB` marginal. -/
theorem traceRight_marginalAB (ρ : Density (ιA × ιB × ιC)) :
    traceRight (marginalAB ρ).val = (marginalA ρ).val := by
  ext a a'
  simp [Fintype.sum_prod_type]

omit [DecidableEq ιA] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC] in
/-- `Tr_{AB} = Tr_B ∘ Tr_A` on the reassociated matrix. -/
theorem traceLeft_reindex_prodAssoc (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    traceLeft (M.submatrix ⇑(Equiv.prodAssoc ιA ιB ιC) ⇑(Equiv.prodAssoc ιA ιB ιC))
      = traceLeft (traceLeft M) := by
  ext c c'
  simp only [traceLeft_apply, Matrix.submatrix_apply, Fintype.sum_prod_type,
    Equiv.prodAssoc_apply]
  exact Finset.sum_comm

omit [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [DecidableEq ιC] in
/-- Discarding the right factor after the associator is discarding `C`. -/
theorem traceRight_reindex_prodAssoc (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    traceRight (M.submatrix ⇑(Equiv.prodAssoc ιA ιB ιC) ⇑(Equiv.prodAssoc ιA ιB ιC))
      = traceC M :=
  rfl

/-! ### Support inclusions of the four reference pairs -/

theorem suppLE_marginalA_kronecker_marginalBC (ρ : Density (ιA × ιB × ιC)) :
    SuppLE ρ.val ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val) :=
  suppLE_kronecker_marginals ρ.posSemidef

theorem suppLE_marginalAB (ρ : Density (ιA × ιB × ιC)) :
    SuppLE (marginalAB ρ).val ((marginalA ρ).val ⊗ₖ (marginalB ρ).val) := by
  have h := suppLE_kronecker_marginals (marginalAB ρ).posSemidef
  rwa [traceRight_marginalAB ρ] at h

theorem suppLE_reindex_marginalAB_kronecker_marginalC (ρ : Density (ιA × ιB × ιC)) :
    SuppLE ρ.val (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
      ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val)) := by
  have h := suppLE_kronecker_marginals (reassoc ρ).posSemidef
  rw [show traceRight (reassoc ρ).val = (marginalAB ρ).val from rfl,
    show traceLeft (reassoc ρ).val = (marginalC ρ).val from traceLeft_reindex_prodAssoc ρ.val] at h
  have h2 := suppLE_submatrix_equiv h (Equiv.prodAssoc ιA ιB ιC).symm
  rw [Matrix.reindex_apply]
  rwa [reassoc_val, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id] at h2

theorem suppLE_marginalBC (ρ : Density (ιA × ιB × ιC)) :
    SuppLE (marginalBC ρ).val ((marginalB ρ).val ⊗ₖ (marginalC ρ).val) := by
  have h := suppLE_kronecker_marginals (marginalBC ρ).posSemidef
  rwa [show traceRight (marginalBC ρ).val = (marginalB ρ).val from
    (traceLeft_traceC ρ.val).symm] at h

/-! ### The four relative entropies -/

theorem relEntropy_marginalA_kronecker_marginalBC (ρ : Density (ιA × ιB × ιC)) :
    relEntropy ρ.val ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val)
      = vonNeumannEntropy (marginalA ρ) + vonNeumannEntropy (marginalBC ρ)
        - vonNeumannEntropy ρ :=
  relEntropy_marginal_kronecker ρ

theorem relEntropy_marginalAB (ρ : Density (ιA × ιB × ιC)) :
    relEntropy (marginalAB ρ).val ((marginalA ρ).val ⊗ₖ (marginalB ρ).val)
      = vonNeumannEntropy (marginalA ρ) + vonNeumannEntropy (marginalB ρ)
        - vonNeumannEntropy (marginalAB ρ) := by
  have h := relEntropy_marginal_kronecker (marginalAB ρ)
  rwa [show traceRightDensity (marginalAB ρ) = marginalA ρ from
    Density.ext (traceRight_marginalAB ρ)] at h

theorem relEntropy_reindex_marginalAB_kronecker_marginalC (ρ : Density (ιA × ιB × ιC)) :
    relEntropy ρ.val (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
        ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val))
      = vonNeumannEntropy (marginalAB ρ) + vonNeumannEntropy (marginalC ρ)
        - vonNeumannEntropy ρ := by
  have hmain := relEntropy_marginal_kronecker (reassoc ρ)
  rw [show traceRightDensity (reassoc ρ) = marginalAB ρ from Density.ext rfl,
    show traceLeftDensity (reassoc ρ) = marginalC ρ from
      Density.ext (traceLeft_reindex_prodAssoc ρ.val),
    show vonNeumannEntropy (reassoc ρ) = vonNeumannEntropy ρ from
      vonNeumannEntropy_submatrix_equiv ρ (Equiv.prodAssoc ιA ιB ιC) (reassoc ρ) rfl] at hmain
  have he : ((reassoc ρ).val).submatrix ⇑(Equiv.prodAssoc ιA ιB ιC).symm
      ⇑(Equiv.prodAssoc ιA ιB ιC).symm = ρ.val := by
    rw [reassoc_val, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
  rw [Matrix.reindex_apply, ← he, relEntropy_submatrix_equiv (reassoc ρ).isHermitian
    (isHermitian_kronecker (marginalAB ρ).isHermitian (marginalC ρ).isHermitian)]
  exact hmain

theorem relEntropy_marginalBC (ρ : Density (ιA × ιB × ιC)) :
    relEntropy (marginalBC ρ).val ((marginalB ρ).val ⊗ₖ (marginalC ρ).val)
      = vonNeumannEntropy (marginalB ρ) + vonNeumannEntropy (marginalC ρ)
        - vonNeumannEntropy (marginalBC ρ) := by
  have h := relEntropy_marginal_kronecker (marginalBC ρ)
  rwa [show traceRightDensity (marginalBC ρ) = marginalB ρ from
    (marginalB_eq_traceRightDensity_marginalBC ρ).symm] at h

/-! ### Conditional mutual information as a monotonicity gap -/

/-- `I(A : C | B)` is the gap between the two relative entropies in the order `A ⊗ (BC)`. -/
theorem cmi_eq_relEntropy_sub (ρ : Density (ιA × ιB × ιC)) :
    cmi ρ = relEntropy ρ.val ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val)
      - relEntropy (marginalAB ρ).val ((marginalA ρ).val ⊗ₖ (marginalB ρ).val) := by
  rw [relEntropy_marginalA_kronecker_marginalBC, relEntropy_marginalAB]
  unfold cmi
  ring

/-- `I(A : C | B)` is the gap between the two relative entropies in the order `(AB) ⊗ C`. -/
theorem cmi_eq_relEntropy_sub' (ρ : Density (ιA × ιB × ιC)) :
    cmi ρ = relEntropy ρ.val (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC)
        (Equiv.prodAssoc ιA ιB ιC) ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val))
      - relEntropy (marginalBC ρ).val ((marginalB ρ).val ⊗ₖ (marginalC ρ).val) := by
  rw [relEntropy_reindex_marginalAB_kronecker_marginalC, relEntropy_marginalBC]
  unfold cmi
  ring

/-! ### The reference states are stable under the partial traces -/

theorem traceC_marginalA_kronecker_marginalBC (ρ : Density (ιA × ιB × ιC)) :
    traceC ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val)
      = (marginalA ρ).val ⊗ₖ (marginalB ρ).val := by
  rw [traceC_kronecker, show traceRight (marginalBC ρ).val = (marginalB ρ).val from
    (traceLeft_traceC ρ.val).symm]

theorem traceA_reindex_marginalAB_kronecker_marginalC (ρ : Density (ιA × ιB × ιC)) :
    traceA (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
        ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val))
      = (marginalB ρ).val ⊗ₖ (marginalC ρ).val :=
  traceA_reindex_kronecker (marginalAB ρ).val (marginalC ρ).val

theorem posSemidef_marginalA_kronecker_marginalBC (ρ : Density (ιA × ιB × ιC)) :
    ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val).PosSemidef :=
  (marginalA ρ).posSemidef.kronecker (marginalBC ρ).posSemidef

theorem posSemidef_reindex_marginalAB_kronecker_marginalC (ρ : Density (ιA × ιB × ιC)) :
    (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
      ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val)).PosSemidef := by
  rw [Matrix.reindex_apply]
  exact (Matrix.posSemidef_submatrix_equiv _).mpr
    ((marginalAB ρ).posSemidef.kronecker (marginalC ρ).posSemidef)

end Tripartite

end Anamnesis
