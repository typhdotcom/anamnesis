module

public import Amalgam.Core.Comparison
public import Anamnesis.Bridge
public import Anamnesis.Comparison
public import Anamnesis.Completion
public import Anamnesis.Entropy
public import Anamnesis.Extension
public import Anamnesis.Marginal
public import Anamnesis.Markov
public import Anamnesis.Quantum.Matrix
public import Anamnesis.Recovery
public import Anamnesis.Spectral
public import Anamnesis.State
public import Anamnesis.Support
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Logic.Equiv.Prod

/-!
# Transport of the reconstruction problem under relabelling

`Anamnesis.reindexDensity` relabels a state along an equivalence of index types, with
`Anamnesis.reindexDensityEquiv` the resulting equivalence of state spaces.
`Anamnesis.reindexLocal` relabels a joint state along a local equivalence
`Anamnesis.localEquiv` of the tripartite index, and `Anamnesis.reindexDatum` relabels a datum.

Every ingredient of the reconstruction problem commutes with relabelling: the four marginals
(`Anamnesis.marginalAB_reindexLocal`, `Anamnesis.marginalBC_reindexLocal`,
`Anamnesis.marginalB_reindexLocal`), the comparison map
(`Anamnesis.compare_reindexLocal`), the recovery operator
(`Anamnesis.Theta_reindexDatum`, `Anamnesis.recover_reindexDatum`), the entropy
(`Anamnesis.vonNeumannEntropy_reindexDensity`), the conditional mutual information
(`Anamnesis.cmi_reindexLocal`), and Markovness
(`Anamnesis.markov_reindexLocal_iff`).

At the level of fibers, `Anamnesis.completionReindex` and
`Anamnesis.markovCompletionReindex` transport completions and Markov completions, and
`Anamnesis.markovEquiv_reindexLocal` is the naturality of the closing equivalence.

The index types are arbitrary finite types; no nonemptiness, invertibility, or support
hypothesis appears.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

/-! ## Relabelling a state -/

section Relabel

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Relabelling a state along `e : ι ≃ κ`: the matrix entry at `(i, j)` moves to
`(e i, e j)`. -/
def reindexDensity (e : ι ≃ κ) (ρ : Density ι) : Density κ where
  val := Matrix.reindex e e ρ.val
  posSemidef := (Matrix.posSemidef_submatrix_equiv e.symm).mpr ρ.posSemidef
  trace_eq_one := (trace_submatrix_equiv ρ.val e.symm).trans ρ.trace_eq_one

@[simp]
theorem reindexDensity_val (e : ι ≃ κ) (ρ : Density ι) :
    (reindexDensity e ρ).val = Matrix.reindex e e ρ.val :=
  rfl

theorem reindexDensity_val_submatrix (e : ι ≃ κ) (ρ : Density ι) :
    (reindexDensity e ρ).val = ρ.val.submatrix ⇑e.symm ⇑e.symm :=
  rfl

theorem reindexDensity_symm_reindexDensity (e : ι ≃ κ) (ρ : Density ι) :
    reindexDensity e.symm (reindexDensity e ρ) = ρ := by
  refine Density.ext ?_
  ext i j
  simp

theorem reindexDensity_reindexDensity_symm (e : ι ≃ κ) (ρ : Density κ) :
    reindexDensity e (reindexDensity e.symm ρ) = ρ := by
  refine Density.ext ?_
  ext i j
  simp

/-- Relabelling states along `e` is an equivalence of state spaces. -/
def reindexDensityEquiv (e : ι ≃ κ) : Density ι ≃ Density κ where
  toFun := reindexDensity e
  invFun := reindexDensity e.symm
  left_inv := reindexDensity_symm_reindexDensity e
  right_inv := reindexDensity_reindexDensity_symm e

@[simp]
theorem reindexDensityEquiv_apply (e : ι ≃ κ) (ρ : Density ι) :
    reindexDensityEquiv e ρ = reindexDensity e ρ :=
  rfl

@[simp]
theorem reindexDensityEquiv_symm_apply (e : ι ≃ κ) (ρ : Density κ) :
    (reindexDensityEquiv e).symm ρ = reindexDensity e.symm ρ :=
  rfl

omit [DecidableEq ι] [DecidableEq κ] in
/-- Relabelling is multiplicative on the underlying matrices. -/
theorem reindex_mul (e : ι ≃ κ) (A B : Matrix ι ι ℂ) :
    Matrix.reindex e e (A * B) = Matrix.reindex e e A * Matrix.reindex e e B := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- Relabelling commutes with the conjugate transpose. -/
theorem reindex_conjTranspose (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    Matrix.reindex e e Aᴴ = (Matrix.reindex e e A)ᴴ := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.conjTranspose_submatrix]

omit [DecidableEq ι] [DecidableEq κ] in
/-- Normality of a matrix is invariant under relabelling. -/
theorem isStarNormal_reindex_iff (e : ι ≃ κ) (A : Matrix ι ι ℂ) :
    IsStarNormal (Matrix.reindex e e A) ↔ IsStarNormal A := by
  have hstar : star (Matrix.reindex e e A) = Matrix.reindex e e (star A) := by
    rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose, reindex_conjTranspose]
  rw [isStarNormal_iff, isStarNormal_iff, Commute, Commute, SemiconjBy, SemiconjBy, hstar,
    ← reindex_mul, ← reindex_mul, (Matrix.reindex e e).injective.eq_iff]

/-- Relabelling preserves the von Neumann entropy. -/
theorem vonNeumannEntropy_reindexDensity (e : ι ≃ κ) (ρ : Density ι) :
    vonNeumannEntropy (reindexDensity e ρ) = vonNeumannEntropy ρ :=
  vonNeumannEntropy_submatrix_equiv ρ e.symm (reindexDensity e ρ)
    (reindexDensity_val_submatrix e ρ)

/-- The inverse square root only depends on the matrix, so it transports along an equality. -/
theorem invSqrt_reindex_of_eq {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosSemidef)
    (e : κ ≃ ι) (hB : B.IsHermitian) (h : B = A.submatrix ⇑e ⇑e) :
    invSqrt hB = (invSqrt hA.1).submatrix ⇑e ⇑e := by
  subst h
  exact invSqrt_submatrix_equiv hA e

end Relabel

/-! ## Relabelling the binary partial traces -/

section Binary

variable {m m' n n' : Type}

theorem traceLeft_reindex_prodCongr [Fintype m] [Fintype m'] (e₁ : m ≃ m') (e₂ : n ≃ n')
    (M : Matrix (m × n) (m × n) ℂ) :
    traceLeft (Matrix.reindex (e₁.prodCongr e₂) (e₁.prodCongr e₂) M)
      = Matrix.reindex e₂ e₂ (traceLeft M) := by
  ext b b'
  simp only [traceLeft_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply]
  exact Equiv.sum_comp e₁.symm fun a => M (a, e₂.symm b) (a, e₂.symm b')

theorem traceRight_reindex_prodCongr [Fintype n] [Fintype n'] (e₁ : m ≃ m') (e₂ : n ≃ n')
    (M : Matrix (m × n) (m × n) ℂ) :
    traceRight (Matrix.reindex (e₁.prodCongr e₂) (e₁.prodCongr e₂) M)
      = Matrix.reindex e₁ e₁ (traceRight M) := by
  ext a a'
  simp only [traceRight_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply]
  exact Equiv.sum_comp e₂.symm fun b => M (e₁.symm a, b) (e₁.symm a', b)

variable [Fintype m] [DecidableEq m] [Fintype m'] [DecidableEq m']
  [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

theorem traceLeftDensity_reindexDensity (e₁ : m ≃ m') (e₂ : n ≃ n') (σ : Density (m × n)) :
    traceLeftDensity (reindexDensity (Equiv.prodCongr e₁ e₂) σ)
      = reindexDensity e₂ (traceLeftDensity σ) :=
  Density.ext (traceLeft_reindex_prodCongr e₁ e₂ σ.val)

theorem traceRightDensity_reindexDensity (e₁ : m ≃ m') (e₂ : n ≃ n') (σ : Density (m × n)) :
    traceRightDensity (reindexDensity (Equiv.prodCongr e₁ e₂) σ)
      = reindexDensity e₁ (traceRightDensity σ) :=
  Density.ext (traceRight_reindex_prodCongr e₁ e₂ σ.val)

end Binary

/-! ## Local relabelling of the tripartite index -/

section Local

variable {ιA ιB ιC ιA' ιB' ιC' : Type}

/-- Local relabelling of the joint space. -/
def localEquiv (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') :
    ιA × ιB × ιC ≃ ιA' × ιB' × ιC' :=
  Equiv.prodCongr eA (Equiv.prodCongr eB eC)

theorem localEquiv_eq (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') :
    localEquiv eA eB eC = Equiv.prodCongr eA (Equiv.prodCongr eB eC) :=
  rfl

@[simp]
theorem localEquiv_apply (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (a : ιA) (b : ιB) (c : ιC) : localEquiv eA eB eC (a, b, c) = (eA a, eB b, eC c) :=
  rfl

@[simp]
theorem localEquiv_symm_apply (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (a : ιA') (b : ιB') (c : ιC') :
    (localEquiv eA eB eC).symm (a, b, c) = (eA.symm a, eB.symm b, eC.symm c) :=
  rfl

/-! ### The tripartite partial traces -/

theorem traceA_reindex_localEquiv [Fintype ιA] [Fintype ιA'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    (eC : ιC ≃ ιC') (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    traceA (Matrix.reindex (localEquiv eA eB eC) (localEquiv eA eB eC) M)
      = Matrix.reindex (eB.prodCongr eC) (eB.prodCongr eC) (traceA M) :=
  traceLeft_reindex_prodCongr eA (eB.prodCongr eC) M

theorem traceC_reindex_localEquiv [Fintype ιC] [Fintype ιC'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    (eC : ιC ≃ ιC') (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    traceC (Matrix.reindex (localEquiv eA eB eC) (localEquiv eA eB eC) M)
      = Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) (traceC M) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [traceC_apply, Matrix.reindex_apply, Matrix.submatrix_apply, localEquiv_symm_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply]
  exact Equiv.sum_comp eC.symm
    fun c => M (eA.symm a, eB.symm b, c) (eA.symm a', eB.symm b', c)

/-! ### The identity extensions -/

theorem reindex_extA [DecidableEq ιA] [DecidableEq ιA'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    (eC : ιC ≃ ιC') (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    Matrix.reindex (localEquiv eA eB eC) (localEquiv eA eB eC) (extA Y)
      = extA (Matrix.reindex (eB.prodCongr eC) (eB.prodCongr eC) Y) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, localEquiv_symm_apply, extA_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, EmbeddingLike.apply_eq_iff_eq]

theorem reindex_extB [DecidableEq ιA] [DecidableEq ιA'] [DecidableEq ιC] [DecidableEq ιC']
    (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (X : Matrix ιB ιB ℂ) :
    Matrix.reindex (localEquiv eA eB eC) (localEquiv eA eB eC) (extB X)
      = extB (Matrix.reindex eB eB X) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, localEquiv_symm_apply, extB_apply,
    EmbeddingLike.apply_eq_iff_eq]

theorem reindex_extC [DecidableEq ιC] [DecidableEq ιC'] (eA : ιA ≃ ιA') (eB : ιB ≃ ιB')
    (eC : ιC ≃ ιC') (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    Matrix.reindex (localEquiv eA eB eC) (localEquiv eA eB eC) (extC X)
      = extC (Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) X) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, localEquiv_symm_apply, extC_apply,
    Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map_apply, EmbeddingLike.apply_eq_iff_eq]

end Local

/-! ## Relabelling joint states and data -/

section Transport

variable {ιA ιB ιC ιA' ιB' ιC' : Type}
  [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
  [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB'] [Fintype ιC'] [DecidableEq ιC']

/-- Local relabelling of a joint state. -/
def reindexLocal (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (ρ : Density (ιA × ιB × ιC)) : Density (ιA' × ιB' × ιC') :=
  reindexDensity (localEquiv eA eB eC) ρ

theorem reindexLocal_eq (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (ρ : Density (ιA × ιB × ιC)) :
    reindexLocal eA eB eC ρ = reindexDensity (localEquiv eA eB eC) ρ :=
  rfl

@[simp]
theorem reindexLocal_val (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (ρ : Density (ιA × ιB × ιC)) :
    (reindexLocal eA eB eC ρ).val
      = Matrix.reindex (localEquiv eA eB eC) (localEquiv eA eB eC) ρ.val :=
  rfl

/-- Local relabelling of a datum, transported along the two relabelled observations. -/
def reindexDatum (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (d : Datum ιA ιB ιC) :
    Datum ιA' ιB' ιC' :=
  Function.Pullback.congr (reindexDensityEquiv (eA.prodCongr eB))
    (reindexDensityEquiv (eB.prodCongr eC)) (reindexDensityEquiv eB)
    (traceLeftDensity_reindexDensity eA eB) (traceRightDensity_reindexDensity eB eC) d

@[simp]
theorem reindexDatum_sigma (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (d : Datum ιA ιB ιC) :
    (reindexDatum eA eB eC d).sigma = reindexDensity (Equiv.prodCongr eA eB) d.sigma :=
  rfl

@[simp]
theorem reindexDatum_tau (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (d : Datum ιA ιB ιC) :
    (reindexDatum eA eB eC d).tau = reindexDensity (Equiv.prodCongr eB eC) d.tau :=
  rfl

/-! ### Marginal squares -/

theorem marginalAB_reindexLocal (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (ρ : Density (ιA × ιB × ιC)) :
    marginalAB (reindexLocal eA eB eC ρ) = reindexDensity (eA.prodCongr eB) (marginalAB ρ) :=
  Density.ext (traceC_reindex_localEquiv eA eB eC ρ.val)

theorem marginalBC_reindexLocal (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (ρ : Density (ιA × ιB × ιC)) :
    marginalBC (reindexLocal eA eB eC ρ) = reindexDensity (eB.prodCongr eC) (marginalBC ρ) :=
  Density.ext (traceA_reindex_localEquiv eA eB eC ρ.val)

theorem marginalB_reindexLocal (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (ρ : Density (ιA × ιB × ιC)) :
    marginalB (reindexLocal eA eB eC ρ) = reindexDensity eB (marginalB ρ) := by
  rw [marginalB, marginalAB_reindexLocal, traceLeftDensity_reindexDensity, marginalB]

/-! ### The comparison square -/

theorem compare_reindexLocal (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (ρ : Density (ιA × ιB × ιC)) :
    compare (reindexLocal eA eB eC ρ) = reindexDatum eA eB eC (compare ρ) :=
  (Function.Pullback.congr_lift (h := marginalB_eq) (h' := marginalB_eq)
    (reindexDensityEquiv (eA.prodCongr eB)) (reindexDensityEquiv (eB.prodCongr eC))
    (reindexDensityEquiv eB) (traceLeftDensity_reindexDensity eA eB)
    (traceRightDensity_reindexDensity eB eC) (reindexDensityEquiv (localEquiv eA eB eC))
    (marginalAB_reindexLocal eA eB eC) (marginalBC_reindexLocal eA eB eC) ρ).symm

/-! ### The recovery operator -/

theorem gamma_reindexDatum (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (d : Datum ιA ιB ιC) :
    gamma (reindexDatum eA eB eC d) = (gamma d).submatrix ⇑eB.symm ⇑eB.symm := by
  have h : gamma (reindexDatum eA eB eC d)
      = traceRight (Matrix.reindex (eB.prodCongr eC) (eB.prodCongr eC) d.tau.val) := rfl
  rw [h, traceRight_reindex_prodCongr, Matrix.reindex_apply, gamma_eq_traceRight_tau]

theorem Theta_reindexDatum (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (d : Datum ιA ιB ιC) :
    Theta (reindexDatum eA eB eC d)
      = Matrix.reindex (localEquiv eA eB eC) (localEquiv eA eB eC) (Theta d) := by
  have hsv : (reindexDatum eA eB eC d).sigma.val
      = d.sigma.val.submatrix ⇑(eA.prodCongr eB).symm ⇑(eA.prodCongr eB).symm := rfl
  have htv : (reindexDatum eA eB eC d).tau.val
      = d.tau.val.submatrix ⇑(eB.prodCongr eC).symm ⇑(eB.prodCongr eC).symm := rfl
  have hs : sqrt (reindexDatum eA eB eC d).sigma.val
      = Matrix.reindex (eA.prodCongr eB) (eA.prodCongr eB) (sqrt d.sigma.val) := by
    rw [hsv, sqrt_submatrix_equiv d.sigma.posSemidef, Matrix.reindex_apply]
  have ht : sqrt (reindexDatum eA eB eC d).tau.val
      = Matrix.reindex (eB.prodCongr eC) (eB.prodCongr eC) (sqrt d.tau.val) := by
    rw [htv, sqrt_submatrix_equiv d.tau.posSemidef, Matrix.reindex_apply]
  have hg : invSqrt (gammaIsHermitian (reindexDatum eA eB eC d))
      = Matrix.reindex eB eB (invSqrt (gammaIsHermitian d)) := by
    rw [Matrix.reindex_apply]
    exact invSqrt_reindex_of_eq (gamma_posSemidef d) eB.symm _ (gamma_reindexDatum eA eB eC d)
  rw [Theta, Theta, hs, ht, hg, reindex_mul, reindex_mul, reindex_extA, reindex_extB,
    reindex_extC]

theorem isStarNormal_Theta_reindexDatum_iff (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (d : Datum ιA ιB ιC) :
    IsStarNormal (Theta (reindexDatum eA eB eC d)) ↔ IsStarNormal (Theta d) := by
  rw [Theta_reindexDatum, isStarNormal_reindex_iff]

theorem recover_reindexDatum (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (d : Datum ιA ιB ιC) :
    recover (reindexDatum eA eB eC d) = reindexLocal eA eB eC (recover d) := by
  refine Density.ext ?_
  rw [recover_val, reindexLocal_val, recover_val, Theta_reindexDatum, ← reindex_conjTranspose,
    ← reindex_mul]

/-! ### Entropy, conditional mutual information, and Markovness -/

theorem cmi_reindexLocal (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (ρ : Density (ιA × ιB × ιC)) : cmi (reindexLocal eA eB eC ρ) = cmi ρ := by
  rw [cmi, cmi, marginalAB_reindexLocal, marginalBC_reindexLocal, marginalB_reindexLocal,
    reindexLocal_eq, vonNeumannEntropy_reindexDensity, vonNeumannEntropy_reindexDensity,
    vonNeumannEntropy_reindexDensity, vonNeumannEntropy_reindexDensity]

theorem markov_reindexLocal_iff (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (ρ : Density (ιA × ιB × ιC)) : Markov (reindexLocal eA eB eC ρ) ↔ Markov ρ := by
  rw [markov_iff_cmi_eq_zero, markov_iff_cmi_eq_zero, cmi_reindexLocal]

theorem reindexDatum_symm_reindexDatum (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (d : Datum ιA ιB ιC) :
    reindexDatum eA.symm eB.symm eC.symm (reindexDatum eA eB eC d) = d := by
  refine Datum.ext' ?_ ?_
  · rw [reindexDatum_sigma, reindexDatum_sigma, ← Equiv.prodCongr_symm,
      reindexDensity_symm_reindexDensity]
  · rw [reindexDatum_tau, reindexDatum_tau, ← Equiv.prodCongr_symm,
      reindexDensity_symm_reindexDensity]

/-! ### Fibers -/

/-- Completions transport along a local relabelling. -/
def completionReindex (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (d : Datum ιA ιB ιC) :
    Completion d ≃ Completion (reindexDatum eA eB eC d) :=
  Function.Pullback.fiberLiftCongr (h := marginalB_eq) (h' := marginalB_eq)
    (reindexDensityEquiv (eA.prodCongr eB)) (reindexDensityEquiv (eB.prodCongr eC))
    (reindexDensityEquiv eB) (traceLeftDensity_reindexDensity eA eB)
    (traceRightDensity_reindexDensity eB eC) (reindexDensityEquiv (localEquiv eA eB eC))
    (marginalAB_reindexLocal eA eB eC) (marginalBC_reindexLocal eA eB eC) d

@[simp]
theorem completionReindex_apply_coe (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (d : Datum ιA ιB ιC) (ρ : Completion d) :
    (completionReindex eA eB eC d ρ : Density (ιA' × ιB' × ιC'))
      = reindexLocal eA eB eC ρ.val :=
  rfl

/-- Markov completions transport along a local relabelling. -/
def markovCompletionReindex (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (d : Datum ιA ιB ιC) :
    MarkovCompletion d ≃ MarkovCompletion (reindexDatum eA eB eC d) :=
  Equiv.subtypeEquiv (completionReindex eA eB eC d) fun ρ =>
    (markov_reindexLocal_iff eA eB eC ρ.val).symm

@[simp]
theorem markovCompletionReindex_apply_coe (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (d : Datum ιA ιB ιC) (ρ : MarkovCompletion d) :
    ((markovCompletionReindex eA eB eC d ρ).val : Density (ιA' × ιB' × ιC'))
      = reindexLocal eA eB eC ρ.val.val :=
  rfl

/-- The closing equivalence is natural in local relabelling. -/
theorem markovEquiv_reindexLocal (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (ρ : {ρ : Density (ιA × ιB × ιC) // Markov ρ}) :
    (markovEquiv ⟨reindexLocal eA eB eC ρ.val,
        (markov_reindexLocal_iff eA eB eC ρ.val).mpr ρ.property⟩).val
      = reindexDatum eA eB eC (markovEquiv ρ).val :=
  compare_reindexLocal eA eB eC ρ.val

end Transport

end Anamnesis
