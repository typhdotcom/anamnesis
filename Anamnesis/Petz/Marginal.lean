module

public import Anamnesis.Adjoint
public import Anamnesis.Comparison
public import Anamnesis.Entropy.Product
public import Anamnesis.Extension
public import Anamnesis.Marginal
public import Anamnesis.Markov
public import Anamnesis.Pure
public import Anamnesis.Quantum.Matrix
public import Anamnesis.Recovery
public import Anamnesis.Spectral
public import Anamnesis.State
public import Anamnesis.Support
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Prod

/-!
# The Petz map of a tripartite partial trace at a product reference

`Anamnesis.hsAdjoint_traceCₗ_apply` and `Anamnesis.hsAdjoint_traceAₗ_apply` identify the
Hilbert–Schmidt adjoints of the two tripartite partial traces with the identity extensions
`Anamnesis.extC` and `Anamnesis.extA`.

`Anamnesis.petzMap_traceC_apply_marginalAB` evaluates the Petz map of `Tr_C` at the reference
state `ρ_A ⊗ ρ_BC` on `ρ_AB`: it is the reconstruction `Θ_d Θ_dᴴ` of `d = compare ρ`. The `A`-leg
of the reference cancels to the support projection `P_A`, which acts as an identity on `ρ_AB` by
the marginal support containment, so nothing is inverted.
`Anamnesis.petzMap_traceA_apply_marginalBC` is the mirrored order `C — B — A`, where the `C`-leg
cancels to `P_C` and the value is `Θ_dᴴ Θ_d`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-! ## The adjoints of the tripartite partial traces -/

theorem hsAdjoint_traceCₗ_apply (Y : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    hsAdjoint (traceCₗ (ιA := ιA) (ιB := ιB) (ιC := ιC)) Y = extC Y := by
  refine hsInner_ext fun X => ?_
  rw [hsInner_hsAdjoint, traceCₗ_apply]
  show (Yᴴ * traceC X).trace = ((extC Y)ᴴ * X).trace
  rw [← extC_conjTranspose, trace_extC_mul]

theorem hsAdjoint_traceAₗ_apply (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    hsAdjoint (traceAₗ (ιA := ιA) (ιB := ιB) (ιC := ιC)) Y = extA Y := by
  refine hsInner_ext fun X => ?_
  rw [hsInner_hsAdjoint, traceAₗ_apply]
  show (Yᴴ * traceA X).trace = ((extA Y)ᴴ * X).trace
  rw [← extA_conjTranspose, trace_extA_mul]

/-! ## Kronecker products across the three legs -/

/-- The pseudo-inverse square root of a matrix presented as a Kronecker product. -/
theorem invSqrt_eq_kronecker {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {C : Matrix (ι × κ) (ι × κ) ℂ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hC : C.IsHermitian) (h : C = A ⊗ₖ B) :
    invSqrt hC = invSqrt hA.isHermitian ⊗ₖ invSqrt hB.isHermitian := by
  subst h
  exact invSqrt_kronecker hA hB

omit [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] in
/-- `extC` of a Kronecker product across `A` and `B` is a Kronecker product across `A` and
`B ⊗ C`. -/
theorem extC_kronecker (X : Matrix ιA ιA ℂ) (Y : Matrix ιB ιB ℂ) :
    extC (ιC := ιC) (X ⊗ₖ Y) = X ⊗ₖ (Y ⊗ₖ (1 : Matrix ιC ιC ℂ)) :=
  Matrix.kronecker_assoc X Y 1

omit [Fintype ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC] in
/-- `extA` of a Kronecker product across `B` and `C`, through the associator. -/
theorem extA_kronecker (Y : Matrix ιB ιB ℂ) (Z : Matrix ιC ιC ℂ) :
    extA (ιA := ιA) (Y ⊗ₖ Z)
      = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
          (((1 : Matrix ιA ιA ℂ) ⊗ₖ Y) ⊗ₖ Z) :=
  (Matrix.kronecker_assoc 1 Y Z).symm

omit [Fintype ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] in
theorem extB_eq_reindex (Y : Matrix ιB ιB ℂ) :
    extB (ιA := ιA) (ιC := ιC) Y
      = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
          (((1 : Matrix ιA ιA ℂ) ⊗ₖ Y) ⊗ₖ (1 : Matrix ιC ιC ℂ)) := by
  rw [extB_eq_extC, extC]

omit [Fintype ιA] [Fintype ιB] [Fintype ιC] [DecidableEq ιC] in
/-- The `C`-leg extension, through the associator. -/
theorem extA_one_kronecker (Z : Matrix ιC ιC ℂ) :
    extA (ιA := ιA) ((1 : Matrix ιB ιB ℂ) ⊗ₖ Z)
      = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
          ((1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) ⊗ₖ Z) := by
  rw [extA_kronecker, Matrix.one_kronecker_one]

omit [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ιC] in
/-- The associator reindexing is multiplicative. -/
theorem reindex_prodAssoc_mul (M N : Matrix ((ιA × ιB) × ιC) ((ιA × ιB) × ιC) ℂ) :
    Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC) (M * N)
      = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC) M
        * Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC) N := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv]

theorem sqrt_reindex_prodAssoc {X : Matrix (ιA × ιB) (ιA × ιB) ℂ} {Z : Matrix ιC ιC ℂ}
    (hX : X.PosSemidef) (hZ : Z.PosSemidef) :
    sqrt (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC) (X ⊗ₖ Z))
      = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
          (sqrt X ⊗ₖ sqrt Z) := by
  rw [Matrix.reindex_apply, Matrix.reindex_apply, sqrt_submatrix_equiv (hX.kronecker hZ),
    sqrt_kronecker hX hZ]

/-! ## Commuting the `A`-leg and the `C`-leg past the other extensions -/

/-- Moving the `A`-leg of a product reference through `extC`, collecting the `A` factors. -/
theorem kronecker_mul_extC_kronecker (X X' : Matrix ιA ιA ℂ)
    (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) (Y' : Matrix ιB ιB ℂ) :
    (X ⊗ₖ Y) * extC (X' ⊗ₖ Y')
      = extA Y * extB Y' * ((X * X') ⊗ₖ (1 : Matrix (ιB × ιC) (ιB × ιC) ℂ)) := by
  simp only [extC_kronecker, extA, extB, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

theorem extC_kronecker_mul_kronecker (X X' : Matrix ιA ιA ℂ)
    (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) (Y' : Matrix ιB ιB ℂ) :
    extC (X' ⊗ₖ Y') * (X ⊗ₖ Y)
      = ((X' * X) ⊗ₖ (1 : Matrix (ιB × ιC) (ιB × ιC) ℂ)) * (extB Y' * extA Y) := by
  simp only [extC_kronecker, extA, extB, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
    Matrix.one_mul]

/-- Moving the `C`-leg of a product reference through `extC` and `extB`, collecting the `C`
factors. -/
theorem reindex_kronecker_mul_extA_kronecker (X : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (Z Z' : Matrix ιC ιC ℂ) (Y : Matrix ιB ιB ℂ) :
    Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC) (X ⊗ₖ Z)
        * extA (Y ⊗ₖ Z')
      = extC X * extB Y * extA ((1 : Matrix ιB ιB ℂ) ⊗ₖ (Z * Z')) := by
  have h : (X ⊗ₖ Z) * (((1 : Matrix ιA ιA ℂ) ⊗ₖ Y) ⊗ₖ Z')
      = (X ⊗ₖ (1 : Matrix ιC ιC ℂ)) * (((1 : Matrix ιA ιA ℂ) ⊗ₖ Y) ⊗ₖ (1 : Matrix ιC ιC ℂ))
        * ((1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) ⊗ₖ (Z * Z')) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [extA_kronecker, extC, extB_eq_reindex, extA_one_kronecker, ← reindex_prodAssoc_mul,
    ← reindex_prodAssoc_mul, ← reindex_prodAssoc_mul, h]

theorem extA_kronecker_mul_reindex_kronecker (X : Matrix (ιA × ιB) (ιA × ιB) ℂ)
    (Z Z' : Matrix ιC ιC ℂ) (Y : Matrix ιB ιB ℂ) :
    extA (Y ⊗ₖ Z')
        * Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC) (X ⊗ₖ Z)
      = extA ((1 : Matrix ιB ιB ℂ) ⊗ₖ (Z' * Z)) * (extB Y * extC X) := by
  have h : (((1 : Matrix ιA ιA ℂ) ⊗ₖ Y) ⊗ₖ Z') * (X ⊗ₖ Z)
      = ((1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) ⊗ₖ (Z' * Z))
        * ((((1 : Matrix ιA ιA ℂ) ⊗ₖ Y) ⊗ₖ (1 : Matrix ιC ιC ℂ))
          * (X ⊗ₖ (1 : Matrix ιC ιC ℂ))) := by
    simp only [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [extA_kronecker, extC, extB_eq_reindex, extA_one_kronecker, ← reindex_prodAssoc_mul,
    ← reindex_prodAssoc_mul, ← reindex_prodAssoc_mul, h]

/-! ## The two reference states and their support containments -/

/-- The reference state of the `A — B — C` order and its Hermitian image. -/
theorem isHermitian_traceC_ref (ρ : Density (ιA × ιB × ιC)) :
    (traceCₗ ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val)).IsHermitian :=
  traceC_isHermitian (isHermitian_kronecker (marginalA ρ).isHermitian (marginalBC ρ).isHermitian)

/-- The reference state of the mirrored `C — B — A` order and its Hermitian image. -/
theorem isHermitian_traceA_ref (ρ : Density (ιA × ιB × ιC)) :
    (traceAₗ (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
      ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val))).IsHermitian :=
  traceA_isHermitian (posSemidef_reindex_marginalAB_kronecker_marginalC ρ).isHermitian

/-- The `A`-leg support projection acts as an identity on the extended `AB` marginal. -/
theorem extC_supportProj_containment (ρ : Density (ιA × ιB × ιC)) :
    (supportProj (marginalA ρ).posSemidef.isHermitian ⊗ₖ (1 : Matrix (ιB × ιC) (ιB × ιC) ℂ))
        * extC (marginalAB ρ).val
        * (supportProj (marginalA ρ).posSemidef.isHermitian
          ⊗ₖ (1 : Matrix (ιB × ιC) (ιB × ιC) ℂ))
      = extC (marginalAB ρ).val := by
  have h := congrArg (extC (ιC := ιC))
    (supportProj_containment_right (marginalAB ρ).posSemidef
      (marginalA ρ).posSemidef.isHermitian (traceRight_marginalAB ρ))
  rwa [extC_mul, extC_mul, extC_kronecker, Matrix.one_kronecker_one] at h

/-- The `C`-leg support projection acts as an identity on the extended `BC` marginal. -/
theorem extA_supportProj_containment (ρ : Density (ιA × ιB × ιC)) :
    extA (ιA := ιA) ((1 : Matrix ιB ιB ℂ) ⊗ₖ supportProj (marginalC ρ).posSemidef.isHermitian)
        * extA (marginalBC ρ).val
        * extA ((1 : Matrix ιB ιB ℂ) ⊗ₖ supportProj (marginalC ρ).posSemidef.isHermitian)
      = extA (marginalBC ρ).val := by
  have h := congrArg (extA (ιA := ιA))
    (supportProj_containment_left (marginalBC ρ).posSemidef
      (marginalC ρ).posSemidef.isHermitian rfl)
  rwa [extA_mul, extA_mul] at h

/-! ## The Petz maps of the two partial traces -/

/-- PLAN lemma 20: the Petz map of `Tr_C` at `ρ_A ⊗ ρ_BC`, applied to `ρ_AB`, is the
reconstruction `Θ_d Θ_dᴴ` of the datum `d = compare ρ`. -/
theorem petzMap_traceC_apply_marginalAB (ρ : Density (ιA × ιB × ιC)) :
    petzMap traceCₗ ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val) (isHermitian_traceC_ref ρ)
      (marginalAB ρ).val = (recover (compare ρ)).val := by
  have href : traceCₗ ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val)
      = (marginalA ρ).val ⊗ₖ gamma (compare ρ) := by
    rw [traceCₗ_apply, traceC_kronecker, gamma_eq_traceRight_tau, tau_compare]
  have hinv : invSqrt (isHermitian_traceC_ref ρ)
      = invSqrt (marginalA ρ).posSemidef.isHermitian ⊗ₖ invSqrt (gammaIsHermitian (compare ρ)) :=
    invSqrt_eq_kronecker (marginalA ρ).posSemidef (gamma_posSemidef (compare ρ))
      (isHermitian_traceC_ref ρ) href
  rw [petzMap_apply, hinv, sqrt_kronecker (marginalA ρ).posSemidef (marginalBC ρ).posSemidef,
    hsAdjoint_traceCₗ_apply, extC_mul, extC_mul, recover_val, Theta_mul_conjTranspose,
    sigma_compare, tau_compare]
  calc (sqrt (marginalA ρ).val ⊗ₖ sqrt (marginalBC ρ).val)
        * (extC (invSqrt (marginalA ρ).posSemidef.isHermitian
              ⊗ₖ invSqrt (gammaIsHermitian (compare ρ)))
            * extC (marginalAB ρ).val
            * extC (invSqrt (marginalA ρ).posSemidef.isHermitian
              ⊗ₖ invSqrt (gammaIsHermitian (compare ρ))))
        * (sqrt (marginalA ρ).val ⊗ₖ sqrt (marginalBC ρ).val)
      = ((sqrt (marginalA ρ).val ⊗ₖ sqrt (marginalBC ρ).val)
            * extC (invSqrt (marginalA ρ).posSemidef.isHermitian
              ⊗ₖ invSqrt (gammaIsHermitian (compare ρ))))
          * extC (marginalAB ρ).val
          * (extC (invSqrt (marginalA ρ).posSemidef.isHermitian
              ⊗ₖ invSqrt (gammaIsHermitian (compare ρ)))
            * (sqrt (marginalA ρ).val ⊗ₖ sqrt (marginalBC ρ).val)) := by
        simp only [Matrix.mul_assoc]
    _ = (extA (sqrt (marginalBC ρ).val) * extB (invSqrt (gammaIsHermitian (compare ρ)))
            * (supportProj (marginalA ρ).posSemidef.isHermitian
              ⊗ₖ (1 : Matrix (ιB × ιC) (ιB × ιC) ℂ)))
          * extC (marginalAB ρ).val
          * ((supportProj (marginalA ρ).posSemidef.isHermitian
              ⊗ₖ (1 : Matrix (ιB × ιC) (ιB × ιC) ℂ))
            * (extB (invSqrt (gammaIsHermitian (compare ρ)))
              * extA (sqrt (marginalBC ρ).val))) := by
        rw [kronecker_mul_extC_kronecker, extC_kronecker_mul_kronecker,
          sqrt_mul_invSqrt (marginalA ρ).posSemidef, invSqrt_mul_sqrt (marginalA ρ).posSemidef]
    _ = extA (sqrt (marginalBC ρ).val) * extB (invSqrt (gammaIsHermitian (compare ρ)))
          * ((supportProj (marginalA ρ).posSemidef.isHermitian
                ⊗ₖ (1 : Matrix (ιB × ιC) (ιB × ιC) ℂ))
              * extC (marginalAB ρ).val
              * (supportProj (marginalA ρ).posSemidef.isHermitian
                ⊗ₖ (1 : Matrix (ιB × ιC) (ιB × ιC) ℂ)))
          * (extB (invSqrt (gammaIsHermitian (compare ρ)))
            * extA (sqrt (marginalBC ρ).val)) := by
        simp only [Matrix.mul_assoc]
    _ = extA (sqrt (marginalBC ρ).val) * extB (invSqrt (gammaIsHermitian (compare ρ)))
          * extC (marginalAB ρ).val
          * (extB (invSqrt (gammaIsHermitian (compare ρ)))
            * extA (sqrt (marginalBC ρ).val)) := by
        rw [extC_supportProj_containment]
    _ = extA (sqrt (marginalBC ρ).val) * extB (invSqrt (gammaIsHermitian (compare ρ)))
          * extC (marginalAB ρ).val * extB (invSqrt (gammaIsHermitian (compare ρ)))
          * extA (sqrt (marginalBC ρ).val) := by
        simp only [Matrix.mul_assoc]

/-- The mirrored order `C — B — A` (PLAN lemma 22): the Petz map of `Tr_A` at `ρ_AB ⊗ ρ_C`,
applied to `ρ_BC`, is `Θ_dᴴ Θ_d`. -/
theorem petzMap_traceA_apply_marginalBC (ρ : Density (ιA × ιB × ιC)) :
    petzMap traceAₗ (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
        ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val)) (isHermitian_traceA_ref ρ)
        (marginalBC ρ).val
      = (Theta (compare ρ))ᴴ * Theta (compare ρ) := by
  have href : traceAₗ (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
      ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val))
      = gamma (compare ρ) ⊗ₖ (marginalC ρ).val := by
    rw [traceAₗ_apply, traceA_reindex_kronecker, gamma_eq_traceLeft_sigma, sigma_compare]
  have hinv : invSqrt (isHermitian_traceA_ref ρ)
      = invSqrt (gammaIsHermitian (compare ρ)) ⊗ₖ invSqrt (marginalC ρ).posSemidef.isHermitian :=
    invSqrt_eq_kronecker (gamma_posSemidef (compare ρ)) (marginalC ρ).posSemidef
      (isHermitian_traceA_ref ρ) href
  rw [petzMap_apply, hinv,
    sqrt_reindex_prodAssoc (marginalAB ρ).posSemidef (marginalC ρ).posSemidef,
    hsAdjoint_traceAₗ_apply, extA_mul, extA_mul, conjTranspose_mul_Theta, sigma_compare,
    tau_compare]
  calc Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
          (sqrt (marginalAB ρ).val ⊗ₖ sqrt (marginalC ρ).val)
        * (extA (invSqrt (gammaIsHermitian (compare ρ))
              ⊗ₖ invSqrt (marginalC ρ).posSemidef.isHermitian)
            * extA (marginalBC ρ).val
            * extA (invSqrt (gammaIsHermitian (compare ρ))
              ⊗ₖ invSqrt (marginalC ρ).posSemidef.isHermitian))
        * Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
          (sqrt (marginalAB ρ).val ⊗ₖ sqrt (marginalC ρ).val)
      = (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
              (sqrt (marginalAB ρ).val ⊗ₖ sqrt (marginalC ρ).val)
            * extA (invSqrt (gammaIsHermitian (compare ρ))
              ⊗ₖ invSqrt (marginalC ρ).posSemidef.isHermitian))
          * extA (marginalBC ρ).val
          * (extA (invSqrt (gammaIsHermitian (compare ρ))
              ⊗ₖ invSqrt (marginalC ρ).posSemidef.isHermitian)
            * Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
              (sqrt (marginalAB ρ).val ⊗ₖ sqrt (marginalC ρ).val)) := by
        simp only [Matrix.mul_assoc]
    _ = (extC (sqrt (marginalAB ρ).val) * extB (invSqrt (gammaIsHermitian (compare ρ)))
            * extA ((1 : Matrix ιB ιB ℂ)
              ⊗ₖ supportProj (marginalC ρ).posSemidef.isHermitian))
          * extA (marginalBC ρ).val
          * (extA ((1 : Matrix ιB ιB ℂ)
                ⊗ₖ supportProj (marginalC ρ).posSemidef.isHermitian)
            * (extB (invSqrt (gammaIsHermitian (compare ρ)))
              * extC (sqrt (marginalAB ρ).val))) := by
        rw [reindex_kronecker_mul_extA_kronecker, extA_kronecker_mul_reindex_kronecker,
          sqrt_mul_invSqrt (marginalC ρ).posSemidef, invSqrt_mul_sqrt (marginalC ρ).posSemidef]
    _ = extC (sqrt (marginalAB ρ).val) * extB (invSqrt (gammaIsHermitian (compare ρ)))
          * (extA ((1 : Matrix ιB ιB ℂ)
                ⊗ₖ supportProj (marginalC ρ).posSemidef.isHermitian)
              * extA (marginalBC ρ).val
              * extA ((1 : Matrix ιB ιB ℂ)
                ⊗ₖ supportProj (marginalC ρ).posSemidef.isHermitian))
          * (extB (invSqrt (gammaIsHermitian (compare ρ)))
            * extC (sqrt (marginalAB ρ).val)) := by
        simp only [Matrix.mul_assoc]
    _ = extC (sqrt (marginalAB ρ).val) * extB (invSqrt (gammaIsHermitian (compare ρ)))
          * extA (marginalBC ρ).val
          * (extB (invSqrt (gammaIsHermitian (compare ρ)))
            * extC (sqrt (marginalAB ρ).val)) := by
        rw [extA_supportProj_containment]
    _ = extC (sqrt (marginalAB ρ).val) * extB (invSqrt (gammaIsHermitian (compare ρ)))
          * extA (marginalBC ρ).val * extB (invSqrt (gammaIsHermitian (compare ρ)))
          * extC (sqrt (marginalAB ρ).val) := by
        simp only [Matrix.mul_assoc]

end Anamnesis
