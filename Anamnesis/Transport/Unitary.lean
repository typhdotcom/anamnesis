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
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Prod

/-!
# Transport under local unitaries

`Anamnesis.conjDensity U ρ` is the state `U ρ U*`, `Anamnesis.pairUnitary` and
`Anamnesis.localUnitary` assemble unitaries on the binary and tripartite index types, and
`Anamnesis.conjLocal U V W` is the action of `U ⊗ (V ⊗ W)` on joint states.

The four marginals transform covariantly: `Anamnesis.marginalAB_conjLocal`,
`Anamnesis.marginalBC_conjLocal`, `Anamnesis.marginalB_conjLocal`, and the binary
`Anamnesis.traceLeftDensity_conjDensity`, `Anamnesis.traceRightDensity_conjDensity`. So the
comparison square commutes: `Anamnesis.compare_conjLocal` says comparing a conjugated state gives
the conjugated datum `Anamnesis.conjDatum`, which is Amalgam's `Function.Pullback.congr` of the
three conjugations.

The recovery operator is equivariant, `Anamnesis.Theta_conjDatum`, hence so are its normality test
`Anamnesis.isStarNormal_Theta_conjDatum_iff` and the reconstruction
`Anamnesis.recover_conjDatum`. Von Neumann entropy is a unitary invariant
(`Anamnesis.vonNeumannEntropy_conjDensity`, through the characteristic polynomial), so
conditional mutual information and the Markov property are local unitary invariants
(`Anamnesis.cmi_conjLocal`, `Anamnesis.markov_conjLocal_iff`).

The fibers therefore transport: `Anamnesis.completionCongr` and
`Anamnesis.markovCompletionCongr` are the induced equivalences of completion fibers, and
`Anamnesis.markovEquiv_conjLocal` is the naturality of the closing equivalence.

Nothing here assumes invertibility, faithfulness, or full support, and every statement is at
arbitrary finite index types.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

/-! ## Unitary conjugation of matrices -/

section MatrixLevel

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The trace pairing of a matrix against a matrix unit reads off one entry. -/
theorem trace_mul_single (X : Matrix ι ι ℂ) (i j : ι) :
    (X * Matrix.single j i (1 : ℂ)).trace = X i j := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, ite_and, mul_ite,
    Finset.sum_ite_eq]

/-- A matrix is determined by its trace pairings. -/
theorem eq_of_trace_mul_eq {X Y : Matrix ι ι ℂ} (h : ∀ Z, (X * Z).trace = (Y * Z).trace) :
    X = Y := by
  ext i j
  rw [← trace_mul_single X i j, ← trace_mul_single Y i j, h]

/-- Conjugation by a unitary is injective. -/
theorem eq_of_conj_eq {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    {X Y : Matrix ι ι ℂ} (h : U * X * star U = U * Y * star U) : X = Y := by
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have key : ∀ Z : Matrix ι ι ℂ, star U * (U * Z * star U) * U = Z := fun Z => by
    simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [← key X, h, key Y]

/-- Unitary conjugation commutes with the continuous functional calculus. -/
theorem cfc_unitary_conj {U A : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f (U * A * star U) = U * cfc f A * star U := by
  have hV : (hA.eigenvectorUnitary : Matrix ι ι ℂ) ∈ Matrix.unitaryGroup ι ℂ :=
    hA.eigenvectorUnitary.2
  have hstar : star (U * (hA.eigenvectorUnitary : Matrix ι ι ℂ))
      = star (hA.eigenvectorUnitary : Matrix ι ι ℂ) * star U := star_mul _ _
  have hA' : A = (hA.eigenvectorUnitary : Matrix ι ι ℂ)
      * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
      * star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := by
    conv_lhs => rw [← cfc_id' ℝ A hA]
    exact cfc_eq_conj_diagonal hA _
  have hrw : U * A * star U
      = (U * (hA.eigenvectorUnitary : Matrix ι ι ℂ))
        * Matrix.diagonal (fun i => ((hA.eigenvalues i : ℝ) : ℂ))
        * star (U * (hA.eigenvectorUnitary : Matrix ι ι ℂ)) := by
    conv_lhs => rw [hA']
    rw [hstar]
    simp only [Matrix.mul_assoc]
  rw [hrw, cfc_unitary_conj_diagonal (Submonoid.mul_mem _ hU hV) _ f, hstar,
    cfc_eq_conj_diagonal hA f]
  simp only [Matrix.mul_assoc]

/-- The square root of a unitary conjugate. -/
theorem sqrt_conj {U A : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hA : A.PosSemidef) :
    sqrt (U * A * star U) = U * sqrt A * star U := by
  have hpsd : (U * A * star U).PosSemidef := by
    have := hA.mul_mul_conjTranspose_same U
    rwa [← Matrix.star_eq_conjTranspose] at this
  rw [sqrt_eq_cfc hpsd, sqrt_eq_cfc hA, cfc_unitary_conj hU hA.isHermitian]

/-- The inverse square root of a unitary conjugate. -/
theorem invSqrt_conj {U A A' : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hA : A.IsHermitian) (hA' : A'.IsHermitian) (h : A' = U * A * star U) :
    invSqrt hA' = U * invSqrt hA * star U := by
  rw [invSqrt_def hA', invSqrt_def hA, h, cfc_unitary_conj hU hA]

/-- The support projection of a unitary conjugate. -/
theorem supportProj_conj {U A A' : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hA : A.IsHermitian) (hA' : A'.IsHermitian) (h : A' = U * A * star U) :
    supportProj hA' = U * supportProj hA * star U := by
  rw [supportProj_def hA', supportProj_def hA, h, cfc_unitary_conj hU hA]

end MatrixLevel

/-! ## Partial traces of a unitary conjugate -/

section PartialTrace

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] in
theorem star_kronecker (U : Matrix m m ℂ) (V : Matrix n n ℂ) :
    star (U ⊗ₖ V) = star U ⊗ₖ star V := by
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]

/-- The left partial trace of a conjugate by a product unitary is the conjugate of the left
partial trace. -/
theorem traceLeft_conj {U : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hU : U ∈ Matrix.unitaryGroup m ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    traceLeft ((U ⊗ₖ V) * M * star (U ⊗ₖ V)) = V * traceLeft M * star V := by
  refine eq_of_trace_mul_eq fun Y => ?_
  have hK : star (U ⊗ₖ V) * ((1 : Matrix m m ℂ) ⊗ₖ Y) * (U ⊗ₖ V)
      = (1 : Matrix m m ℂ) ⊗ₖ (star V * Y * V) := by
    rw [star_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mem_unitaryGroup_iff'.mp hU]
  calc (traceLeft ((U ⊗ₖ V) * M * star (U ⊗ₖ V)) * Y).trace
      = (((U ⊗ₖ V) * M * star (U ⊗ₖ V)) * ((1 : Matrix m m ℂ) ⊗ₖ Y)).trace :=
        trace_traceLeft_mul _ _
    _ = ((U ⊗ₖ V) * (M * (star (U ⊗ₖ V) * ((1 : Matrix m m ℂ) ⊗ₖ Y)))).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((M * (star (U ⊗ₖ V) * ((1 : Matrix m m ℂ) ⊗ₖ Y))) * (U ⊗ₖ V)).trace :=
        Matrix.trace_mul_comm _ _
    _ = (M * (star (U ⊗ₖ V) * ((1 : Matrix m m ℂ) ⊗ₖ Y) * (U ⊗ₖ V))).trace := by
        simp only [Matrix.mul_assoc]
    _ = (M * ((1 : Matrix m m ℂ) ⊗ₖ (star V * Y * V))).trace := by rw [hK]
    _ = (traceLeft M * (star V * Y * V)).trace := (trace_traceLeft_mul _ _).symm
    _ = ((traceLeft M * star V * Y) * V).trace := by simp only [Matrix.mul_assoc]
    _ = (V * (traceLeft M * star V * Y)).trace := Matrix.trace_mul_comm _ _
    _ = ((V * traceLeft M * star V) * Y).trace := by simp only [Matrix.mul_assoc]

/-- The right partial trace of a conjugate by a product unitary is the conjugate of the right
partial trace. -/
theorem traceRight_conj {U : Matrix m m ℂ} {V : Matrix n n ℂ}
    (hV : V ∈ Matrix.unitaryGroup n ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    traceRight ((U ⊗ₖ V) * M * star (U ⊗ₖ V)) = U * traceRight M * star U := by
  refine eq_of_trace_mul_eq fun X => ?_
  have hK : star (U ⊗ₖ V) * (X ⊗ₖ (1 : Matrix n n ℂ)) * (U ⊗ₖ V)
      = (star U * X * U) ⊗ₖ (1 : Matrix n n ℂ) := by
    rw [star_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.mem_unitaryGroup_iff'.mp hV]
  calc (traceRight ((U ⊗ₖ V) * M * star (U ⊗ₖ V)) * X).trace
      = (((U ⊗ₖ V) * M * star (U ⊗ₖ V)) * (X ⊗ₖ (1 : Matrix n n ℂ))).trace :=
        trace_traceRight_mul _ _
    _ = ((U ⊗ₖ V) * (M * (star (U ⊗ₖ V) * (X ⊗ₖ (1 : Matrix n n ℂ))))).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((M * (star (U ⊗ₖ V) * (X ⊗ₖ (1 : Matrix n n ℂ)))) * (U ⊗ₖ V)).trace :=
        Matrix.trace_mul_comm _ _
    _ = (M * (star (U ⊗ₖ V) * (X ⊗ₖ (1 : Matrix n n ℂ)) * (U ⊗ₖ V))).trace := by
        simp only [Matrix.mul_assoc]
    _ = (M * ((star U * X * U) ⊗ₖ (1 : Matrix n n ℂ))).trace := by rw [hK]
    _ = (traceRight M * (star U * X * U)).trace := (trace_traceRight_mul _ _).symm
    _ = ((traceRight M * star U * X) * U).trace := by simp only [Matrix.mul_assoc]
    _ = (U * (traceRight M * star U * X)).trace := Matrix.trace_mul_comm _ _
    _ = ((U * traceRight M * star U) * X).trace := by simp only [Matrix.mul_assoc]

end PartialTrace

/-! ## The associator -/

section Assoc

variable {ιA ιB ιC : Type}

/-- Reindexing by the associator turns a right-associated Kronecker product into a
left-associated one. -/
theorem kronecker_submatrix_prodAssoc (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ)
    (C : Matrix ιC ιC ℂ) :
    (A ⊗ₖ (B ⊗ₖ C)).submatrix ⇑(Equiv.prodAssoc ιA ιB ιC) ⇑(Equiv.prodAssoc ιA ιB ιC)
      = (A ⊗ₖ B) ⊗ₖ C := by
  ext ⟨⟨a, b⟩, c⟩ ⟨⟨a', b'⟩, c'⟩
  simp [Matrix.submatrix_apply, Equiv.prodAssoc, mul_assoc]

/-- The associator commutes with the adjoint of a local Kronecker product. -/
theorem star_kronecker_submatrix_prodAssoc (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ)
    (C : Matrix ιC ιC ℂ) :
    (star (A ⊗ₖ (B ⊗ₖ C))).submatrix ⇑(Equiv.prodAssoc ιA ιB ιC)
        ⇑(Equiv.prodAssoc ιA ιB ιC) = star ((A ⊗ₖ B) ⊗ₖ C) := by
  rw [Matrix.star_eq_conjTranspose, Matrix.star_eq_conjTranspose,
    ← Matrix.conjTranspose_submatrix, kronecker_submatrix_prodAssoc]

/-- Reindexing by an equivalence is injective. -/
theorem eq_of_submatrix_equiv_eq {p q : Type} (e : p ≃ q) {M N : Matrix q q ℂ}
    (h : M.submatrix ⇑e ⇑e = N.submatrix ⇑e ⇑e) : M = N := by
  have hM := congrArg (fun X : Matrix p p ℂ => X.submatrix ⇑e.symm ⇑e.symm) h
  simp only [Matrix.submatrix_submatrix] at hM
  rwa [show ⇑e ∘ ⇑e.symm = id from funext fun x => e.apply_symm_apply x,
    Matrix.submatrix_id_id] at hM

end Assoc

/-! ## Conjugation of states -/

section Conj

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Undoing a unitary conjugation. -/
theorem conj_star_conj {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (X : Matrix ι ι ℂ) : star U * (U * X * star U) * U = X := by
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
  rw [← Matrix.mul_assoc, h1, Matrix.one_mul]

/-- The underlying matrix of the inverse of a unitary is its adjoint. -/
theorem unitaryGroup_coe_inv (U : Matrix.unitaryGroup ι ℂ) :
    ((U⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = star (U : Matrix ι ι ℂ) :=
  rfl

/-- Conjugation of a state by a unitary. -/
def conjDensity (U : Matrix.unitaryGroup ι ℂ) (ρ : Density ι) : Density ι where
  val := (U : Matrix ι ι ℂ) * ρ.val * star (U : Matrix ι ι ℂ)
  posSemidef := by
    have h := ρ.posSemidef.mul_mul_conjTranspose_same (U : Matrix ι ι ℂ)
    rwa [← Matrix.star_eq_conjTranspose] at h
  trace_eq_one := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.UnitaryGroup.star_mul_self,
      Matrix.one_mul, ρ.trace_eq_one]

@[simp]
theorem conjDensity_val (U : Matrix.unitaryGroup ι ℂ) (ρ : Density ι) :
    (conjDensity U ρ).val
      = (U : Matrix ι ι ℂ) * ρ.val * star (U : Matrix ι ι ℂ) :=
  rfl

@[simp]
theorem conjDensity_conjDensity_inv (U : Matrix.unitaryGroup ι ℂ) (ρ : Density ι) :
    conjDensity U⁻¹ (conjDensity U ρ) = ρ := by
  refine Density.ext ?_
  rw [conjDensity_val, conjDensity_val, unitaryGroup_coe_inv, star_star]
  exact conj_star_conj U.2 ρ.val

@[simp]
theorem conjDensity_inv_conjDensity (U : Matrix.unitaryGroup ι ℂ) (ρ : Density ι) :
    conjDensity U (conjDensity U⁻¹ ρ) = ρ := by
  have h := conjDensity_conjDensity_inv U⁻¹ ρ
  rwa [inv_inv] at h

/-- Conjugation by a unitary as an equivalence of states. -/
def conjDensityEquiv (U : Matrix.unitaryGroup ι ℂ) : Density ι ≃ Density ι where
  toFun := conjDensity U
  invFun := conjDensity U⁻¹
  left_inv := conjDensity_conjDensity_inv U
  right_inv := conjDensity_inv_conjDensity U

@[simp]
theorem conjDensityEquiv_apply (U : Matrix.unitaryGroup ι ℂ) (ρ : Density ι) :
    conjDensityEquiv U ρ = conjDensity U ρ :=
  rfl

/-- The Kronecker product of two unitaries, as a unitary. -/
def pairUnitary (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ) :
    Matrix.unitaryGroup (ι × κ) ℂ :=
  ⟨(U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ), unitaryGroup_kronecker U.2 V.2⟩

theorem pairUnitary_coe (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ) :
    (pairUnitary U V : Matrix (ι × κ) (ι × κ) ℂ)
      = (U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ) :=
  rfl

theorem pairUnitary_inv (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ) :
    pairUnitary U⁻¹ V⁻¹ = (pairUnitary U V)⁻¹ :=
  Subtype.ext (by
    rw [pairUnitary_coe, unitaryGroup_coe_inv, unitaryGroup_coe_inv, unitaryGroup_coe_inv,
      pairUnitary_coe, star_kronecker])

theorem traceLeftDensity_conjDensity (U : Matrix.unitaryGroup ι ℂ)
    (V : Matrix.unitaryGroup κ ℂ) (σ : Density (ι × κ)) :
    traceLeftDensity (conjDensity (pairUnitary U V) σ) = conjDensity V (traceLeftDensity σ) :=
  Density.ext (traceLeft_conj U.2 σ.val)

theorem traceRightDensity_conjDensity (U : Matrix.unitaryGroup ι ℂ)
    (V : Matrix.unitaryGroup κ ℂ) (σ : Density (ι × κ)) :
    traceRightDensity (conjDensity (pairUnitary U V) σ) = conjDensity U (traceRightDensity σ) :=
  Density.ext (traceRight_conj V.2 σ.val)

end Conj

/-! ## Local unitaries on the tripartite index -/

section Local

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The `C` partial trace of a conjugate by a local unitary. -/
theorem traceC_conj {U : Matrix ιA ιA ℂ} {V : Matrix ιB ιB ℂ} {W : Matrix ιC ιC ℂ}
    (hW : W ∈ Matrix.unitaryGroup ιC ℂ) (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    traceC ((U ⊗ₖ (V ⊗ₖ W)) * M * star (U ⊗ₖ (V ⊗ₖ W)))
      = (U ⊗ₖ V) * traceC M * star (U ⊗ₖ V) := by
  rw [traceC, ← Matrix.submatrix_mul_equiv ((U ⊗ₖ (V ⊗ₖ W)) * M) (star (U ⊗ₖ (V ⊗ₖ W)))
      ⇑(Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC) ⇑(Equiv.prodAssoc ιA ιB ιC),
    ← Matrix.submatrix_mul_equiv (U ⊗ₖ (V ⊗ₖ W)) M ⇑(Equiv.prodAssoc ιA ιB ιC)
      (Equiv.prodAssoc ιA ιB ιC) ⇑(Equiv.prodAssoc ιA ιB ιC),
    kronecker_submatrix_prodAssoc, star_kronecker_submatrix_prodAssoc, traceRight_conj hW,
    traceC]

/-- The local unitary `U_A ⊗ (U_B ⊗ U_C)` on the joint space, as a unitary. -/
def localUnitary (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) : Matrix.unitaryGroup (ιA × ιB × ιC) ℂ :=
  pairUnitary U (pairUnitary V W)

theorem localUnitary_coe (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) :
    (localUnitary U V W : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ)
      = (U : Matrix ιA ιA ℂ) ⊗ₖ ((V : Matrix ιB ιB ℂ) ⊗ₖ (W : Matrix ιC ιC ℂ)) :=
  rfl

theorem localUnitary_inv (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) :
    localUnitary U⁻¹ V⁻¹ W⁻¹ = (localUnitary U V W)⁻¹ := by
  rw [localUnitary, pairUnitary_inv, pairUnitary_inv, localUnitary]

/-- Local unitary action on joint states. -/
def conjLocal (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) : Density (ιA × ιB × ιC) :=
  conjDensity (localUnitary U V W) ρ

@[simp]
theorem conjLocal_val (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    (conjLocal U V W ρ).val
      = ((U : Matrix ιA ιA ℂ) ⊗ₖ ((V : Matrix ιB ιB ℂ) ⊗ₖ (W : Matrix ιC ιC ℂ))) * ρ.val
        * star ((U : Matrix ιA ιA ℂ) ⊗ₖ ((V : Matrix ιB ιB ℂ) ⊗ₖ (W : Matrix ιC ιC ℂ))) :=
  rfl

theorem marginalAB_conjLocal (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    marginalAB (conjLocal U V W ρ) = conjDensity (pairUnitary U V) (marginalAB ρ) :=
  Density.ext (traceC_conj W.2 ρ.val)

theorem marginalBC_conjLocal (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    marginalBC (conjLocal U V W ρ) = conjDensity (pairUnitary V W) (marginalBC ρ) :=
  Density.ext (traceLeft_conj U.2 ρ.val)

theorem marginalB_conjLocal (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    marginalB (conjLocal U V W ρ) = conjDensity V (marginalB ρ) := by
  rw [marginalB, marginalAB_conjLocal, traceLeftDensity_conjDensity, marginalB]

theorem conjLocal_conjLocal_inv (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    conjLocal U⁻¹ V⁻¹ W⁻¹ (conjLocal U V W ρ) = ρ := by
  rw [conjLocal, conjLocal, localUnitary_inv, conjDensity_conjDensity_inv]

end Local

/-! ## Conjugation of data -/

section DatumTransport

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- Local unitary action on data: `σ ↦ (U ⊗ V) σ (U ⊗ V)*`, `τ ↦ (V ⊗ W) τ (V ⊗ W)*`. -/
def conjDatum (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) : Datum ιA ιB ιC :=
  Function.Pullback.congr (conjDensityEquiv (pairUnitary U V))
    (conjDensityEquiv (pairUnitary V W)) (conjDensityEquiv V)
    (traceLeftDensity_conjDensity U V) (traceRightDensity_conjDensity V W) d

/-- `conjDatum` is the transport of compatible pairs along the three conjugations. -/
theorem conjDatum_eq_congr (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) :
    conjDatum U V W
      = Function.Pullback.congr (conjDensityEquiv (pairUnitary U V))
          (conjDensityEquiv (pairUnitary V W)) (conjDensityEquiv V)
          (traceLeftDensity_conjDensity U V) (traceRightDensity_conjDensity V W) :=
  rfl

@[simp]
theorem conjDatum_sigma (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    (conjDatum U V W d).sigma = conjDensity (pairUnitary U V) d.sigma :=
  rfl

@[simp]
theorem conjDatum_tau (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    (conjDatum U V W d).tau = conjDensity (pairUnitary V W) d.tau :=
  rfl

theorem conjDatum_conjDatum_inv (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    conjDatum U⁻¹ V⁻¹ W⁻¹ (conjDatum U V W d) = d :=
  Datum.ext'
    (by rw [conjDatum_sigma, conjDatum_sigma, pairUnitary_inv, conjDensity_conjDensity_inv])
    (by rw [conjDatum_tau, conjDatum_tau, pairUnitary_inv, conjDensity_conjDensity_inv])

/-- The comparison square: comparing a conjugated state gives the conjugated datum. -/
theorem compare_conjLocal (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    compare (conjLocal U V W ρ) = conjDatum U V W (compare ρ) :=
  (Function.Pullback.congr_lift (f := marginalAB) (g := marginalBC) (h := marginalB_eq)
    (f' := marginalAB) (g' := marginalBC) (h' := marginalB_eq)
    (conjDensityEquiv (pairUnitary U V)) (conjDensityEquiv (pairUnitary V W))
    (conjDensityEquiv V) (traceLeftDensity_conjDensity U V)
    (traceRightDensity_conjDensity V W) (conjDensityEquiv (localUnitary U V W))
    (marginalAB_conjLocal U V W) (marginalBC_conjLocal U V W) ρ).symm

end DatumTransport

/-! ## The recovery operator under a local unitary -/

section Recovery

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- Conjugation by a unitary is multiplicative. -/
theorem conj_mul_conj {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}
    (hK : K ∈ Matrix.unitaryGroup ι ℂ) (X Y : Matrix ι ι ℂ) :
    K * X * star K * (K * Y * star K) = K * (X * Y) * star K := by
  have h1 : star K * K = 1 := Matrix.mem_unitaryGroup_iff'.mp hK
  calc K * X * star K * (K * Y * star K)
      = K * X * (star K * K) * Y * star K := by simp only [Matrix.mul_assoc]
    _ = K * (X * Y) * star K := by
        rw [h1, Matrix.mul_one]
        simp only [Matrix.mul_assoc]

omit [DecidableEq ιB] [DecidableEq ιC] in
theorem conj_extA {U : Matrix ιA ιA ℂ} (hU : U ∈ Matrix.unitaryGroup ιA ℂ)
    (T Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    (U ⊗ₖ T) * extA Y * star (U ⊗ₖ T) = extA (T * Y * star T) := by
  rw [extA, extA, star_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.mem_unitaryGroup_iff.mp hU]

omit [DecidableEq ιB] in
theorem conj_extB {U : Matrix ιA ιA ℂ} {V : Matrix ιB ιB ℂ} {W : Matrix ιC ιC ℂ}
    (hU : U ∈ Matrix.unitaryGroup ιA ℂ) (hW : W ∈ Matrix.unitaryGroup ιC ℂ)
    (X : Matrix ιB ιB ℂ) :
    (U ⊗ₖ (V ⊗ₖ W)) * extB X * star (U ⊗ₖ (V ⊗ₖ W)) = extB (V * X * star V) := by
  rw [extB_eq_extA, extB_eq_extA, conj_extA hU, star_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mem_unitaryGroup_iff.mp hW]

omit [DecidableEq ιA] [DecidableEq ιB] in
theorem conj_extC {U : Matrix ιA ιA ℂ} {V : Matrix ιB ιB ℂ} {W : Matrix ιC ιC ℂ}
    (hW : W ∈ Matrix.unitaryGroup ιC ℂ) (Z : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (U ⊗ₖ (V ⊗ₖ W)) * extC Z * star (U ⊗ₖ (V ⊗ₖ W))
      = extC ((U ⊗ₖ V) * Z * star (U ⊗ₖ V)) := by
  refine eq_of_submatrix_equiv_eq (Equiv.prodAssoc ιA ιB ιC) ?_
  rw [← Matrix.submatrix_mul_equiv ((U ⊗ₖ (V ⊗ₖ W)) * extC Z) (star (U ⊗ₖ (V ⊗ₖ W)))
      ⇑(Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC) ⇑(Equiv.prodAssoc ιA ιB ιC),
    ← Matrix.submatrix_mul_equiv (U ⊗ₖ (V ⊗ₖ W)) (extC Z) ⇑(Equiv.prodAssoc ιA ιB ιC)
      (Equiv.prodAssoc ιA ιB ιC) ⇑(Equiv.prodAssoc ιA ιB ιC),
    kronecker_submatrix_prodAssoc, star_kronecker_submatrix_prodAssoc, extC_submatrix,
    extC_submatrix, star_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.mem_unitaryGroup_iff.mp hW]

/-- Unitary conjugation preserves normality. -/
theorem isStarNormal_conj_iff {ι : Type} [Fintype ι] [DecidableEq ι] {K : Matrix ι ι ℂ}
    (hK : K ∈ Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    IsStarNormal (K * A * star K) ↔ IsStarNormal A := by
  have hstar : star (K * A * star K) = K * star A * star K := by
    rw [star_mul, star_mul, star_star, Matrix.mul_assoc]
  constructor
  · intro h
    have he := h.star_comm_self.eq
    rw [hstar, conj_mul_conj hK, conj_mul_conj hK] at he
    exact ⟨eq_of_conj_eq hK he⟩
  · intro h
    have he := h.star_comm_self.eq
    refine ⟨?_⟩
    show star (K * A * star K) * (K * A * star K) = K * A * star K * star (K * A * star K)
    rw [hstar, conj_mul_conj hK, conj_mul_conj hK, he]

theorem sqrt_tau_conjDatum (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    sqrt (conjDatum U V W d).tau.val
      = ((V : Matrix ιB ιB ℂ) ⊗ₖ (W : Matrix ιC ιC ℂ)) * sqrt d.tau.val
        * star ((V : Matrix ιB ιB ℂ) ⊗ₖ (W : Matrix ιC ιC ℂ)) := by
  rw [conjDatum_tau, conjDensity_val, pairUnitary_coe,
    sqrt_conj (unitaryGroup_kronecker V.2 W.2) d.tau.posSemidef]

theorem sqrt_sigma_conjDatum (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    sqrt (conjDatum U V W d).sigma.val
      = ((U : Matrix ιA ιA ℂ) ⊗ₖ (V : Matrix ιB ιB ℂ)) * sqrt d.sigma.val
        * star ((U : Matrix ιA ιA ℂ) ⊗ₖ (V : Matrix ιB ιB ℂ)) := by
  rw [conjDatum_sigma, conjDensity_val, pairUnitary_coe,
    sqrt_conj (unitaryGroup_kronecker U.2 V.2) d.sigma.posSemidef]

theorem gamma_conjDatum (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    gamma (conjDatum U V W d)
      = (V : Matrix ιB ιB ℂ) * gamma d * star (V : Matrix ιB ιB ℂ) := by
  rw [gamma_eq_traceRight_tau, gamma_eq_traceRight_tau, conjDatum_tau, conjDensity_val,
    pairUnitary_coe, traceRight_conj W.2]

theorem invSqrt_gamma_conjDatum (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    invSqrt (gammaIsHermitian (conjDatum U V W d))
      = (V : Matrix ιB ιB ℂ) * invSqrt (gammaIsHermitian d) * star (V : Matrix ιB ιB ℂ) :=
  invSqrt_conj V.2 (gammaIsHermitian d) (gammaIsHermitian (conjDatum U V W d))
    (gamma_conjDatum U V W d)

/-- The recovery operator of a conjugated datum is the conjugated recovery operator. -/
theorem Theta_conjDatum (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    Theta (conjDatum U V W d)
      = (localUnitary U V W : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) * Theta d
        * star (localUnitary U V W : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) := by
  have hK : (U : Matrix ιA ιA ℂ) ⊗ₖ ((V : Matrix ιB ιB ℂ) ⊗ₖ (W : Matrix ιC ιC ℂ))
      ∈ Matrix.unitaryGroup (ιA × ιB × ιC) ℂ :=
    unitaryGroup_kronecker U.2 (unitaryGroup_kronecker V.2 W.2)
  rw [Theta, Theta, sqrt_tau_conjDatum, invSqrt_gamma_conjDatum, sqrt_sigma_conjDatum,
    ← conj_extA U.2, ← conj_extB U.2 W.2, ← conj_extC W.2, localUnitary_coe,
    conj_mul_conj hK, conj_mul_conj hK]

/-- Normality of the recovery operator is a local unitary invariant. -/
theorem isStarNormal_Theta_conjDatum_iff (U : Matrix.unitaryGroup ιA ℂ)
    (V : Matrix.unitaryGroup ιB ℂ) (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    IsStarNormal (Theta (conjDatum U V W d)) ↔ IsStarNormal (Theta d) := by
  rw [Theta_conjDatum]
  exact isStarNormal_conj_iff (localUnitary U V W).2 (Theta d)

/-- The reconstruction of a conjugated datum is the conjugated reconstruction. -/
theorem recover_conjDatum (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    recover (conjDatum U V W d) = conjLocal U V W (recover d) := by
  refine Density.ext ?_
  have hstar : ((localUnitary U V W : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) * Theta d
        * star (localUnitary U V W : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ))ᴴ
      = (localUnitary U V W : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) * (Theta d)ᴴ
        * star (localUnitary U V W : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) := by
    rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, star_mul, star_mul,
      star_star, Matrix.mul_assoc]
  show Theta (conjDatum U V W d) * (Theta (conjDatum U V W d))ᴴ
      = (localUnitary U V W : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ)
        * (Theta d * (Theta d)ᴴ)
        * star (localUnitary U V W : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ)
  rw [Theta_conjDatum, hstar, conj_mul_conj (localUnitary U V W).2]

end Recovery

/-! ## Entropy, conditional mutual information, and the Markov property -/

section Entropy

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The characteristic polynomial is a unitary conjugation invariant. -/
theorem charpoly_conj {U A : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    (U * A * star U).charpoly = A.charpoly := by
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have h2 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hinv : U⁻¹ = star U := Matrix.inv_eq_right_inv h2
  have h := Matrix.charpoly_units_conj (⟨U, star U, h2, h1⟩ : (Matrix ι ι ℂ)ˣ) A
  rwa [show ((⟨U, star U, h2, h1⟩ : (Matrix ι ι ℂ)ˣ) : Matrix ι ι ℂ) = U from rfl, hinv] at h

/-- Von Neumann entropy is a unitary conjugation invariant. -/
theorem vonNeumannEntropy_conjDensity (U : Matrix.unitaryGroup ι ℂ) (ρ : Density ι) :
    vonNeumannEntropy (conjDensity U ρ) = vonNeumannEntropy ρ := by
  have hchar : (conjDensity U ρ).val.charpoly = ρ.val.charpoly := charpoly_conj U.2
  have hroots :
      Multiset.map (RCLike.ofReal (K := ℂ) ∘ (conjDensity U ρ).isHermitian.eigenvalues)
        (Finset.univ : Finset ι).val
      = Multiset.map (RCLike.ofReal (K := ℂ) ∘ ρ.isHermitian.eigenvalues)
        (Finset.univ : Finset ι).val := by
    rw [← (conjDensity U ρ).isHermitian.roots_charpoly_eq_eigenvalues,
      ← ρ.isHermitian.roots_charpoly_eq_eigenvalues, hchar]
  have hmap := congrArg (Multiset.map (fun z : ℂ => Real.negMulLog z.re)) hroots
  rw [Multiset.map_map, Multiset.map_map] at hmap
  simp only [Function.comp_def] at hmap
  exact congrArg Multiset.sum hmap

end Entropy

section Invariants

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- Conditional mutual information is a local unitary invariant. -/
theorem cmi_conjLocal (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    cmi (conjLocal U V W ρ) = cmi ρ := by
  rw [cmi, cmi, marginalAB_conjLocal, marginalBC_conjLocal, marginalB_conjLocal,
    vonNeumannEntropy_conjDensity, vonNeumannEntropy_conjDensity, vonNeumannEntropy_conjDensity,
    conjLocal, vonNeumannEntropy_conjDensity]

/-- The Markov property is a local unitary invariant. -/
theorem markov_conjLocal_iff (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    Markov (conjLocal U V W ρ) ↔ Markov ρ := by
  rw [markov_iff_cmi_eq_zero, markov_iff_cmi_eq_zero, cmi_conjLocal]

end Invariants

/-! ## Transport of the completion fibers -/

section Fiber

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- Transport of the completion fiber along a local unitary. -/
def completionCongr (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    Completion d ≃ Completion (conjDatum U V W d) :=
  Function.Pullback.fiberLiftCongr (f := marginalAB) (g := marginalBC) (h := marginalB_eq)
    (f' := marginalAB) (g' := marginalBC) (h' := marginalB_eq)
    (conjDensityEquiv (pairUnitary U V)) (conjDensityEquiv (pairUnitary V W))
    (conjDensityEquiv V) (traceLeftDensity_conjDensity U V)
    (traceRightDensity_conjDensity V W) (conjDensityEquiv (localUnitary U V W))
    (marginalAB_conjLocal U V W) (marginalBC_conjLocal U V W) d

@[simp]
theorem completionCongr_apply_coe (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) (ρ : Completion d) :
    ((completionCongr U V W d ρ : Completion (conjDatum U V W d)) :
        Density (ιA × ιB × ιC)) = conjLocal U V W ρ.val :=
  rfl

/-- Transport of the Markov completion fiber along a local unitary. -/
def markovCompletionCongr (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    MarkovCompletion d ≃ MarkovCompletion (conjDatum U V W d) :=
  Equiv.subtypeEquiv (completionCongr U V W d) fun ρ =>
    (markov_conjLocal_iff U V W ρ.val).symm

@[simp]
theorem markovCompletionCongr_apply_coe (U : Matrix.unitaryGroup ιA ℂ)
    (V : Matrix.unitaryGroup ιB ℂ) (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC)
    (ρ : MarkovCompletion d) :
    ((markovCompletionCongr U V W d ρ).val.val : Density (ιA × ιB × ιC))
      = conjLocal U V W ρ.val.val :=
  rfl

/-- The closing equivalence is natural in the local unitary. -/
theorem markovEquiv_conjLocal (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : {ρ : Density (ιA × ιB × ιC) // Markov ρ}) :
    (markovEquiv ⟨conjLocal U V W ρ.val,
        (markov_conjLocal_iff U V W ρ.val).mpr ρ.property⟩).val
      = conjDatum U V W (markovEquiv ρ).val := by
  rw [markovEquiv_apply_coe, markovEquiv_apply_coe, compare_conjLocal]

end Fiber

end Anamnesis
