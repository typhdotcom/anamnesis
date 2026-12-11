module

public import Anamnesis.Marginal
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Composition
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Prod

/-!
# Complete positivity and channels on finite matrix algebras

`Anamnesis.ampliate ιE Φ` applies a `ℂ`-linear map `Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ`
entrywise to the blocks of a matrix indexed by `ιE × ιB`, so that
`ampliate ιE Φ M (e, d) (e', d') = Φ (fun b b' => M (e, b) (e', b')) d d'`. This is `id_E ⊗ Φ`.

`Anamnesis.IsCompletelyPositive Φ` asks that `ampliate (Fin k) Φ` preserve positive
semidefiniteness for every `k`, and `Anamnesis.IsCompletelyPositive.ampliate_posSemidef`
upgrades this to an arbitrary finite ancilla. `Anamnesis.IsChannel` adds trace preservation on
the whole input algebra.

Sufficient criteria: `Anamnesis.isCompletelyPositive_of_kraus` for a map presented as a finite
sum of conjugations, and the three building blocks used by the recovery map, namely conjugation
`Anamnesis.conjMap`, identity extension `Anamnesis.kroneckerOneMap` and the trace supplement
`Anamnesis.traceSupplement`, each with its ampliation computed in closed form.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

variable {ιB ιD ιF : Type}

/-! ### Ampliation -/

/-- The ampliation `id_E ⊗ Φ`: `Φ` applied entrywise to the `ιE × ιE` blocks of the input. -/
def ampliate (ιE : Type) [Fintype ιE] [DecidableEq ιE]
    (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) :
    Matrix (ιE × ιB) (ιE × ιB) ℂ →ₗ[ℂ] Matrix (ιE × ιD) (ιE × ιD) ℂ :=
  (Matrix.compLinearEquiv ιE ιE ιD ιD ℂ ℂ).toLinearMap ∘ₗ Φ.mapMatrix ∘ₗ
    (Matrix.compLinearEquiv ιE ιE ιB ιB ℂ ℂ).symm.toLinearMap

@[simp]
theorem ampliate_apply (ιE : Type) [Fintype ιE] [DecidableEq ιE]
    (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) (M : Matrix (ιE × ιB) (ιE × ιB) ℂ)
    (e e' : ιE) (d d' : ιD) :
    ampliate ιE Φ M (e, d) (e', d') = Φ (Matrix.of fun b b' => M (e, b) (e', b')) d d' :=
  rfl

section Reindex

variable {ιE ιE' : Type} [Fintype ιE] [DecidableEq ιE] [Fintype ιE'] [DecidableEq ιE']

/-- Ampliation commutes with a reindexing of the ancilla. -/
theorem ampliate_submatrix_prodMap (e : ιE' ≃ ιE) (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ)
    (M : Matrix (ιE × ιB) (ιE × ιB) ℂ) :
    ampliate ιE' Φ (M.submatrix (Prod.map e id) (Prod.map e id))
      = (ampliate ιE Φ M).submatrix (Prod.map e id) (Prod.map e id) := by
  ext ⟨x, d⟩ ⟨y, d'⟩
  rfl

/-- Ampliation by any ancilla of a matrix constant in the ancilla is `Φ` itself. -/
theorem ampliate_submatrix_snd (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) (X : Matrix ιB ιB ℂ) :
    ampliate ιE Φ (X.submatrix Prod.snd Prod.snd) = (Φ X).submatrix Prod.snd Prod.snd := by
  ext ⟨x, d⟩ ⟨y, d'⟩
  rfl

end Reindex

section Algebra

variable {ιE : Type} [Fintype ιE] [DecidableEq ιE]

@[simp]
theorem ampliate_id :
    ampliate ιE (LinearMap.id : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) = LinearMap.id := by
  ext M ⟨e, b⟩ ⟨e', b'⟩
  rfl

theorem ampliate_comp (Ψ : Matrix ιD ιD ℂ →ₗ[ℂ] Matrix ιF ιF ℂ)
    (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) :
    ampliate ιE (Ψ ∘ₗ Φ) = ampliate ιE Ψ ∘ₗ ampliate ιE Φ := by
  ext M ⟨e, f⟩ ⟨e', f'⟩
  rfl

theorem ampliate_add (Φ Ψ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) :
    ampliate ιE (Φ + Ψ) = ampliate ιE Φ + ampliate ιE Ψ := by
  ext M ⟨e, d⟩ ⟨e', d'⟩
  rfl

theorem ampliate_smul (c : ℂ) (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) :
    ampliate ιE (c • Φ) = c • ampliate ιE Φ := by
  ext M ⟨e, d⟩ ⟨e', d'⟩
  rfl

@[simp]
theorem ampliate_zero :
    ampliate ιE (0 : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) = 0 := by
  ext M ⟨e, d⟩ ⟨e', d'⟩
  rfl

theorem ampliate_sum {κ : Type} [Fintype κ] (Ψ : κ → (Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ)) :
    ampliate ιE (∑ i, Ψ i) = ∑ i, ampliate ιE (Ψ i) := by
  ext M ⟨e, d⟩ ⟨e', d'⟩
  simp [ampliate_apply, LinearMap.sum_apply, Matrix.sum_apply]

/-- The partial trace of an ampliation is the trace of `Φ` on each block. -/
theorem traceRight_ampliate [Fintype ιD] (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ)
    (M : Matrix (ιE × ιB) (ιE × ιB) ℂ) (e e' : ιE) :
    traceRight (ampliate ιE Φ M) e e' = (Φ (Matrix.of fun b b' => M (e, b) (e', b'))).trace :=
  rfl

end Algebra

/-! ### Complete positivity -/

/-- Complete positivity: positivity survives ampliation by every ancilla `Fin k`. -/
def IsCompletelyPositive (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k × ιB) (Fin k × ιB) ℂ),
    M.PosSemidef → (ampliate (Fin k) Φ M).PosSemidef

/-- A channel: completely positive and trace preserving on the whole input algebra. -/
structure IsChannel [Fintype ιB] [Fintype ιD] (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) :
    Prop where
  cp : IsCompletelyPositive Φ
  tp : ∀ M, (Φ M).trace = M.trace

namespace IsCompletelyPositive

variable {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ}

/-- Positivity of an ampliation by an arbitrary finite ancilla, not only by `Fin k`. -/
theorem ampliate_posSemidef (h : IsCompletelyPositive Φ) (ιE : Type) [Fintype ιE] [DecidableEq ιE]
    {M : Matrix (ιE × ιB) (ιE × ιB) ℂ} (hM : M.PosSemidef) : (ampliate ιE Φ M).PosSemidef := by
  classical
  set e : Fin (Fintype.card ιE) ≃ ιE := (Fintype.equivFin ιE).symm with he
  have hcoe : ⇑(e.prodCongr (Equiv.refl ιB)) = Prod.map (⇑e) (id : ιB → ιB) := rfl
  have hM' : (M.submatrix (Prod.map (⇑e) (id : ιB → ιB))
      (Prod.map (⇑e) (id : ιB → ιB))).PosSemidef := by
    rw [← hcoe]
    exact (Matrix.posSemidef_submatrix_equiv _).mpr hM
  have hkey := h _ _ hM'
  rw [ampliate_submatrix_prodMap] at hkey
  have hcoeD : ⇑(e.prodCongr (Equiv.refl ιD)) = Prod.map (⇑e) (id : ιD → ιD) := rfl
  rw [← hcoeD] at hkey
  exact (Matrix.posSemidef_submatrix_equiv _).mp hkey

/-- A completely positive map is positive. -/
theorem posSemidef (h : IsCompletelyPositive Φ) {X : Matrix ιB ιB ℂ} (hX : X.PosSemidef) :
    (Φ X).PosSemidef := by
  classical
  have hcoe : ⇑(Equiv.uniqueProd ιB (Fin 1)) = (Prod.snd : Fin 1 × ιB → ιB) := rfl
  have hX' : (X.submatrix (Prod.snd : Fin 1 × ιB → ιB) Prod.snd).PosSemidef := by
    rw [← hcoe]
    exact (Matrix.posSemidef_submatrix_equiv _).mpr hX
  have hkey := h.ampliate_posSemidef (Fin 1) hX'
  rw [ampliate_submatrix_snd] at hkey
  have hcoeD : ⇑(Equiv.uniqueProd ιD (Fin 1)) = (Prod.snd : Fin 1 × ιD → ιD) := rfl
  rw [← hcoeD] at hkey
  exact (Matrix.posSemidef_submatrix_equiv _).mp hkey

theorem comp {Ψ : Matrix ιD ιD ℂ →ₗ[ℂ] Matrix ιF ιF ℂ} (hΨ : IsCompletelyPositive Ψ)
    (hΦ : IsCompletelyPositive Φ) : IsCompletelyPositive (Ψ ∘ₗ Φ) := by
  intro k M hM
  rw [ampliate_comp]
  exact hΨ k _ (hΦ k M hM)

theorem add {Ψ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ} (hΦ : IsCompletelyPositive Φ)
    (hΨ : IsCompletelyPositive Ψ) : IsCompletelyPositive (Φ + Ψ) := by
  intro k M hM
  rw [ampliate_add]
  exact (hΦ k M hM).add (hΨ k M hM)

theorem smul {c : ℝ} (hc : 0 ≤ c) (hΦ : IsCompletelyPositive Φ) :
    IsCompletelyPositive ((c : ℂ) • Φ) := by
  intro k M hM
  rw [ampliate_smul]
  have : ((c : ℂ) • ampliate (Fin k) Φ M) = c • ampliate (Fin k) Φ M := by
    ext p q
    simp [Complex.real_smul]
  rw [LinearMap.smul_apply, this]
  exact (hΦ k M hM).smul hc

end IsCompletelyPositive

theorem isCompletelyPositive_zero :
    IsCompletelyPositive (0 : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) := by
  intro k M _
  rw [ampliate_zero]
  exact Matrix.PosSemidef.zero

theorem isCompletelyPositive_id :
    IsCompletelyPositive (LinearMap.id : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) := by
  intro k M hM
  rw [ampliate_id]
  exact hM

namespace IsChannel

variable [Fintype ιB] [Fintype ιD] {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ}

theorem comp [Fintype ιF] {Ψ : Matrix ιD ιD ℂ →ₗ[ℂ] Matrix ιF ιF ℂ} (hΨ : IsChannel Ψ)
    (hΦ : IsChannel Φ) : IsChannel (Ψ ∘ₗ Φ) where
  cp := hΨ.cp.comp hΦ.cp
  tp M := (hΨ.tp _).trans (hΦ.tp M)

protected theorem id : IsChannel (LinearMap.id : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) where
  cp := isCompletelyPositive_id
  tp _ := rfl

/-- A channel maps states to states at the level of matrices: positivity and trace are kept. -/
theorem posSemidef (h : IsChannel Φ) {X : Matrix ιB ιB ℂ} (hX : X.PosSemidef) :
    (Φ X).PosSemidef :=
  h.cp.posSemidef hX

end IsChannel

/-- Complete positivity and trace preservation are exactly what a channel is. -/
theorem isChannel_of_trace_eq [Fintype ιB] [Fintype ιD] {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ}
    (hcp : IsCompletelyPositive Φ) (htp : ∀ M, (Φ M).trace = M.trace) : IsChannel Φ :=
  ⟨hcp, htp⟩

/-! ### Conjugation -/

section ConjMap

variable [Fintype ιB]

/-- Conjugation by a rectangular matrix: `X ↦ K X Kᴴ`. -/
def conjMap (K : Matrix ιD ιB ℂ) : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ where
  toFun X := K * X * Kᴴ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]

@[simp]
theorem conjMap_apply (K : Matrix ιD ιB ℂ) (X : Matrix ιB ιB ℂ) : conjMap K X = K * X * Kᴴ :=
  rfl

theorem trace_conjMap [Fintype ιD] (K : Matrix ιD ιB ℂ) (X : Matrix ιB ιB ℂ) :
    (conjMap K X).trace = (Kᴴ * K * X).trace := by
  rw [conjMap_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc]

variable {ιE : Type} [Fintype ιE] [DecidableEq ιE]

/-- The ampliation of a conjugation is the conjugation by the ampliated matrix. -/
theorem ampliate_conjMap (K : Matrix ιD ιB ℂ) (M : Matrix (ιE × ιB) (ιE × ιB) ℂ) :
    ampliate ιE (conjMap K) M = ((1 : Matrix ιE ιE ℂ) ⊗ₖ K) * M * ((1 : Matrix ιE ιE ℂ) ⊗ₖ K)ᴴ := by
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  ext ⟨e, d⟩ ⟨e', d'⟩
  simp [ampliate_apply, conjMap_apply, Matrix.mul_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Finset.sum_mul]

theorem isCompletelyPositive_conjMap [Fintype ιD] (K : Matrix ιD ιB ℂ) :
    IsCompletelyPositive (conjMap K) := by
  intro k M hM
  rw [ampliate_conjMap]
  exact hM.mul_mul_conjTranspose_same _

end ConjMap

/-! ### Identity extension -/

section KroneckerOne

variable {ιC : Type} [Fintype ιC] [DecidableEq ιC]

/-- Identity extension `X ↦ X ⊗ I_C`. -/
def kroneckerOneMap (ιC : Type) [Fintype ιC] [DecidableEq ιC] :
    Matrix ιB ιB ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ where
  toFun X := X ⊗ₖ (1 : Matrix ιC ιC ℂ)
  map_add' X Y := Matrix.add_kronecker X Y 1
  map_smul' c X := by
    simp only [RingHom.id_apply, Matrix.smul_kronecker]

@[simp]
theorem kroneckerOneMap_apply (X : Matrix ιB ιB ℂ) :
    kroneckerOneMap ιC X = X ⊗ₖ (1 : Matrix ιC ιC ℂ) :=
  rfl

theorem trace_kroneckerOneMap [Fintype ιB] (X : Matrix ιB ιB ℂ) :
    (X ⊗ₖ (1 : Matrix ιC ιC ℂ)).trace = (Fintype.card ιC : ℂ) * X.trace := by
  rw [Matrix.trace_kronecker, Matrix.trace_one, mul_comm]

variable {ιE : Type} [Fintype ιE] [DecidableEq ιE]

/-- The ampliation of identity extension is identity extension after reassociating the index. -/
theorem ampliate_kroneckerOneMap (M : Matrix (ιE × ιB) (ιE × ιB) ℂ) :
    ampliate ιE (kroneckerOneMap ιC) M
      = Matrix.reindex (Equiv.prodAssoc ιE ιB ιC) (Equiv.prodAssoc ιE ιB ιC)
          (M ⊗ₖ (1 : Matrix ιC ιC ℂ)) := by
  ext ⟨e, b, c⟩ ⟨e', b', c'⟩
  rfl

theorem isCompletelyPositive_kroneckerOneMap [Fintype ιB] :
    IsCompletelyPositive (kroneckerOneMap (ιB := ιB) ιC) := by
  intro k M hM
  rw [ampliate_kroneckerOneMap]
  have hker : (M ⊗ₖ (1 : Matrix ιC ιC ℂ)).PosSemidef := hM.kronecker Matrix.PosSemidef.one
  exact (Matrix.posSemidef_submatrix_equiv (Equiv.prodAssoc (Fin k) ιB ιC).symm).mpr hker

end KroneckerOne

/-! ### The trace supplement -/

section TraceSupplement

variable [Fintype ιB]

/-- The trace supplement `X ↦ Tr(Q X) • τ`. -/
def traceSupplement (Q : Matrix ιB ιB ℂ) (τ : Matrix ιD ιD ℂ) :
    Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ where
  toFun X := (Q * X).trace • τ
  map_add' X Y := by rw [Matrix.mul_add, Matrix.trace_add, add_smul]
  map_smul' c X := by
    rw [RingHom.id_apply, Matrix.mul_smul, Matrix.trace_smul, smul_assoc]

@[simp]
theorem traceSupplement_apply (Q : Matrix ιB ιB ℂ) (τ : Matrix ιD ιD ℂ) (X : Matrix ιB ιB ℂ) :
    traceSupplement Q τ X = (Q * X).trace • τ :=
  rfl

theorem trace_traceSupplement [Fintype ιD] (Q : Matrix ιB ιB ℂ) (τ : Matrix ιD ιD ℂ)
    (X : Matrix ιB ιB ℂ) : (traceSupplement Q τ X).trace = (Q * X).trace * τ.trace := by
  rw [traceSupplement_apply, Matrix.trace_smul, smul_eq_mul]

variable {ιE : Type} [Fintype ιE] [DecidableEq ιE]

/-- The partial trace against `I ⊗ Q` collects the block traces against `Q`. -/
theorem traceRight_one_kronecker_mul (Q : Matrix ιB ιB ℂ) (M : Matrix (ιE × ιB) (ιE × ιB) ℂ)
    (e e' : ιE) :
    traceRight (((1 : Matrix ιE ιE ℂ) ⊗ₖ Q) * M) e e'
      = (Q * Matrix.of fun b b' => M (e, b) (e', b')).trace := by
  show ∑ b : ιB, (((1 : Matrix ιE ιE ℂ) ⊗ₖ Q) * M) (e, b) (e', b)
      = ∑ b : ιB, (Q * Matrix.of fun b b' => M (e, b) (e', b')) b b
  simp [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type]

/-- The ampliation of the trace supplement, in closed form. -/
theorem ampliate_traceSupplement (Q : Matrix ιB ιB ℂ) (τ : Matrix ιD ιD ℂ)
    (M : Matrix (ιE × ιB) (ιE × ιB) ℂ) :
    ampliate ιE (traceSupplement Q τ) M
      = traceRight (((1 : Matrix ιE ιE ℂ) ⊗ₖ Q) * M) ⊗ₖ τ := by
  ext ⟨e, d⟩ ⟨e', d'⟩
  rw [ampliate_apply, traceSupplement_apply, Matrix.kronecker_apply,
    traceRight_one_kronecker_mul, Matrix.smul_apply, smul_eq_mul]

theorem isCompletelyPositive_traceSupplement [Fintype ιD] {Q : Matrix ιB ιB ℂ}
    {τ : Matrix ιD ιD ℂ}
    (hQ : Q.PosSemidef) (hτ : τ.PosSemidef) : IsCompletelyPositive (traceSupplement Q τ) := by
  classical
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  intro k M hM
  rw [ampliate_traceSupplement]
  refine Matrix.PosSemidef.kronecker ?_ hτ
  have hEq : traceRight (((1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ (star B * B)) * M)
      = traceRight (ampliate (Fin k) (conjMap B) M) := by
    ext e e'
    rw [traceRight_one_kronecker_mul, traceRight_ampliate, trace_conjMap]
    rfl
  rw [hEq]
  exact traceRight_posSemidef (isCompletelyPositive_conjMap B k M hM)

end TraceSupplement

/-! ### The Kraus criterion -/

/-- A map presented as a finite sum of conjugations is completely positive. -/
theorem isCompletelyPositive_of_kraus [Fintype ιB] [Fintype ιD] {κ : Type} [Fintype κ]
    (K : κ → Matrix ιD ιB ℂ) (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ)
    (h : ∀ X, Φ X = ∑ i, K i * X * (K i)ᴴ) : IsCompletelyPositive Φ := by
  have hΦ : Φ = ∑ i, conjMap (K i) := by
    ext X d d'
    rw [h X, LinearMap.sum_apply, Matrix.sum_apply, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun i _ => rfl
  rw [hΦ]
  intro k M hM
  rw [ampliate_sum, LinearMap.sum_apply]
  exact Matrix.posSemidef_sum _ fun i _ => isCompletelyPositive_conjMap (K i) k M hM

end Anamnesis
