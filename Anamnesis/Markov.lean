module

public import Anamnesis.Channel
public import Anamnesis.Comparison
public import Anamnesis.Marginal
public import Anamnesis.Recovery
public import Anamnesis.State
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Prod

/-!
# Operational Markovness and channel bookkeeping

`Anamnesis.traceLeft_ampliate` is the naturality square `Tr_E ∘ (id_E ⊗ Φ) = Φ ∘ Tr_E`, and
`Anamnesis.ampliate_kronecker` computes an ampliation on a product. `Anamnesis.ampliate_ampliate`
identifies a twice-ampliated map with a single ampliation by the product ancilla, which upgrades
complete positivity and the channel property along ampliation in
`Anamnesis.IsCompletelyPositive.ampliate` and `Anamnesis.IsChannel.ampliate`.

The partial traces are channels: `Anamnesis.isChannel_traceRightₗ`,
`Anamnesis.isChannel_traceLeftₗ`, and their tripartite forms `Anamnesis.isChannel_traceAₗ` and
`Anamnesis.isChannel_traceCₗ` for the bundled maps `Anamnesis.traceAₗ` and `Anamnesis.traceCₗ`.
Complete positivity is proved by exhibiting each ampliation as a partial trace of a reindexed
matrix, not through a Kraus decomposition.

`Anamnesis.Markov` is operational Markovness: some channel `B → BC` rebuilds `ρ` from its own
`AB` marginal. `Anamnesis.markov_marginal_law` shows any witness sends the actual `B` marginal to
the actual `BC` marginal, and `Anamnesis.markov_recover_of_marginalAB` exhibits the reconstruction
of a datum whose `AB` marginal law holds as a Markov state.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

variable {ιA ιB ιC ιD ιE ιE' : Type}

/-! ## Naturality and composition of ampliations -/

section Ampliate

variable [Fintype ιE] [DecidableEq ιE]

/-- Naturality: tracing out the ancilla after an ampliation is the map applied to the partial
trace. -/
theorem traceLeft_ampliate (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ)
    (M : Matrix (ιE × ιB) (ιE × ιB) ℂ) : traceLeft (ampliate ιE Φ M) = Φ (traceLeft M) := by
  have hM : traceLeft M
      = ∑ e : ιE, (Matrix.of fun b b' => M (e, b) (e, b') : Matrix ιB ιB ℂ) := by
    ext b b'
    simp [Matrix.sum_apply]
  ext d d'
  simp only [traceLeft_apply, ampliate_apply]
  rw [hM, map_sum, Matrix.sum_apply]

/-- An ampliation on a product acts on the right factor only. -/
theorem ampliate_kronecker (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) (X : Matrix ιE ιE ℂ)
    (Y : Matrix ιB ιB ℂ) : ampliate ιE Φ (X ⊗ₖ Y) = X ⊗ₖ Φ Y := by
  ext ⟨e, d⟩ ⟨e', d'⟩
  have hb : (Matrix.of fun b b' => (X ⊗ₖ Y) (e, b) (e', b') : Matrix ιB ιB ℂ) = X e e' • Y := by
    ext b b'
    simp
  rw [ampliate_apply, hb, map_smul, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul]

/-- Ampliating twice is ampliating by the product ancilla, up to the associator reindexing. -/
theorem ampliate_ampliate [Fintype ιE'] [DecidableEq ιE']
    (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ)
    (M : Matrix (ιE × ιE' × ιB) (ιE × ιE' × ιB) ℂ) :
    ampliate ιE (ampliate ιE' Φ) M
      = (ampliate (ιE × ιE') Φ
            (M.submatrix ⇑(Equiv.prodAssoc ιE ιE' ιB) ⇑(Equiv.prodAssoc ιE ιE' ιB))).submatrix
          ⇑(Equiv.prodAssoc ιE ιE' ιD).symm ⇑(Equiv.prodAssoc ιE ιE' ιD).symm := by
  ext ⟨e, e', d⟩ ⟨f, f', d'⟩
  rfl

end Ampliate

/-- Complete positivity is inherited by every ampliation. -/
theorem IsCompletelyPositive.ampliate {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ}
    (h : IsCompletelyPositive Φ) (ιE : Type) [Fintype ιE] [DecidableEq ιE] :
    IsCompletelyPositive (_root_.Anamnesis.ampliate ιE Φ) := by
  intro k M hM
  rw [ampliate_ampliate]
  refine (Matrix.posSemidef_submatrix_equiv (Equiv.prodAssoc (Fin k) ιE ιD).symm).mpr ?_
  exact h.ampliate_posSemidef (Fin k × ιE)
    ((Matrix.posSemidef_submatrix_equiv (Equiv.prodAssoc (Fin k) ιE ιB)).mpr hM)

/-- The channel property is inherited by every ampliation. -/
theorem IsChannel.ampliate [Fintype ιB] [Fintype ιD] {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ}
    (h : IsChannel Φ) (ιE : Type) [Fintype ιE] [DecidableEq ιE] :
    IsChannel (_root_.Anamnesis.ampliate ιE Φ) where
  cp := h.cp.ampliate ιE
  tp M :=
    calc (_root_.Anamnesis.ampliate ιE Φ M).trace
        = (traceLeft (_root_.Anamnesis.ampliate ιE Φ M)).trace :=
          (trace_traceLeft _).symm
      _ = (Φ (traceLeft M)).trace := by rw [traceLeft_ampliate]
      _ = (traceLeft M).trace := h.tp _
      _ = M.trace := trace_traceLeft M

/-! ## Partial traces as channels -/

section Reindex

/-- Moving an ancilla past the left factor of a binary product. -/
def ancillaSwapEquiv (ιE ιA ιB : Type) : ιA × ιE × ιB ≃ ιE × ιA × ιB where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun q := (q.2.1, q.1, q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Moving an ancilla to the front of a right-associated tripartite index. -/
def tripartiteAncillaEquiv (ιE ιA ιB ιC : Type) :
    (ιE × ιA × ιB) × ιC ≃ ιE × ιA × ιB × ιC where
  toFun p := (p.1.1, p.1.2.1, p.1.2.2, p.2)
  invFun q := ((q.1, q.2.1, q.2.2.1), q.2.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

end Reindex

section PartialTraceChannel

variable [Fintype ιE] [DecidableEq ιE]

/-- An ampliation of the right partial trace is a right partial trace of a reindexed matrix. -/
theorem ampliate_traceRightₗ [Fintype ιB] (M : Matrix (ιE × ιA × ιB) (ιE × ιA × ιB) ℂ) :
    ampliate ιE (traceRightₗ : Matrix (ιA × ιB) (ιA × ιB) ℂ →ₗ[ℂ] Matrix ιA ιA ℂ) M
      = traceRight (M.submatrix ⇑(Equiv.prodAssoc ιE ιA ιB) ⇑(Equiv.prodAssoc ιE ιA ιB)) := by
  ext ⟨e, a⟩ ⟨e', a'⟩
  rfl

/-- An ampliation of the left partial trace is a left partial trace of a reindexed matrix. -/
theorem ampliate_traceLeftₗ [Fintype ιA] (M : Matrix (ιE × ιA × ιB) (ιE × ιA × ιB) ℂ) :
    ampliate ιE (traceLeftₗ : Matrix (ιA × ιB) (ιA × ιB) ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) M
      = traceLeft (M.submatrix ⇑(ancillaSwapEquiv ιE ιA ιB) ⇑(ancillaSwapEquiv ιE ιA ιB)) := by
  ext ⟨e, b⟩ ⟨e', b'⟩
  rfl

end PartialTraceChannel

theorem isCompletelyPositive_traceRightₗ [Fintype ιB] :
    IsCompletelyPositive (traceRightₗ : Matrix (ιA × ιB) (ιA × ιB) ℂ →ₗ[ℂ] Matrix ιA ιA ℂ) := by
  intro k M hM
  rw [ampliate_traceRightₗ]
  exact traceRight_posSemidef ((Matrix.posSemidef_submatrix_equiv _).mpr hM)

theorem isCompletelyPositive_traceLeftₗ [Fintype ιA] :
    IsCompletelyPositive (traceLeftₗ : Matrix (ιA × ιB) (ιA × ιB) ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) := by
  intro k M hM
  rw [ampliate_traceLeftₗ]
  exact traceLeft_posSemidef ((Matrix.posSemidef_submatrix_equiv _).mpr hM)

/-- Discarding the right factor is a channel. -/
theorem isChannel_traceRightₗ [Fintype ιA] [Fintype ιB] :
    IsChannel (traceRightₗ : Matrix (ιA × ιB) (ιA × ιB) ℂ →ₗ[ℂ] Matrix ιA ιA ℂ) where
  cp := isCompletelyPositive_traceRightₗ
  tp M := trace_traceRight M

/-- Discarding the left factor is a channel. -/
theorem isChannel_traceLeftₗ [Fintype ιA] [Fintype ιB] :
    IsChannel (traceLeftₗ : Matrix (ιA × ιB) (ιA × ιB) ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) where
  cp := isCompletelyPositive_traceLeftₗ
  tp M := trace_traceLeft M

/-! ## The tripartite marginals as channels -/

/-- Discarding `A`, as a `ℂ`-linear map on the tripartite space. -/
noncomputable def traceAₗ [Fintype ιA] :
    Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ :=
  traceLeftₗ

/-- Discarding `C`, as a `ℂ`-linear map on the tripartite space. -/
noncomputable def traceCₗ [Fintype ιC] :
    Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ →ₗ[ℂ] Matrix (ιA × ιB) (ιA × ιB) ℂ where
  toFun := traceC
  map_add' M N := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Finset.sum_add_distrib]
  map_smul' c M := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Finset.mul_sum]

@[simp]
theorem traceAₗ_apply [Fintype ιA] (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    traceAₗ M = traceA M :=
  rfl

@[simp]
theorem traceCₗ_apply [Fintype ιC] (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    traceCₗ M = traceC M :=
  rfl

/-- An ampliation of `traceCₗ` is a right partial trace of a reindexed matrix. -/
theorem ampliate_traceCₗ [Fintype ιE] [DecidableEq ιE] [Fintype ιC]
    (M : Matrix (ιE × ιA × ιB × ιC) (ιE × ιA × ιB × ιC) ℂ) :
    ampliate ιE (traceCₗ : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ →ₗ[ℂ] Matrix (ιA × ιB) _ ℂ) M
      = traceRight (M.submatrix ⇑(tripartiteAncillaEquiv ιE ιA ιB ιC)
          ⇑(tripartiteAncillaEquiv ιE ιA ιB ιC)) := by
  ext ⟨e, a, b⟩ ⟨e', a', b'⟩
  rfl

theorem isCompletelyPositive_traceAₗ [Fintype ιA] :
    IsCompletelyPositive (traceAₗ (ιA := ιA) (ιB := ιB) (ιC := ιC)) :=
  isCompletelyPositive_traceLeftₗ

theorem isCompletelyPositive_traceCₗ [Fintype ιC] :
    IsCompletelyPositive (traceCₗ (ιA := ιA) (ιB := ιB) (ιC := ιC)) := by
  intro k M hM
  rw [ampliate_traceCₗ]
  exact traceRight_posSemidef ((Matrix.posSemidef_submatrix_equiv _).mpr hM)

/-- Discarding `A` from the tripartite space is a channel. -/
theorem isChannel_traceAₗ [Fintype ιA] [Fintype ιB] [Fintype ιC] :
    IsChannel (traceAₗ (ιA := ιA) (ιB := ιB) (ιC := ιC)) where
  cp := isCompletelyPositive_traceAₗ
  tp M := trace_traceA M

/-- Discarding `C` from the tripartite space is a channel. -/
theorem isChannel_traceCₗ [Fintype ιA] [Fintype ιB] [Fintype ιC] :
    IsChannel (traceCₗ (ιA := ιA) (ιB := ιB) (ιC := ιC)) where
  cp := isCompletelyPositive_traceCₗ
  tp M := trace_traceC M

/-! ## Operational Markovness -/

section Markov

variable [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- Operational Markovness: some channel `B → BC` rebuilds `ρ` from its own `AB` marginal.
The channel is existentially quantified and is not part of the data. -/
def Markov (ρ : Density (ιA × ιB × ιC)) : Prop :=
  ∃ R : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ,
    IsChannel R ∧ ampliate ιA R (marginalAB ρ).val = ρ.val

/-- Any witnessing channel sends the actual `B` marginal to the actual `BC` marginal. -/
theorem markov_marginal_law {ρ : Density (ιA × ιB × ιC)}
    {R : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ}
    (h : ampliate ιA R (marginalAB ρ).val = ρ.val) :
    R (marginalB ρ).val = (marginalBC ρ).val := by
  have hL := congrArg traceLeft h
  rw [traceLeft_ampliate] at hL
  exact hL

/-- The reconstruction of a datum satisfying the `AB` marginal law is Markov, witnessed by the
full recovery channel. -/
theorem markov_recover_of_marginalAB (d : Datum ιA ιB ιC)
    (h : marginalAB (recover d) = d.sigma) : Markov (recover d) :=
  ⟨petzChannel d, petzChannel_isChannel d, by
    rw [h]
    exact (recover_eq_channel_apply d).2⟩

end Markov

end Anamnesis
