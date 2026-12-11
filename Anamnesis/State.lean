module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Data.Fintype.Card
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Density operators

A density operator on a finite index type `ι` is a positive semidefinite matrix of unit trace.
The trace is mathlib's unnormalized `Matrix.trace`, so the identity has trace `Fintype.card ι`
and the maximally mixed state carries the factor `(Fintype.card ι : ℂ)⁻¹`.

This file provides:

* `Anamnesis.Density`, the structure of lawful states, with `@[ext]` reducing equality of states
  to equality of the underlying matrices;
* `Anamnesis.Density.isHermitian`, the Hermitian consequence of positivity;
* `Anamnesis.Density.uniform`, the maximally mixed state, and the resulting
  `Nonempty (Density ι)` instance.

Singular states are included: no invertibility, faithfulness, or full-support hypothesis appears.
Equality of states is equality of matrices; no quotient by spectra or unitary orbits is taken.

`Density.uniform` needs `[Nonempty ι]`: on an empty index type every matrix has trace `0`, so no
density operator exists. Positive dimension is exactly what makes a trace-one operator possible.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Anamnesis

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A density operator on `ι`: a positive semidefinite matrix whose (unnormalized) trace is `1`.
The two laws are named fields, so a state carries its properties visibly rather than silently. -/
@[ext]
structure Density (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- The underlying matrix of the state. -/
  val : Matrix ι ι ℂ
  /-- The state is positive semidefinite. -/
  posSemidef : val.PosSemidef
  /-- The state has unit trace. -/
  trace_eq_one : val.trace = 1

namespace Density

/-- The underlying matrix of a density operator is Hermitian. -/
theorem isHermitian (ρ : Density ι) : ρ.val.IsHermitian :=
  ρ.posSemidef.isHermitian

/-- Two states are equal exactly when their underlying matrices are. -/
theorem val_injective : Function.Injective (Density.val (ι := ι)) :=
  fun _ _ h => Density.ext h

/-- The maximally mixed state `(Fintype.card ι)⁻¹ • 1`. Its existence is what `[Nonempty ι]`
buys: on an empty index type no matrix has trace `1`. -/
noncomputable def uniform (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] : Density ι where
  val := (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ)
  posSemidef := by
    have h : ((Fintype.card ι : ℂ))⁻¹ = ((((Fintype.card ι : ℝ))⁻¹ : ℝ) : ℂ) := by
      push_cast
      ring
    have hnn : (0 : ℂ) ≤ ((Fintype.card ι : ℂ))⁻¹ := by
      rw [h, Complex.zero_le_real]
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    exact Matrix.PosSemidef.one.smul hnn
  trace_eq_one := by
    have hcard : (Fintype.card ι : ℂ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero (α := ι))
    rw [Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hcard]

@[simp]
theorem uniform_val (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    (uniform ι).val = (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) :=
  rfl

/-- Positive dimension makes states exist. -/
instance instNonempty [Nonempty ι] : Nonempty (Density ι) :=
  ⟨uniform ι⟩

/-- Positive dimension is also necessary: on an empty index type every matrix has trace `0`. -/
instance instIsEmpty [IsEmpty ι] : IsEmpty (Density ι) :=
  ⟨fun ρ => by
    have h : ρ.val.trace = 0 := by simp [Matrix.trace, Matrix.diag]
    exact zero_ne_one (h.symm.trans ρ.trace_eq_one)⟩

end Density

end Anamnesis
