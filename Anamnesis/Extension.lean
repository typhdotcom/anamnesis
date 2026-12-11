module

public import Anamnesis.Marginal
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Prod

/-!
# Identity extensions on the tripartite index

`Anamnesis.extA`, `Anamnesis.extB`, and `Anamnesis.extC` embed an operator on one part of the
right-associated tripartite index `ιA × ιB × ιC` by tensoring with identities on the others.
`extA` and `extB` are reindex-free; only `extC` carries the associator of `Equiv.prodAssoc`, in
the same direction as `Anamnesis.traceC`.

All three are unital `ℂ`-algebra homomorphisms preserving the conjugate transpose, so operator
products of the recovery formula are literal matrix products on `ιA × ιB × ιC`.

The partial-trace laws are the ones the recovery proof consumes:
`Anamnesis.traceA_extA_mul_mul_extA` and `Anamnesis.traceC_extC_mul_mul_extC` pull an extension
out of a partial trace on the factor it leaves alone, and `Anamnesis.trace_extA_mul`,
`Anamnesis.trace_extC_mul` are the trace pairings. They rest on the binary conjugation laws
`Anamnesis.traceLeft_one_kronecker_mul` and `Anamnesis.traceRight_kronecker_one_mul`.

The index type that does not appear in the argument must be supplied, as in
`extA (ιA := ιA) Y`, `extB (ιA := ιA) (ιC := ιC) X`, `extC (ιC := ιC) X`, unless it is fixed by
the expected type.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker

namespace Anamnesis

/-! ## Conjugation laws for the binary partial traces -/

section Binary

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem traceLeft_one_kronecker_mul (Y : Matrix n n ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    traceLeft (((1 : Matrix m m ℂ) ⊗ₖ Y) * M) = Y * traceLeft M := by
  ext b b'
  simp only [traceLeft_apply, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by simp

omit [DecidableEq n] in
theorem traceLeft_mul_one_kronecker (M : Matrix (m × n) (m × n) ℂ) (Y : Matrix n n ℂ) :
    traceLeft (M * ((1 : Matrix m m ℂ) ⊗ₖ Y)) = traceLeft M * Y := by
  ext b b'
  simp only [traceLeft_apply, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => by simp

omit [DecidableEq m] in
theorem traceRight_kronecker_one_mul (X : Matrix m m ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    traceRight ((X ⊗ₖ (1 : Matrix n n ℂ)) * M) = X * traceRight M := by
  ext a a'
  simp only [traceRight_apply, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_congr rfl fun _ _ => by simp

omit [DecidableEq m] in
theorem traceRight_mul_kronecker_one (M : Matrix (m × n) (m × n) ℂ) (X : Matrix m m ℂ) :
    traceRight (M * (X ⊗ₖ (1 : Matrix n n ℂ))) = traceRight M * X := by
  ext a a'
  simp only [traceRight_apply, Matrix.mul_apply, Matrix.kronecker_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => ?_
  exact Finset.sum_congr rfl fun _ _ => by simp

end Binary

/-! ## The three identity extensions -/

/-- Identity extension of an operator on `B ⊗ C` to the tripartite index. -/
def extA {ιA ιB ιC : Type} [DecidableEq ιA] (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ :=
  (1 : Matrix ιA ιA ℂ) ⊗ₖ Y

/-- Identity extension of an operator on `B` to the tripartite index. -/
def extB {ιA ιB ιC : Type} [DecidableEq ιA] [DecidableEq ιC] (X : Matrix ιB ιB ℂ) :
    Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ :=
  (1 : Matrix ιA ιA ℂ) ⊗ₖ (X ⊗ₖ (1 : Matrix ιC ιC ℂ))

/-- Identity extension of an operator on `A ⊗ B` to the tripartite index, through the
associator. -/
def extC {ιA ιB ιC : Type} [DecidableEq ιC] (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ :=
  Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
    (X ⊗ₖ (1 : Matrix ιC ιC ℂ))

section Laws

variable {ιA ιB ιC : Type}

/-! ### Computation laws -/

@[simp]
theorem extA_apply [DecidableEq ιA] (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) (a a' : ιA)
    (x y : ιB × ιC) : extA Y (a, x) (a', y) = if a = a' then Y x y else 0 := by
  simp [extA, Matrix.one_apply, ite_mul]

@[simp]
theorem extB_apply [DecidableEq ιA] [DecidableEq ιC] (X : Matrix ιB ιB ℂ) (a a' : ιA)
    (b b' : ιB) (c c' : ιC) :
    extB X (a, b, c) (a', b', c') = if a = a' then (if c = c' then X b b' else 0) else 0 := by
  by_cases ha : a = a' <;> by_cases hc : c = c' <;> simp [extB, ha, hc]

@[simp]
theorem extC_apply [DecidableEq ιC] (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) (a a' : ιA) (b b' : ιB)
    (c c' : ιC) : extC X (a, b, c) (a', b', c') = if c = c' then X (a, b) (a', b') else 0 := by
  simp [extC, Matrix.one_apply, mul_ite]

/-- Reindexing `extC` by the associator returns the underlying Kronecker product. -/
theorem extC_submatrix [DecidableEq ιC] (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (extC (ιC := ιC) X).submatrix ⇑(Equiv.prodAssoc ιA ιB ιC) ⇑(Equiv.prodAssoc ιA ιB ιC)
      = X ⊗ₖ (1 : Matrix ιC ιC ℂ) := by
  rw [extC, Matrix.reindex_apply, Matrix.submatrix_submatrix]
  simp

/-! ### Algebra laws -/

@[simp]
theorem extA_one [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ιC] :
    extA (ιA := ιA) (1 : Matrix (ιB × ιC) (ιB × ιC) ℂ) = 1 :=
  Matrix.one_kronecker_one

@[simp]
theorem extB_one [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ιC] :
    extB (ιA := ιA) (ιC := ιC) (1 : Matrix ιB ιB ℂ) = 1 := by
  rw [extB, Matrix.one_kronecker_one, Matrix.one_kronecker_one]

@[simp]
theorem extC_one [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ιC] :
    extC (ιC := ιC) (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) = 1 := by
  rw [extC, Matrix.one_kronecker_one, Matrix.reindex_apply, Matrix.submatrix_one_equiv]

theorem extA_mul [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [Fintype ιC]
    (Y Y' : Matrix (ιB × ιC) (ιB × ιC) ℂ) : extA (ιA := ιA) (Y * Y') = extA Y * extA Y' := by
  rw [extA, extA, extA, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem extB_mul [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [Fintype ιC] [DecidableEq ιC]
    (X X' : Matrix ιB ιB ℂ) : extB (ιA := ιA) (ιC := ιC) (X * X') = extB X * extB X' := by
  rw [extB, extB, extB, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.one_mul]

theorem extC_mul [Fintype ιA] [Fintype ιB] [Fintype ιC] [DecidableEq ιC]
    (X X' : Matrix (ιA × ιB) (ιA × ιB) ℂ) : extC (ιC := ιC) (X * X') = extC X * extC X' := by
  rw [extC, extC, extC, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem extA_add [DecidableEq ιA] (Y Y' : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    extA (ιA := ιA) (Y + Y') = extA Y + extA Y' :=
  Matrix.kronecker_add _ _ _

theorem extB_add [DecidableEq ιA] [DecidableEq ιC] (X X' : Matrix ιB ιB ℂ) :
    extB (ιA := ιA) (ιC := ιC) (X + X') = extB X + extB X' := by
  rw [extB, extB, extB, Matrix.add_kronecker, Matrix.kronecker_add]

theorem extC_add [DecidableEq ιC] (X X' : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    extC (ιC := ιC) (X + X') = extC X + extC X' := by
  rw [extC, extC, extC, Matrix.add_kronecker, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.reindex_apply, Matrix.submatrix_add]
  rfl

theorem extA_smul [DecidableEq ιA] (r : ℂ) (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    extA (ιA := ιA) (r • Y) = r • extA Y :=
  Matrix.kronecker_smul _ _ _

theorem extB_smul [DecidableEq ιA] [DecidableEq ιC] (r : ℂ) (X : Matrix ιB ιB ℂ) :
    extB (ιA := ιA) (ιC := ιC) (r • X) = r • extB X := by
  rw [extB, extB, Matrix.smul_kronecker, Matrix.kronecker_smul]

theorem extC_smul [DecidableEq ιC] (r : ℂ) (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    extC (ιC := ιC) (r • X) = r • extC X := by
  rw [extC, extC, Matrix.smul_kronecker, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_smul]
  rfl

@[simp]
theorem extA_zero [DecidableEq ιA] : extA (ιA := ιA) (0 : Matrix (ιB × ιC) (ιB × ιC) ℂ) = 0 :=
  Matrix.kronecker_zero _

@[simp]
theorem extB_zero [DecidableEq ιA] [DecidableEq ιC] :
    extB (ιA := ιA) (ιC := ιC) (0 : Matrix ιB ιB ℂ) = 0 := by
  rw [extB, Matrix.zero_kronecker, Matrix.kronecker_zero]

@[simp]
theorem extC_zero [DecidableEq ιC] : extC (ιC := ιC) (0 : Matrix (ιA × ιB) (ιA × ιB) ℂ) = 0 := by
  rw [extC, Matrix.zero_kronecker, Matrix.reindex_apply, Matrix.submatrix_zero]
  rfl

theorem extA_conjTranspose [DecidableEq ιA] (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    extA (ιA := ιA) Yᴴ = (extA Y)ᴴ := by
  rw [extA, extA, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem extB_conjTranspose [DecidableEq ιA] [DecidableEq ιC] (X : Matrix ιB ιB ℂ) :
    extB (ιA := ιA) (ιC := ιC) Xᴴ = (extB X)ᴴ := by
  rw [extB, extB, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, Matrix.conjTranspose_one]

theorem extC_conjTranspose [DecidableEq ιC] (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    extC (ιC := ιC) Xᴴ = (extC X)ᴴ := by
  rw [extC, extC, Matrix.reindex_apply, Matrix.reindex_apply, Matrix.conjTranspose_submatrix,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

/-! ### Positivity -/

theorem extA_posSemidef [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [Fintype ιC]
    {Y : Matrix (ιB × ιC) (ιB × ιC) ℂ} (hY : Y.PosSemidef) : (extA (ιA := ιA) Y).PosSemidef :=
  Matrix.PosSemidef.one.kronecker hY

theorem extB_posSemidef [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [Fintype ιC] [DecidableEq ιC]
    {X : Matrix ιB ιB ℂ} (hX : X.PosSemidef) : (extB (ιA := ιA) (ιC := ιC) X).PosSemidef :=
  Matrix.PosSemidef.one.kronecker (hX.kronecker Matrix.PosSemidef.one)

theorem extC_posSemidef [Fintype ιA] [Fintype ιB] [Fintype ιC] [DecidableEq ιC]
    {X : Matrix (ιA × ιB) (ιA × ιB) ℂ} (hX : X.PosSemidef) : (extC (ιC := ιC) X).PosSemidef :=
  (Matrix.posSemidef_submatrix_equiv (Equiv.prodAssoc ιA ιB ιC).symm).mpr
    (hX.kronecker Matrix.PosSemidef.one)

theorem extA_isHermitian [DecidableEq ιA] {Y : Matrix (ιB × ιC) (ιB × ιC) ℂ}
    (hY : Y.IsHermitian) : (extA (ιA := ιA) Y).IsHermitian := by
  rw [Matrix.IsHermitian, ← extA_conjTranspose, hY]

theorem extB_isHermitian [DecidableEq ιA] [DecidableEq ιC] {X : Matrix ιB ιB ℂ}
    (hX : X.IsHermitian) : (extB (ιA := ιA) (ιC := ιC) X).IsHermitian := by
  rw [Matrix.IsHermitian, ← extB_conjTranspose, hX]

theorem extC_isHermitian [DecidableEq ιC] {X : Matrix (ιA × ιB) (ιA × ιB) ℂ}
    (hX : X.IsHermitian) : (extC (ιC := ιC) X).IsHermitian := by
  rw [Matrix.IsHermitian, ← extC_conjTranspose, hX]

/-! ### Injectivity -/

theorem extA_injective [DecidableEq ιA] [Nonempty ιA] :
    Function.Injective (extA (ιA := ιA) (ιB := ιB) (ιC := ιC)) := fun Y Y' h => by
  ext x y
  have := congrFun (congrFun h (Classical.arbitrary ιA, x)) (Classical.arbitrary ιA, y)
  simpa using this

theorem extC_injective [DecidableEq ιC] [Nonempty ιC] :
    Function.Injective (extC (ιA := ιA) (ιB := ιB) (ιC := ιC)) := fun X X' h => by
  ext x y
  have := congrFun (congrFun h (x.1, x.2, Classical.arbitrary ιC))
    (y.1, y.2, Classical.arbitrary ιC)
  simpa using this

theorem extB_injective [DecidableEq ιA] [DecidableEq ιC] [Nonempty ιA] [Nonempty ιC] :
    Function.Injective (extB (ιA := ιA) (ιB := ιB) (ιC := ιC)) := fun X X' h => by
  ext b b'
  have := congrFun (congrFun h (Classical.arbitrary ιA, b, Classical.arbitrary ιC))
    (Classical.arbitrary ιA, b', Classical.arbitrary ιC)
  simpa using this

/-! ### Relations between the three extensions -/

theorem extB_eq_extA [DecidableEq ιA] [DecidableEq ιC] (X : Matrix ιB ιB ℂ) :
    extB (ιA := ιA) (ιC := ιC) X = extA (X ⊗ₖ (1 : Matrix ιC ιC ℂ)) :=
  rfl

theorem extB_eq_extC [DecidableEq ιA] [DecidableEq ιC] (X : Matrix ιB ιB ℂ) :
    extB (ιA := ιA) (ιC := ιC) X = extC ((1 : Matrix ιA ιA ℂ) ⊗ₖ X) :=
  (Matrix.kronecker_assoc _ _ _).symm

/-! ### Partial traces of the extensions -/

theorem traceA_extA_mul_mul_extA [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [Fintype ιC]
    (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ)
    (Y' : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    traceA (extA Y * M * extA Y') = Y * traceA M * Y' := by
  rw [traceA, extA, extA, traceLeft_mul_one_kronecker, traceLeft_one_kronecker_mul, traceA]

theorem traceC_extC_mul_mul_extC [Fintype ιA] [Fintype ιB] [Fintype ιC] [DecidableEq ιC]
    (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ)
    (X' : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceC (extC X * M * extC X') = X * traceC M * X' := by
  rw [traceC, ← Matrix.submatrix_mul_equiv _ (extC X') _ (Equiv.prodAssoc ιA ιB ιC) _,
    ← Matrix.submatrix_mul_equiv (extC X) M _ (Equiv.prodAssoc ιA ιB ιC) _, extC_submatrix,
    extC_submatrix, traceRight_mul_kronecker_one, traceRight_kronecker_one_mul, traceC]

theorem traceA_extC [Fintype ιA] [DecidableEq ιC] (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceA (extC (ιC := ιC) X) = traceLeft X ⊗ₖ (1 : Matrix ιC ιC ℂ) := by
  ext ⟨b, c⟩ ⟨b', c'⟩
  simp only [traceA_apply, extC_apply, Matrix.kronecker_apply, traceLeft_apply, Matrix.one_apply]
  by_cases hc : c = c' <;> simp [hc]

theorem traceC_extA [DecidableEq ιA] [Fintype ιC] (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    traceC (extA (ιA := ιA) Y) = (1 : Matrix ιA ιA ℂ) ⊗ₖ traceRight Y := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [traceC_apply, extA_apply, Matrix.kronecker_apply, traceRight_apply, Matrix.one_apply]
  by_cases ha : a = a' <;> simp [ha]

/-! ### Trace pairings -/

theorem trace_extA_mul [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [Fintype ιC]
    (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    (extA Y * M).trace = (Y * traceA M).trace := by
  rw [Matrix.trace_mul_comm, extA, ← trace_traceLeft_mul M Y, traceA, Matrix.trace_mul_comm]

theorem trace_extC_mul [Fintype ιA] [Fintype ιB] [Fintype ιC] [DecidableEq ιC]
    (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    (extC X * M).trace = (X * traceC M).trace := by
  rw [← trace_submatrix_equiv (extC X * M) (Equiv.prodAssoc ιA ιB ιC),
    ← Matrix.submatrix_mul_equiv (extC X) M _ (Equiv.prodAssoc ιA ιB ιC) _, extC_submatrix,
    Matrix.trace_mul_comm, ← trace_traceRight_mul _ X, traceC, Matrix.trace_mul_comm]

theorem trace_extA [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [Fintype ιC]
    (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    (extA (ιA := ιA) Y).trace = (Fintype.card ιA : ℂ) * Y.trace := by
  rw [extA, Matrix.trace_kronecker, Matrix.trace_one]

theorem trace_extC [Fintype ιA] [Fintype ιB] [Fintype ιC] [DecidableEq ιC]
    (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    (extC (ιC := ιC) X).trace = X.trace * (Fintype.card ιC : ℂ) := by
  rw [← trace_submatrix_equiv (extC X) (Equiv.prodAssoc ιA ιB ιC), extC_submatrix,
    Matrix.trace_kronecker, Matrix.trace_one]

end Laws

end Anamnesis
