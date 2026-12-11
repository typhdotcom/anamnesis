module

public import Anamnesis.State
public import Mathlib.Algebra.Star.BigOperators
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Logic.Equiv.Prod

/-!
# Partial traces and the tripartite marginals

The partial traces of a matrix on a binary product index `m × n` are

* `Anamnesis.traceRight`, which sums out the right factor and lands in `Matrix m m ℂ`;
* `Anamnesis.traceLeft`, which sums out the left factor and lands in `Matrix n n ℂ`.

All laws are proved once on the binary product and then instantiated. This file provides, for
both maps: the entrywise computation lemma, additivity, `ℂ`-linearity and its bundled `→ₗ[ℂ]`
form, trace preservation, preservation of `Matrix.IsHermitian` and `Matrix.PosSemidef`, the
Kronecker product law, the identity-extension specialization, and the adjointness identity that
turns a marginal statement into a trace pairing.

On the right-associated tripartite index `ιA × ιB × ιC` the same two maps give the marginals:
`Anamnesis.traceA` is `traceLeft` on the binary split `ιA × (ιB × ιC)`, and `Anamnesis.traceC`
is `traceRight` after the associator, with `Anamnesis.traceC_apply` computing it entrywise.
The lawful-state versions are `Anamnesis.traceRightDensity`, `Anamnesis.traceLeftDensity`,
`Anamnesis.marginalAB`, `Anamnesis.marginalBC`, and `Anamnesis.marginalB`.

The commuting square is `Anamnesis.traceLeft_traceC` at matrix level and
`Anamnesis.marginalB_eq` at state level: the `B` marginal computed through `AB` and the `B`
marginal computed through `BC` are the same state. That equation is the commutation datum of the
comparison map built in `Anamnesis/Comparison.lean`.

Singular states are included throughout; no invertibility or support hypothesis appears.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker

namespace Anamnesis

section Binary

variable {m n : Type}

/-- The partial trace over the right factor: `traceRight M a a' = ∑ b, M (a, b) (a', b)`. -/
def traceRight [Fintype n] (M : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  Matrix.of fun a a' => ∑ b : n, M (a, b) (a', b)

/-- The partial trace over the left factor: `traceLeft M b b' = ∑ a, M (a, b) (a, b')`. -/
def traceLeft [Fintype m] (M : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  Matrix.of fun b b' => ∑ a : m, M (a, b) (a, b')

@[simp]
theorem traceRight_apply [Fintype n] (M : Matrix (m × n) (m × n) ℂ) (a a' : m) :
    traceRight M a a' = ∑ b : n, M (a, b) (a', b) :=
  rfl

@[simp]
theorem traceLeft_apply [Fintype m] (M : Matrix (m × n) (m × n) ℂ) (b b' : n) :
    traceLeft M b b' = ∑ a : m, M (a, b) (a, b') :=
  rfl

/-! ### Linearity -/

theorem traceRight_add [Fintype n] (M N : Matrix (m × n) (m × n) ℂ) :
    traceRight (M + N) = traceRight M + traceRight N := by
  ext a a'
  simp [Finset.sum_add_distrib]

theorem traceLeft_add [Fintype m] (M N : Matrix (m × n) (m × n) ℂ) :
    traceLeft (M + N) = traceLeft M + traceLeft N := by
  ext b b'
  simp [Finset.sum_add_distrib]

theorem traceRight_smul [Fintype n] (c : ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    traceRight (c • M) = c • traceRight M := by
  ext a a'
  simp [Finset.mul_sum]

theorem traceLeft_smul [Fintype m] (c : ℂ) (M : Matrix (m × n) (m × n) ℂ) :
    traceLeft (c • M) = c • traceLeft M := by
  ext b b'
  simp [Finset.mul_sum]

@[simp]
theorem traceRight_zero [Fintype n] : traceRight (0 : Matrix (m × n) (m × n) ℂ) = 0 := by
  ext a a'
  simp

@[simp]
theorem traceLeft_zero [Fintype m] : traceLeft (0 : Matrix (m × n) (m × n) ℂ) = 0 := by
  ext b b'
  simp

/-- `traceRight` as a `ℂ`-linear map. -/
def traceRightₗ [Fintype n] : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun := traceRight
  map_add' := traceRight_add
  map_smul' := traceRight_smul

/-- `traceLeft` as a `ℂ`-linear map. -/
def traceLeftₗ [Fintype m] : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := traceLeft
  map_add' := traceLeft_add
  map_smul' := traceLeft_smul

@[simp]
theorem traceRightₗ_apply [Fintype n] (M : Matrix (m × n) (m × n) ℂ) :
    traceRightₗ M = traceRight M :=
  rfl

@[simp]
theorem traceLeftₗ_apply [Fintype m] (M : Matrix (m × n) (m × n) ℂ) :
    traceLeftₗ M = traceLeft M :=
  rfl

/-! ### Trace preservation -/

theorem trace_traceRight [Fintype m] [Fintype n] (M : Matrix (m × n) (m × n) ℂ) :
    (traceRight M).trace = M.trace := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

theorem trace_traceLeft [Fintype m] [Fintype n] (M : Matrix (m × n) (m × n) ℂ) :
    (traceLeft M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, traceLeft_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-! ### Positivity -/

/-- A partial trace is the sum of the diagonal blocks it collects. -/
theorem traceRight_eq_sum [Fintype n] (M : Matrix (m × n) (m × n) ℂ) :
    traceRight M = ∑ b : n, M.submatrix (fun a : m => (a, b)) (fun a : m => (a, b)) := by
  ext a a'
  simp [Matrix.sum_apply]

/-- A partial trace is the sum of the diagonal blocks it collects. -/
theorem traceLeft_eq_sum [Fintype m] (M : Matrix (m × n) (m × n) ℂ) :
    traceLeft M = ∑ a : m, M.submatrix (fun b : n => (a, b)) (fun b : n => (a, b)) := by
  ext b b'
  simp [Matrix.sum_apply]

theorem traceRight_isHermitian [Fintype n] {M : Matrix (m × n) (m × n) ℂ} (hM : M.IsHermitian) :
    (traceRight M).IsHermitian :=
  Matrix.IsHermitian.ext fun a a' => by
    simpa [star_sum] using Finset.sum_congr rfl fun b _ => hM.apply (a, b) (a', b)

theorem traceLeft_isHermitian [Fintype m] {M : Matrix (m × n) (m × n) ℂ} (hM : M.IsHermitian) :
    (traceLeft M).IsHermitian :=
  Matrix.IsHermitian.ext fun b b' => by
    simpa [star_sum] using Finset.sum_congr rfl fun a _ => hM.apply (a, b) (a, b')

theorem traceRight_posSemidef [Fintype n] {M : Matrix (m × n) (m × n) ℂ} (hM : M.PosSemidef) :
    (traceRight M).PosSemidef := by
  rw [traceRight_eq_sum]
  exact Matrix.posSemidef_sum _ fun b _ => hM.submatrix _

theorem traceLeft_posSemidef [Fintype m] {M : Matrix (m × n) (m × n) ℂ} (hM : M.PosSemidef) :
    (traceLeft M).PosSemidef := by
  rw [traceLeft_eq_sum]
  exact Matrix.posSemidef_sum _ fun a _ => hM.submatrix _

/-! ### Product states -/

theorem traceRight_kronecker [Fintype n] (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    traceRight (X ⊗ₖ Y) = Y.trace • X := by
  ext a a'
  simp [Matrix.trace, Matrix.diag, ← Finset.mul_sum, mul_comm]

theorem traceLeft_kronecker [Fintype m] (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    traceLeft (X ⊗ₖ Y) = X.trace • Y := by
  ext b b'
  simp [Matrix.trace, Matrix.diag, ← Finset.sum_mul]

/-- Identity extension on the right is scaling by the dimension of the discarded factor. -/
theorem traceRight_kronecker_one [Fintype n] [DecidableEq n] (X : Matrix m m ℂ) :
    traceRight (X ⊗ₖ (1 : Matrix n n ℂ)) = (Fintype.card n : ℂ) • X := by
  rw [traceRight_kronecker, Matrix.trace_one]

/-- Identity extension on the left is scaling by the dimension of the discarded factor. -/
theorem traceLeft_one_kronecker [Fintype m] [DecidableEq m] (Y : Matrix n n ℂ) :
    traceLeft ((1 : Matrix m m ℂ) ⊗ₖ Y) = (Fintype.card m : ℂ) • Y := by
  rw [traceLeft_kronecker, Matrix.trace_one]

/-! ### Adjointness -/

/-- The right partial trace is adjoint to right identity extension for the trace pairing. This
converts every `traceRight` marginal equation into a trace pairing. -/
theorem trace_traceRight_mul [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix (m × n) (m × n) ℂ) (X : Matrix m m ℂ) :
    (traceRight M * X).trace = (M * (X ⊗ₖ (1 : Matrix n n ℂ))).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, traceRight_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply, Finset.sum_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The left partial trace is adjoint to left identity extension for the trace pairing. -/
theorem trace_traceLeft_mul [Fintype m] [Fintype n] [DecidableEq m]
    (M : Matrix (m × n) (m × n) ℂ) (Y : Matrix n n ℂ) :
    (traceLeft M * Y).trace = (M * ((1 : Matrix m m ℂ) ⊗ₖ Y)).trace := by
  have key : ∀ (a : m) (b : n),
      ∑ q : m × n, M (a, b) q * ((1 : Matrix m m ℂ) ⊗ₖ Y) q (a, b)
        = ∑ b' : n, M (a, b) (a, b') * Y b' b := by
    intro a b
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    simp [Matrix.one_apply, ite_mul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, traceLeft_apply, Finset.sum_mul,
    Fintype.sum_prod_type, key]
  refine Eq.symm ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-! ### Reindexing -/

/-- Trace is invariant under reindexing by an equivalence. Mathlib has no such lemma at the
pinned revision, and the associator of `Anamnesis.traceC` needs it. -/
theorem trace_submatrix_equiv {p q : Type} [Fintype p] [Fintype q] (M : Matrix q q ℂ) (e : p ≃ q) :
    (M.submatrix e e).trace = M.trace :=
  Fintype.sum_equiv e _ _ fun _ => rfl

/-! ### Lawful states -/

/-- The right marginal of a state: `traceRight` preserves positivity and unit trace. -/
def traceRightDensity [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ρ : Density (m × n)) : Density m where
  val := traceRight ρ.val
  posSemidef := traceRight_posSemidef ρ.posSemidef
  trace_eq_one := (trace_traceRight ρ.val).trans ρ.trace_eq_one

/-- The left marginal of a state: `traceLeft` preserves positivity and unit trace. -/
def traceLeftDensity [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ρ : Density (m × n)) : Density n where
  val := traceLeft ρ.val
  posSemidef := traceLeft_posSemidef ρ.posSemidef
  trace_eq_one := (trace_traceLeft ρ.val).trans ρ.trace_eq_one

@[simp]
theorem traceRightDensity_val [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ρ : Density (m × n)) : (traceRightDensity ρ).val = traceRight ρ.val :=
  rfl

@[simp]
theorem traceLeftDensity_val [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (ρ : Density (m × n)) : (traceLeftDensity ρ).val = traceLeft ρ.val :=
  rfl

end Binary

/-! ## The tripartite marginals -/

section Tripartite

variable {ιA ιB ιC : Type}

/-- Discarding the `A` factor of a right-associated tripartite matrix. This is `traceLeft` on the
binary split `ιA × (ιB × ιC)`, definitionally, with no reindexing. -/
def traceA [Fintype ιA] (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    Matrix (ιB × ιC) (ιB × ιC) ℂ :=
  traceLeft M

/-- Discarding the `C` factor of a right-associated tripartite matrix. The associator is confined
to this definition, since `traceRight` expects the discarded factor on the right. -/
def traceC [Fintype ιC] (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    Matrix (ιA × ιB) (ιA × ιB) ℂ :=
  traceRight (M.submatrix ⇑(Equiv.prodAssoc ιA ιB ιC) ⇑(Equiv.prodAssoc ιA ιB ιC))

@[simp]
theorem traceA_apply [Fintype ιA] (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) (x y : ιB × ιC) :
    traceA M x y = ∑ a : ιA, M (a, x) (a, y) :=
  rfl

@[simp]
theorem traceC_apply [Fintype ιC] (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ)
    (a a' : ιA) (b b' : ιB) :
    traceC M (a, b) (a', b') = ∑ c : ιC, M (a, b, c) (a', b', c) :=
  rfl

theorem trace_traceA [Fintype ιA] [Fintype ιB] [Fintype ιC]
    (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) : (traceA M).trace = M.trace :=
  trace_traceLeft M

theorem trace_traceC [Fintype ιA] [Fintype ιB] [Fintype ιC]
    (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) : (traceC M).trace = M.trace :=
  (trace_traceRight _).trans (trace_submatrix_equiv M (Equiv.prodAssoc ιA ιB ιC))

theorem traceA_posSemidef [Fintype ιA] {M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ}
    (hM : M.PosSemidef) : (traceA M).PosSemidef :=
  traceLeft_posSemidef hM

theorem traceC_posSemidef [Fintype ιC] {M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ}
    (hM : M.PosSemidef) : (traceC M).PosSemidef :=
  traceRight_posSemidef (hM.submatrix _)

theorem traceA_isHermitian [Fintype ιA] {M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ}
    (hM : M.IsHermitian) : (traceA M).IsHermitian :=
  traceLeft_isHermitian hM

theorem traceC_isHermitian [Fintype ιC] {M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ}
    (hM : M.IsHermitian) : (traceC M).IsHermitian :=
  traceRight_isHermitian (hM.submatrix _)

/-- The two routes to the `B` marginal agree: discarding `C` and then `A` gives the same matrix
as discarding `A` and then `C`. This commuting square is what the comparison map is built on. -/
theorem traceLeft_traceC [Fintype ιA] [Fintype ιC]
    (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    traceLeft (traceC M) = traceRight (traceA M) := by
  ext b b'
  simpa using Finset.sum_comm

section States

variable [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The supplied `AB` observation of a joint state. -/
def marginalAB (ρ : Density (ιA × ιB × ιC)) : Density (ιA × ιB) where
  val := traceC ρ.val
  posSemidef := traceC_posSemidef ρ.posSemidef
  trace_eq_one := (trace_traceC ρ.val).trans ρ.trace_eq_one

/-- The supplied `BC` observation of a joint state. -/
def marginalBC (ρ : Density (ιA × ιB × ιC)) : Density (ιB × ιC) where
  val := traceA ρ.val
  posSemidef := traceA_posSemidef ρ.posSemidef
  trace_eq_one := (trace_traceA ρ.val).trans ρ.trace_eq_one

@[simp]
theorem marginalAB_val (ρ : Density (ιA × ιB × ιC)) : (marginalAB ρ).val = traceC ρ.val :=
  rfl

@[simp]
theorem marginalBC_val (ρ : Density (ιA × ιB × ιC)) : (marginalBC ρ).val = traceA ρ.val :=
  rfl

/-- The overlap observation of a joint state, computed through its `AB` marginal. -/
def marginalB (ρ : Density (ιA × ιB × ιC)) : Density ιB :=
  traceLeftDensity (marginalAB ρ)

@[simp]
theorem marginalB_val (ρ : Density (ιA × ιB × ιC)) :
    (marginalB ρ).val = traceLeft (traceC ρ.val) :=
  rfl

/-- The two ways of computing the `B` marginal of a joint state agree as lawful states. This is
the commutation datum of the comparison map. -/
theorem marginalB_eq (ρ : Density (ιA × ιB × ιC)) :
    traceLeftDensity (marginalAB ρ) = traceRightDensity (marginalBC ρ) :=
  Density.ext (traceLeft_traceC ρ.val)

/-- The overlap observation is also the `B` marginal of the `BC` observation. -/
theorem marginalB_eq_traceRightDensity_marginalBC (ρ : Density (ιA × ιB × ιC)) :
    marginalB ρ = traceRightDensity (marginalBC ρ) :=
  marginalB_eq ρ

end States

end Tripartite

end Anamnesis
