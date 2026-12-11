module

public import Amalgam.Core.Comparison
public import Anamnesis.Classical
public import Anamnesis.Comparison
public import Anamnesis.Marginal
public import Anamnesis.State
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Diagonal observations: classical distributions as states

A finite distribution `p : Dist ι` becomes a state `Anamnesis.diagonalEmbed p : Density ι` by
placing its values on the diagonal of one fixed product basis, the standard basis of the index
type. On a product index the standard basis of `ι × κ` is the product of the standard bases of
`ι` and `κ`, so the same definition serves the binary and tripartite layers with no reindexing.

The embedding is injective (`Anamnesis.diagonalEmbed_injective`) and commutes with every
marginalization map of `Anamnesis/Marginal.lean`:

* `Anamnesis.traceLeftDensity_diagonalEmbed`, `Anamnesis.traceRightDensity_diagonalEmbed` on a
  binary product;
* `Anamnesis.marginalAB_diagonalEmbed`, `Anamnesis.marginalBC_diagonalEmbed`,
  `Anamnesis.marginalB_diagonalEmbed` on the right-associated tripartite index.

Consequently a classical datum embeds as a quantum datum, `Anamnesis.diagonalDatum`, and the
square of comparisons commutes: `Anamnesis.compare_diagonalEmbed` says that comparing a diagonal
state is embedding the classical comparison. The transport lemmas
`Anamnesis.compare_diagonalEmbed_eq_iff`, `Anamnesis.diagonalEmbed_ne_iff`, and
`Anamnesis.completion_of_classical` carry classical marginal agreement, classical distinctness,
and classical completions to the quantum comparison and its completion fiber.

Nothing here is about a particular distribution: these are the transport laws, and the strict
independent/correlated control that uses them lives in `Anamnesis/Models/FairBits.lean`. Nothing
here concerns Markovness, recovery maps, or entropy, which are treated in other modules.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder

namespace Anamnesis

section Embed

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The diagonal embedding of a finite distribution: the state whose matrix is the diagonal
matrix of the distribution's values, in the standard basis of the index type. This is the one
fixed product basis used for every diagonal embedding, and on a product index it is the product
of the standard bases of the factors. -/
def diagonalEmbed (p : Dist ι) : Density ι where
  val := Matrix.diagonal fun i => (p.val i : ℂ)
  posSemidef :=
    Matrix.PosSemidef.diagonal fun i => by
      rw [Pi.zero_apply, Complex.zero_le_real]
      exact p.nonneg i
  trace_eq_one := by
    rw [Matrix.trace_diagonal, ← Complex.ofReal_sum, p.sum_eq_one, Complex.ofReal_one]

@[simp]
theorem diagonalEmbed_val (p : Dist ι) :
    (diagonalEmbed p).val = Matrix.diagonal fun i => (p.val i : ℂ) :=
  rfl

/-- The entries of a diagonal state: the distribution's values on the diagonal, zero off it. -/
theorem diagonalEmbed_val_apply (p : Dist ι) (i j : ι) :
    (diagonalEmbed p).val i j = if i = j then (p.val i : ℂ) else 0 :=
  Matrix.diagonal_apply _ i j

/-- The diagonal entries of a diagonal state are the distribution's values. -/
@[simp]
theorem diagonalEmbed_val_self (p : Dist ι) (i : ι) : (diagonalEmbed p).val i i = (p.val i : ℂ) :=
  Matrix.diagonal_apply_eq _ i

/-- Distinct distributions embed as distinct states. -/
theorem diagonalEmbed_injective : Function.Injective (diagonalEmbed (ι := ι)) := by
  intro p q h
  have hval : (Matrix.diagonal fun i => (p.val i : ℂ)) = Matrix.diagonal fun i => (q.val i : ℂ) :=
    congrArg Density.val h
  have hfun : (fun i => (p.val i : ℂ)) = fun i => (q.val i : ℂ) :=
    Matrix.diagonal_injective hval
  exact Dist.ext (funext fun i => Complex.ofReal_injective (congrFun hfun i))

/-- Two distributions embed as the same state exactly when they are equal. -/
@[simp]
theorem diagonalEmbed_inj {p q : Dist ι} : diagonalEmbed p = diagonalEmbed q ↔ p = q :=
  diagonalEmbed_injective.eq_iff

/-- Distinct distributions embed as distinct states, in the form used by the controls. -/
theorem diagonalEmbed_ne_iff {p q : Dist ι} : diagonalEmbed p ≠ diagonalEmbed q ↔ p ≠ q :=
  diagonalEmbed_inj.ne

end Embed

/-! ## Partial traces of diagonal matrices -/

section MatrixLaws

variable {m n : Type} [DecidableEq m] [DecidableEq n]

/-- The left partial trace of a diagonal matrix is diagonal, with entries summed over the
discarded left factor. -/
theorem traceLeft_diagonal [Fintype m] (d : m × n → ℂ) :
    traceLeft (Matrix.diagonal d) = Matrix.diagonal fun b => ∑ a : m, d (a, b) := by
  ext b b'
  simp only [traceLeft_apply, Matrix.diagonal_apply, Prod.mk.injEq, true_and]
  split_ifs with h
  · subst h; rfl
  · exact Finset.sum_const_zero

/-- The right partial trace of a diagonal matrix is diagonal, with entries summed over the
discarded right factor. -/
theorem traceRight_diagonal [Fintype n] (d : m × n → ℂ) :
    traceRight (Matrix.diagonal d) = Matrix.diagonal fun a => ∑ b : n, d (a, b) := by
  ext a a'
  simp only [traceRight_apply, Matrix.diagonal_apply, Prod.mk.injEq, and_true]
  split_ifs with h
  · subst h; rfl
  · exact Finset.sum_const_zero

variable {ιA ιB ιC : Type} [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ιC]

/-- Discarding the `A` factor of a diagonal tripartite matrix gives a diagonal matrix. -/
theorem traceA_diagonal [Fintype ιA] (d : ιA × ιB × ιC → ℂ) :
    traceA (Matrix.diagonal d) = Matrix.diagonal fun x : ιB × ιC => ∑ a : ιA, d (a, x) :=
  traceLeft_diagonal d

/-- Discarding the `C` factor of a diagonal tripartite matrix gives a diagonal matrix. -/
theorem traceC_diagonal [Fintype ιC] (d : ιA × ιB × ιC → ℂ) :
    traceC (Matrix.diagonal d) =
      Matrix.diagonal fun x : ιA × ιB => ∑ c : ιC, d (x.1, x.2, c) := by
  ext x y
  obtain ⟨a, b⟩ := x
  obtain ⟨a', b'⟩ := y
  simp only [traceC_apply, Matrix.diagonal_apply, Prod.mk.injEq, and_true]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; rfl
  · exact Finset.sum_const_zero

end MatrixLaws

/-! ## The embedding commutes with the marginals -/

section Marginals

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Summing out the left factor commutes with the diagonal embedding. -/
@[simp]
theorem traceLeftDensity_diagonalEmbed (p : Dist (m × n)) :
    traceLeftDensity (diagonalEmbed p) = diagonalEmbed p.marginLeft := by
  refine Density.ext ?_
  rw [traceLeftDensity_val, diagonalEmbed_val, traceLeft_diagonal, diagonalEmbed_val]
  exact congrArg Matrix.diagonal (funext fun b => (Complex.ofReal_sum _ _).symm)

/-- Summing out the right factor commutes with the diagonal embedding. -/
@[simp]
theorem traceRightDensity_diagonalEmbed (p : Dist (m × n)) :
    traceRightDensity (diagonalEmbed p) = diagonalEmbed p.marginRight := by
  refine Density.ext ?_
  rw [traceRightDensity_val, diagonalEmbed_val, traceRight_diagonal, diagonalEmbed_val]
  exact congrArg Matrix.diagonal (funext fun a => (Complex.ofReal_sum _ _).symm)

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The `AB` observation of a diagonal state is the embedding of the classical `AB` marginal. -/
@[simp]
theorem marginalAB_diagonalEmbed (p : Dist (ιA × ιB × ιC)) :
    marginalAB (diagonalEmbed p) = diagonalEmbed p.marginAB := by
  refine Density.ext ?_
  rw [marginalAB_val, diagonalEmbed_val, traceC_diagonal, diagonalEmbed_val]
  exact congrArg Matrix.diagonal (funext fun x => (Complex.ofReal_sum _ _).symm)

/-- The `BC` observation of a diagonal state is the embedding of the classical `BC` marginal. -/
@[simp]
theorem marginalBC_diagonalEmbed (p : Dist (ιA × ιB × ιC)) :
    marginalBC (diagonalEmbed p) = diagonalEmbed p.marginBC := by
  refine Density.ext ?_
  rw [marginalBC_val, diagonalEmbed_val, traceA_diagonal, diagonalEmbed_val]
  exact congrArg Matrix.diagonal (funext fun x => (Complex.ofReal_sum _ _).symm)

/-- The overlap observation of a diagonal state is the embedding of the classical `B`
marginal. -/
@[simp]
theorem marginalB_diagonalEmbed (p : Dist (ιA × ιB × ιC)) :
    marginalB (diagonalEmbed p) = diagonalEmbed p.marginB := by
  rw [marginalB, marginalAB_diagonalEmbed, traceLeftDensity_diagonalEmbed,
    Dist.marginLeft_marginAB]

end Marginals

/-! ## The embedding commutes with the comparison -/

section Comparison

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The diagonal embedding of a classical datum: both supplied observations are embedded, and
their overlap agreement is transported by `Anamnesis.traceLeftDensity_diagonalEmbed` and
`Anamnesis.traceRightDensity_diagonalEmbed`. -/
def diagonalDatum (d : ClassicalDatum ιA ιB ιC) : Datum ιA ιB ιC :=
  Function.Pullback.mk (diagonalEmbed d.pAB) (diagonalEmbed d.pBC) <| by
    rw [traceLeftDensity_diagonalEmbed, traceRightDensity_diagonalEmbed, d.overlap]

@[simp]
theorem diagonalDatum_sigma (d : ClassicalDatum ιA ιB ιC) :
    (diagonalDatum d).sigma = diagonalEmbed d.pAB :=
  rfl

@[simp]
theorem diagonalDatum_tau (d : ClassicalDatum ιA ιB ιC) :
    (diagonalDatum d).tau = diagonalEmbed d.pBC :=
  rfl

/-- Distinct classical data embed as distinct quantum data. -/
theorem diagonalDatum_injective :
    Function.Injective (diagonalDatum (ιA := ιA) (ιB := ιB) (ιC := ιC)) := by
  intro d e h
  refine Function.Pullback.ext ?_ ?_
  · exact diagonalEmbed_injective (congrArg Datum.sigma h)
  · exact diagonalEmbed_injective (congrArg Datum.tau h)

/-- Two classical data embed as the same quantum datum exactly when they are equal. -/
@[simp]
theorem diagonalDatum_inj {d e : ClassicalDatum ιA ιB ιC} :
    diagonalDatum d = diagonalDatum e ↔ d = e :=
  diagonalDatum_injective.eq_iff

/-- The comparison square commutes: comparing the diagonal state of a distribution embeds the
classical comparison of that distribution. -/
theorem compare_diagonalEmbed (p : Dist (ιA × ιB × ιC)) :
    compare (diagonalEmbed p) = diagonalDatum (classicalCompare p) :=
  Datum.ext' (by rw [sigma_compare, diagonalDatum_sigma, marginalAB_diagonalEmbed,
      classicalCompare_pAB])
    (by rw [tau_compare, diagonalDatum_tau, marginalBC_diagonalEmbed, classicalCompare_pBC])

/-- Marginal agreement transports both ways: two diagonal states have the same supplied
observations exactly when the underlying distributions have the same classical observations. -/
theorem compare_diagonalEmbed_eq_iff {p q : Dist (ιA × ιB × ιC)} :
    compare (diagonalEmbed p) = compare (diagonalEmbed q) ↔ classicalCompare p = classicalCompare q
    := by
  rw [compare_diagonalEmbed, compare_diagonalEmbed, diagonalDatum_inj]

/-- A classical completion of `d` gives a completion of the embedded datum, with the diagonal
state of the classical completion as its underlying joint state. -/
def completion_of_classical {p : Dist (ιA × ιB × ιC)} {d : ClassicalDatum ιA ιB ιC}
    (h : classicalCompare p = d) : Completion (diagonalDatum d) :=
  ⟨diagonalEmbed p, by rw [compare_diagonalEmbed, h]⟩

/-- The completion produced by `Anamnesis.completion_of_classical` is the diagonal state of the
classical completion it came from. -/
@[simp]
theorem completion_of_classical_coe {p : Dist (ιA × ιB × ιC)} {d : ClassicalDatum ιA ιB ιC}
    (h : classicalCompare p = d) :
    (completion_of_classical h : Density (ιA × ιB × ιC)) = diagonalEmbed p :=
  rfl

/-- Every embedded classical datum has a completion, because the classical comparison is
surjective. -/
theorem nonempty_completion_diagonalDatum (d : ClassicalDatum ιA ιB ιC) :
    Nonempty (Completion (diagonalDatum d)) :=
  ⟨completion_of_classical (classicalCompare_glue d)⟩

end Comparison

end Anamnesis
