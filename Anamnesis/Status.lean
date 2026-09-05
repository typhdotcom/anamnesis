import Amalgam.Core.Comparison
import Amalgam.Core.Fiber
import Anamnesis.Classical
import Anamnesis.Comparison
import Anamnesis.Diagonal
import Anamnesis.Marginal
import Anamnesis.Models.FairBits
import Anamnesis.State
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Prod
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Status manifest

Every load-bearing mathematical claim `README.md` makes is restated here as an `example` with an
explicit type. Renaming, weakening, or deleting a result breaks this file, which is what makes
stale prose detectable. Generic claims are mirrored at the generality the README advertises:
arbitrary finite index types, with `DecidableEq` exactly where the quantum layer needs it and
without it in the classical layer. Concrete claims are mirrored on the concrete `Bool` indices
that carry them.

No library module imports this file; only the root `Anamnesis` aggregator does, so the manifest
compiles with every build.

Two things the file certifies are not project theorems: the pinned Amalgam comparison and fiber
API is reachable, through the examples in the last two sections; and the mathlib modules listed
as dependency reconnaissance exist at the pinned revision, which the imports above are the
evidence for.

The section headings match the README headings.
-/

open Matrix
open scoped ComplexOrder Kronecker

universe uX uY uL uR uB

namespace Anamnesis.Status

/-! ## Density operators and partial traces -/

section States

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A state is a positive semidefinite matrix of unit trace, with both laws as named fields. -/
example (ρ : Density ι) : ρ.val.PosSemidef ∧ ρ.val.trace = 1 :=
  ⟨ρ.posSemidef, ρ.trace_eq_one⟩

/-- The underlying matrix of a state is Hermitian. -/
example (ρ : Density ι) : ρ.val.IsHermitian :=
  ρ.isHermitian

/-- Equality of states is equality of matrices. -/
example : Function.Injective (Density.val (ι := ι)) :=
  Density.val_injective

/-- Positive dimension makes the maximally mixed state exist. -/
noncomputable example [Nonempty ι] : Density ι :=
  Density.uniform ι

/-- On an empty index type no state exists, since every matrix there has trace `0`. -/
example [IsEmpty ι] : IsEmpty (Density ι) :=
  Density.instIsEmpty

end States

section Binary

variable {m n : Type}

/-- The right partial trace sums out the right factor, entrywise. -/
example [Fintype n] (M : Matrix (m × n) (m × n) ℂ) (a a' : m) :
    traceRight M a a' = ∑ b : n, M (a, b) (a', b) :=
  traceRight_apply M a a'

/-- The left partial trace sums out the left factor, entrywise. -/
example [Fintype m] (M : Matrix (m × n) (m × n) ℂ) (b b' : n) :
    traceLeft M b b' = ∑ a : m, M (a, b) (a, b') :=
  traceLeft_apply M b b'

/-- The right partial trace is `ℂ`-linear. -/
example [Fintype n] : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix m m ℂ :=
  traceRightₗ

/-- The left partial trace is `ℂ`-linear. -/
example [Fintype m] : Matrix (m × n) (m × n) ℂ →ₗ[ℂ] Matrix n n ℂ :=
  traceLeftₗ

/-- The right partial trace preserves the trace. -/
example [Fintype m] [Fintype n] (M : Matrix (m × n) (m × n) ℂ) :
    (traceRight M).trace = M.trace :=
  trace_traceRight M

/-- The left partial trace preserves the trace. -/
example [Fintype m] [Fintype n] (M : Matrix (m × n) (m × n) ℂ) :
    (traceLeft M).trace = M.trace :=
  trace_traceLeft M

/-- The right partial trace preserves positive semidefiniteness. -/
example [Fintype n] {M : Matrix (m × n) (m × n) ℂ} (hM : M.PosSemidef) :
    (traceRight M).PosSemidef :=
  traceRight_posSemidef hM

/-- The left partial trace preserves positive semidefiniteness. -/
example [Fintype m] {M : Matrix (m × n) (m × n) ℂ} (hM : M.PosSemidef) :
    (traceLeft M).PosSemidef :=
  traceLeft_posSemidef hM

/-- The right partial trace preserves Hermitianness. -/
example [Fintype n] {M : Matrix (m × n) (m × n) ℂ} (hM : M.IsHermitian) :
    (traceRight M).IsHermitian :=
  traceRight_isHermitian hM

/-- The left partial trace preserves Hermitianness. -/
example [Fintype m] {M : Matrix (m × n) (m × n) ℂ} (hM : M.IsHermitian) :
    (traceLeft M).IsHermitian :=
  traceLeft_isHermitian hM

/-- A partial trace is the sum of the diagonal blocks it collects; this is what gives
positivity. -/
example [Fintype n] (M : Matrix (m × n) (m × n) ℂ) :
    traceRight M = ∑ b : n, M.submatrix (fun a : m => (a, b)) (fun a : m => (a, b)) :=
  traceRight_eq_sum M

/-- The Kronecker product law for the right partial trace. -/
example [Fintype n] (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    traceRight (X ⊗ₖ Y) = Y.trace • X :=
  traceRight_kronecker X Y

/-- The Kronecker product law for the left partial trace. -/
example [Fintype m] (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    traceLeft (X ⊗ₖ Y) = X.trace • Y :=
  traceLeft_kronecker X Y

/-- Identity extension on the right is scaling by the dimension of the discarded factor. -/
example [Fintype n] [DecidableEq n] (X : Matrix m m ℂ) :
    traceRight (X ⊗ₖ (1 : Matrix n n ℂ)) = (Fintype.card n : ℂ) • X :=
  traceRight_kronecker_one X

/-- Identity extension on the left is scaling by the dimension of the discarded factor. -/
example [Fintype m] [DecidableEq m] (Y : Matrix n n ℂ) :
    traceLeft ((1 : Matrix m m ℂ) ⊗ₖ Y) = (Fintype.card m : ℂ) • Y :=
  traceLeft_one_kronecker Y

/-- The right partial trace is adjoint to right identity extension for the trace pairing. -/
example [Fintype m] [Fintype n] [DecidableEq n] (M : Matrix (m × n) (m × n) ℂ)
    (X : Matrix m m ℂ) :
    (traceRight M * X).trace = (M * (X ⊗ₖ (1 : Matrix n n ℂ))).trace :=
  trace_traceRight_mul M X

/-- The left partial trace is adjoint to left identity extension for the trace pairing. -/
example [Fintype m] [Fintype n] [DecidableEq m] (M : Matrix (m × n) (m × n) ℂ)
    (Y : Matrix n n ℂ) :
    (traceLeft M * Y).trace = (M * ((1 : Matrix m m ℂ) ⊗ₖ Y)).trace :=
  trace_traceLeft_mul M Y

/-- Positivity and trace preservation give the lawful-state right marginal. -/
example [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (ρ : Density (m × n)) :
    Density m :=
  traceRightDensity ρ

/-- Positivity and trace preservation give the lawful-state left marginal. -/
example [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (ρ : Density (m × n)) :
    Density n :=
  traceLeftDensity ρ

end Binary

section Tripartite

variable {ιA ιB ιC : Type}

/-- Discarding `A` is the left partial trace of the split `ιA × (ιB × ιC)`, with no
reindexing. -/
example [Fintype ιA] (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) : traceA M = traceLeft M :=
  rfl

/-- Discarding `C` computes entrywise, with the associator confined to the definition. -/
example [Fintype ιC] (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) (a a' : ιA) (b b' : ιB) :
    traceC M (a, b) (a', b') = ∑ c : ιC, M (a, b, c) (a', b', c) :=
  traceC_apply M a a' b b'

/-- The commuting square at matrix level. -/
example [Fintype ιA] [Fintype ιC] (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    traceLeft (traceC M) = traceRight (traceA M) :=
  traceLeft_traceC M

variable [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The commuting square at state level: the two routes to the `B` marginal agree. -/
example (ρ : Density (ιA × ιB × ιC)) :
    traceLeftDensity (marginalAB ρ) = traceRightDensity (marginalBC ρ) :=
  marginalB_eq ρ

/-- The overlap observation is also the `B` marginal of the `BC` observation. -/
example (ρ : Density (ιA × ιB × ιC)) : marginalB ρ = traceRightDensity (marginalBC ρ) :=
  marginalB_eq_traceRightDensity_marginalBC ρ

end Tripartite

/-! ## The comparison and the completion fiber -/

section Comparison

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- Observation data is the compatible-pair set of the span of the two marginalizations. -/
example :
    Datum ιA ιB ιC =
      Function.Pullback (traceLeftDensity : Density (ιA × ιB) → Density ιB)
        (traceRightDensity : Density (ιB × ιC) → Density ιB) :=
  rfl

/-- The overlap agreement carried by a datum. -/
example (d : Datum ιA ιB ιC) : traceLeftDensity d.sigma = traceRightDensity d.tau :=
  d.overlap

/-- The comparison is Amalgam's lift of the marginalization square, by definition. -/
example :
    (Anamnesis.compare : Density (ιA × ιB × ιC) → Datum ιA ιB ιC) =
      Function.Pullback.lift marginalAB marginalBC marginalB_eq :=
  compare_eq_lift

/-- A joint state compares to `d` exactly when both supplied marginals are the prescribed
ones. -/
example {ρ : Density (ιA × ιB × ιC)} {d : Datum ιA ιB ιC} :
    Anamnesis.compare ρ = d ↔ marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau :=
  compare_eq_iff

/-- The completion fiber is the joint states carrying both actual marginal equations. -/
example (d : Datum ιA ιB ιC) :
    Completion d ≃
      {ρ : Density (ιA × ιB × ιC) // marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau} :=
  completion_equiv d

/-- The identification leaves the underlying joint state alone. -/
example (d : Datum ιA ιB ιC) (ρ : Completion d) :
    (completion_equiv d ρ : Density (ιA × ιB × ιC)) = (ρ : Density (ιA × ιB × ιC)) :=
  completion_equiv_apply_coe d ρ

/-- The inverse identification leaves the underlying joint state alone. -/
example (d : Datum ιA ιB ιC)
    (ρ : {ρ : Density (ιA × ιB × ιC) // marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau}) :
    ((completion_equiv d).symm ρ : Density (ιA × ιB × ιC)) = (ρ : Density (ιA × ιB × ιC)) :=
  completion_equiv_symm_apply_coe d ρ

/-- Existence of a completion, pointwise. -/
example (d : Datum ιA ιB ιC) :
    Nonempty (Completion d) ↔ ∃ ρ, marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau :=
  nonempty_completion_iff d

/-- Uniqueness of completions where they exist, pointwise. -/
example (d : Datum ιA ιB ιC) :
    Subsingleton (Completion d) ↔
      ∀ ρ σ : Density (ιA × ιB × ιC),
        marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau →
          marginalAB σ = d.sigma ∧ marginalBC σ = d.tau → ρ = σ :=
  subsingleton_completion_iff d

/-- Unique existence of a completion, pointwise. -/
example (d : Datum ιA ιB ιC) :
    Nonempty (Unique (Completion d)) ↔
      ∃! ρ : Density (ιA × ιB × ιC), marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau :=
  nonempty_unique_completion_iff d

/-- Every datum is completed exactly when the comparison is surjective. -/
example :
    Function.Surjective (Anamnesis.compare : Density (ιA × ιB × ιC) → Datum ιA ιB ιC) ↔
      ∀ σ : Density (ιA × ιB), ∀ τ : Density (ιB × ιC),
        traceLeftDensity σ = traceRightDensity τ →
          ∃ ρ, marginalAB ρ = σ ∧ marginalBC ρ = τ :=
  surjective_compare_iff

/-- Completions are unique wherever they exist exactly when the comparison is injective. -/
example :
    Function.Injective (Anamnesis.compare : Density (ιA × ιB × ιC) → Datum ιA ιB ιC) ↔
      ∀ ρ σ : Density (ιA × ιB × ιC),
        marginalAB ρ = marginalAB σ → marginalBC ρ = marginalBC σ → ρ = σ :=
  injective_compare_iff

end Comparison

/-! ## Classical distributions, gluing, and conditional independence -/

section Classical

variable {ι m n : Type} [Fintype ι] [Fintype m] [Fintype n]

/-- A distribution is a nonnegative real-valued function summing to one. -/
example (p : Dist ι) : (∀ i, 0 ≤ p.val i) ∧ ∑ i, p.val i = 1 :=
  ⟨p.nonneg, p.sum_eq_one⟩

/-- The left classical marginal sums out the left factor, like `traceLeft`. -/
example (p : Dist (m × n)) (b : n) : p.marginLeft.val b = ∑ a, p.val (a, b) :=
  p.marginLeft_apply b

/-- The right classical marginal sums out the right factor, like `traceRight`. -/
example (p : Dist (m × n)) (a : m) : p.marginRight.val a = ∑ b, p.val (a, b) :=
  p.marginRight_apply a

/-- A zero-mass left marginal value forces every joint mass above it to vanish. -/
example (p : Dist (m × n)) {b : n} (hb : p.marginLeft.val b = 0) (a : m) : p.val (a, b) = 0 :=
  p.eq_zero_of_marginLeft_eq_zero hb a

/-- A zero-mass right marginal value forces every joint mass above it to vanish. -/
example (p : Dist (m × n)) {a : m} (ha : p.marginRight.val a = 0) (b : n) : p.val (a, b) = 0 :=
  p.eq_zero_of_marginRight_eq_zero ha b

variable {ιA ιB ιC : Type} [Fintype ιA] [Fintype ιB] [Fintype ιC]

/-- The classical commuting square. -/
example (p : Dist (ιA × ιB × ιC)) : p.marginAB.marginLeft = p.marginBC.marginRight :=
  Dist.marginB_eq p

/-- A zero-mass `B` value forces every joint mass above it to vanish. -/
example {p : Dist (ιA × ιB × ιC)} {b : ιB} (hb : p.marginB.val b = 0) (a : ιA) (c : ιC) :
    p.val (a, b, c) = 0 :=
  Dist.eq_zero_of_marginB_eq_zero hb a c

/-- The classical comparison is the lift of the classical marginalization square. -/
example :
    (classicalCompare : Dist (ιA × ιB × ιC) → ClassicalDatum ιA ιB ιC) =
      Function.Pullback.lift Dist.marginAB Dist.marginBC Dist.marginB_eq :=
  rfl

/-- The overlap agreement carried by a classical datum. -/
example (d : ClassicalDatum ιA ιB ιC) : d.pAB.marginLeft = d.pBC.marginRight :=
  d.overlap

/-- The gluing formula, with the zero-mass branch explicit. -/
example (d : ClassicalDatum ιA ιB ιC) (a : ιA) (b : ιB) (c : ιC) :
    (glue d).val (a, b, c) =
      if 0 < d.pAB.marginLeft.val b then
        d.pAB.val (a, b) * d.pBC.val (b, c) / d.pAB.marginLeft.val b
      else 0 :=
  glue_apply d a b c

/-- The same formula with the branch taken on vanishing rather than positive overlap mass. -/
example (d : ClassicalDatum ιA ιB ιC) (a : ιA) (b : ιB) (c : ιC) :
    (glue d).val (a, b, c) =
      if d.pAB.marginLeft.val b = 0 then 0
      else d.pAB.val (a, b) * d.pBC.val (b, c) / d.pAB.marginLeft.val b :=
  glue_apply' d a b c

/-- The gluing formula where the overlap has positive mass. -/
example {d : ClassicalDatum ιA ιB ιC} {b : ιB} (hb : 0 < d.pAB.marginLeft.val b) (a : ιA)
    (c : ιC) :
    (glue d).val (a, b, c) = d.pAB.val (a, b) * d.pBC.val (b, c) / d.pAB.marginLeft.val b :=
  glue_apply_of_pos hb a c

/-- The gluing vanishes at a zero-mass overlap value. -/
example {d : ClassicalDatum ιA ιB ιC} {b : ιB} (hb : d.pAB.marginLeft.val b = 0) (a : ιA)
    (c : ιC) : (glue d).val (a, b, c) = 0 :=
  glue_apply_of_eq_zero hb a c

/-- The gluing has the supplied `AB` observation. -/
example (d : ClassicalDatum ιA ιB ιC) : (glue d).marginAB = d.pAB :=
  glue_marginAB d

/-- The gluing has the supplied `BC` observation. -/
example (d : ClassicalDatum ιA ιB ιC) : (glue d).marginBC = d.pBC :=
  glue_marginBC d

/-- Gluing is a section of the classical comparison. -/
example (d : ClassicalDatum ιA ιB ιC) : classicalCompare (glue d) = d :=
  classicalCompare_glue d

/-- Conditional independence is stated through the actual marginals, in product form. -/
example (p : Dist (ιA × ιB × ιC)) :
    CondIndep p ↔
      ∀ a b c, p.val (a, b, c) * p.marginB.val b
        = p.marginAB.val (a, b) * p.marginBC.val (b, c) :=
  Iff.rfl

/-- The gluing is conditionally independent. -/
example (d : ClassicalDatum ιA ιB ιC) : CondIndep (glue d) :=
  glue_condIndep d

/-- A conditionally independent distribution is the gluing of its own observations. -/
example {p : Dist (ιA × ιB × ιC)} (hp : CondIndep p) : p = glue (classicalCompare p) :=
  glue_compare_of_condIndep hp

/-- Uniqueness among conditionally independent completions, including the zero-mass case. -/
example {p : Dist (ιA × ιB × ιC)} (hp : CondIndep p) (d : ClassicalDatum ιA ιB ιC)
    (h₁ : p.marginAB = d.pAB) (h₂ : p.marginBC = d.pBC) : p = glue d :=
  condIndep_unique hp d h₁ h₂

/-- The closing classical claim: exactly one conditionally independent completion. -/
example (d : ClassicalDatum ιA ιB ιC) :
    ∃! p : Dist (ιA × ιB × ιC), classicalCompare p = d ∧ CondIndep p :=
  existsUnique_condIndep_completion d

/-- The classical comparison is surjective. Injectivity is not claimed. -/
example : Function.Surjective (classicalCompare (ιA := ιA) (ιB := ιB) (ιC := ιC)) :=
  classical_compare_surjective

/-- The classical completion fiber is the joint distributions with both prescribed
marginals. -/
example (d : ClassicalDatum ιA ιB ιC) :
    ClassicalCompletion d ≃
      {p : Dist (ιA × ιB × ιC) // p.marginAB = d.pAB ∧ p.marginBC = d.pBC} :=
  classicalCompletionEquiv d

/-- Every classical datum has a completion. -/
example (d : ClassicalDatum ιA ιB ιC) : Nonempty (ClassicalCompletion d) :=
  nonempty_classicalCompletion d

/-- Conditionally independent completions of a classical datum are unique. -/
example (d : ClassicalDatum ιA ιB ιC) :
    Subsingleton {p : ClassicalCompletion d // CondIndep p.1} :=
  subsingleton_condIndep_classicalCompletion d

end Classical

/-! ## Diagonal observations -/

section Diagonal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The diagonal embedding places the distribution's values on the diagonal of the standard
basis. -/
example (p : Dist ι) (i j : ι) :
    (diagonalEmbed p).val i j = if i = j then (p.val i : ℂ) else 0 :=
  diagonalEmbed_val_apply p i j

/-- The diagonal embedding is injective. -/
example : Function.Injective (diagonalEmbed (ι := ι)) :=
  diagonalEmbed_injective

/-- Two distributions embed as the same state exactly when they are equal. -/
example {p q : Dist ι} : diagonalEmbed p = diagonalEmbed q ↔ p = q :=
  diagonalEmbed_inj

/-- Distinct distributions embed as distinct states, in the form the controls use. -/
example {p q : Dist ι} : diagonalEmbed p ≠ diagonalEmbed q ↔ p ≠ q :=
  diagonalEmbed_ne_iff

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Summing out the left factor commutes with the diagonal embedding. -/
example (p : Dist (m × n)) :
    traceLeftDensity (diagonalEmbed p) = diagonalEmbed p.marginLeft :=
  traceLeftDensity_diagonalEmbed p

/-- Summing out the right factor commutes with the diagonal embedding. -/
example (p : Dist (m × n)) :
    traceRightDensity (diagonalEmbed p) = diagonalEmbed p.marginRight :=
  traceRightDensity_diagonalEmbed p

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The `AB` observation of a diagonal state is the embedded classical `AB` marginal. -/
example (p : Dist (ιA × ιB × ιC)) :
    marginalAB (diagonalEmbed p) = diagonalEmbed p.marginAB :=
  marginalAB_diagonalEmbed p

/-- The `BC` observation of a diagonal state is the embedded classical `BC` marginal. -/
example (p : Dist (ιA × ιB × ιC)) :
    marginalBC (diagonalEmbed p) = diagonalEmbed p.marginBC :=
  marginalBC_diagonalEmbed p

/-- The overlap observation of a diagonal state is the embedded classical `B` marginal. -/
example (p : Dist (ιA × ιB × ιC)) :
    marginalB (diagonalEmbed p) = diagonalEmbed p.marginB :=
  marginalB_diagonalEmbed p

/-- Distinct classical data embed as distinct quantum data. -/
example : Function.Injective (diagonalDatum (ιA := ιA) (ιB := ιB) (ιC := ιC)) :=
  diagonalDatum_injective

/-- The comparison square commutes. -/
example (p : Dist (ιA × ιB × ιC)) :
    Anamnesis.compare (diagonalEmbed p) = diagonalDatum (classicalCompare p) :=
  compare_diagonalEmbed p

/-- Marginal agreement transports both ways. -/
example {p q : Dist (ιA × ιB × ιC)} :
    Anamnesis.compare (diagonalEmbed p) = Anamnesis.compare (diagonalEmbed q) ↔
      classicalCompare p = classicalCompare q :=
  compare_diagonalEmbed_eq_iff

/-- A classical completion gives a completion of the embedded datum. -/
example {p : Dist (ιA × ιB × ιC)} {d : ClassicalDatum ιA ιB ιC} (h : classicalCompare p = d) :
    Completion (diagonalDatum d) :=
  completion_of_classical h

/-- Its underlying joint state is the diagonal state of the classical completion. -/
example {p : Dist (ιA × ιB × ιC)} {d : ClassicalDatum ιA ιB ιC} (h : classicalCompare p = d) :
    (completion_of_classical h : Density (ιA × ιB × ιC)) = diagonalEmbed p :=
  completion_of_classical_coe h

/-- Every embedded classical datum has a completion. -/
example (d : ClassicalDatum ιA ιB ιC) : Nonempty (Completion (diagonalDatum d)) :=
  nonempty_completion_diagonalDatum d

end Diagonal

/-! ## The fair-bit control -/

section FairBits

/-- The two controls have the same `AB` observation. -/
example : Models.indep.marginAB = Models.corr.marginAB :=
  Models.marginAB_indep_eq_corr

/-- The two controls have the same `BC` observation. -/
example : Models.indep.marginBC = Models.corr.marginBC :=
  Models.marginBC_indep_eq_corr

/-- The two controls supply the same classical datum. -/
example : classicalCompare Models.indep = classicalCompare Models.corr :=
  Models.classicalCompare_indep_eq_corr

/-- The two controls are distinct distributions. -/
example : Models.indep ≠ Models.corr :=
  Models.indep_ne_corr

/-- The constant value of `B` sits inside a two-element index, so the zero-mass branch is
exercised. -/
example : Models.indep.marginB.val true = 0 :=
  Models.marginB_indep_true

/-- All of the `B` mass of the independent control is at `false`. -/
example : Models.indep.marginB.val false = 1 :=
  Models.marginB_indep_false

/-- The `B` marginal of the correlated control vanishes at `true` as well. -/
example : Models.corr.marginB.val true = 0 :=
  Models.marginB_corr_true

/-- The independent control is conditionally independent. -/
example : CondIndep Models.indep :=
  Models.condIndep_indep

/-- The correlated control is not conditionally independent. -/
example : ¬CondIndep Models.corr :=
  Models.not_condIndep_corr

/-- The independent control is the gluing of the shared datum. -/
example : glue (classicalCompare Models.indep) = Models.indep :=
  Models.glue_compare_indep

/-- The classical comparison is not injective. -/
example : ¬Function.Injective (classicalCompare (ιA := Bool) (ιB := Bool) (ιC := Bool)) :=
  Models.not_injective_classicalCompare

/-- The two diagonal controls supply the same quantum observation datum. -/
example :
    Anamnesis.compare (diagonalEmbed Models.indep) =
      Anamnesis.compare (diagonalEmbed Models.corr) :=
  Models.compare_diagonal_indep_eq_corr

/-- The two diagonal controls are distinct joint states. -/
example : diagonalEmbed Models.indep ≠ diagonalEmbed Models.corr :=
  Models.diagonalEmbed_indep_ne_corr

/-- The quantum comparison is not injective. -/
example : ¬Function.Injective (Anamnesis.compare (ιA := Bool) (ιB := Bool) (ιC := Bool)) :=
  Models.not_injective_compare

/-- The shared quantum datum is the diagonal embedding of the shared classical datum. -/
example : Models.fairDatum = diagonalDatum (classicalCompare Models.indep) :=
  Models.fairDatum_eq

/-- The shared datum has a completion. -/
example : Nonempty (Completion Models.fairDatum) :=
  Models.nonempty_completion_fairDatum

/-- The two completions of the shared datum are distinct elements of its fiber. -/
example : Models.indepCompletion ≠ Models.corrCompletion :=
  Models.indepCompletion_ne_corrCompletion

/-- They stay distinct under the fiber identification. -/
example :
    completion_equiv Models.fairDatum Models.indepCompletion ≠
      completion_equiv Models.fairDatum Models.corrCompletion :=
  Models.completion_equiv_indepCompletion_ne

/-- The completion fiber of the shared datum has at least two elements. -/
example : ¬Subsingleton (Completion Models.fairDatum) :=
  Models.not_subsingleton_completion_fairDatum

end FairBits

/-! ## Amalgam fibers -/

section Fiber

variable {X : Type uX} {Y : Type uY}

/-- A fiber is nonempty exactly over a reached value. -/
example (f : X → Y) (y : Y) : Nonempty {x // f x = y} ↔ y ∈ Set.range f :=
  Function.nonempty_fiber_iff_mem_range f y

end Fiber

/-! ## Amalgam comparison -/

section AmalgamComparison

variable {L : Type uL} {R : Type uR} {B : Type uB} {p : L → B} {q : R → B}

/-- The two local views of a compatible pair agree on the overlap. -/
example (c : p.Pullback q) : p c.fst = q c.snd :=
  Function.Pullback.comm c

end AmalgamComparison

end Anamnesis.Status
