import Amalgam.Core.Comparison
import Amalgam.Core.Fiber
import Anamnesis.Channel
import Anamnesis.Channel.CStarBridge
import Anamnesis.Classical
import Anamnesis.Comparison
import Anamnesis.Diagonal
import Anamnesis.Extension
import Anamnesis.Marginal
import Anamnesis.Models.Bell
import Anamnesis.Models.FairBits
import Anamnesis.Models.FairBitsRecovery
import Anamnesis.Pure
import Anamnesis.Quantum.Matrix
import Anamnesis.Recovery
import Anamnesis.State
import Anamnesis.Support
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Matrix.Diagonal
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Set.Prod
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Logic.Equiv.Prod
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

/-! ## Square roots -/

section SquareRoots

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The square root of any matrix is positive semidefinite. -/
example (A : Matrix ι ι ℂ) : (sqrt A).PosSemidef :=
  sqrt_posSemidef A

/-- The square root of any matrix is Hermitian. -/
example (A : Matrix ι ι ℂ) : (sqrt A).IsHermitian :=
  sqrt_isHermitian A

/-- The defining equation of the square root on the positive cone. -/
example {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : sqrt A * sqrt A = A :=
  sqrt_mul_self hA

/-- Uniqueness of the positive semidefinite square root. -/
example {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    sqrt A = B ↔ B * B = A :=
  sqrt_eq_iff hA hB

/-- The singular extreme: no invertibility is assumed anywhere. -/
example : sqrt (0 : Matrix ι ι ℂ) = 0 :=
  sqrt_zero

/-- The square root is the continuous functional calculus of `Real.sqrt`. -/
example {A : Matrix ι ι ℂ} (hA : A.PosSemidef) : sqrt A = cfc Real.sqrt A :=
  sqrt_eq_cfc hA

/-- The square root of a nonnegative real diagonal matrix is diagonal, entrywise. -/
example {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    sqrt (Matrix.diagonal fun i => ((v i : ℝ) : ℂ))
      = Matrix.diagonal fun i => ((Real.sqrt (v i) : ℝ) : ℂ) :=
  sqrt_diagonal hv

/-- The square root commutes with reindexing along an equivalence. -/
example {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (e : κ ≃ ι) :
    sqrt (A.submatrix e e) = (sqrt A).submatrix e e :=
  sqrt_submatrix_equiv hA e

/-- The square root of a Kronecker product splits. -/
example {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    sqrt (A ⊗ₖ B) = sqrt A ⊗ₖ sqrt B :=
  sqrt_kronecker hA hB

end SquareRoots

/-! ## The support projection and the pseudo-inverse square root -/

section Support

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The support projection is the continuous functional calculus of the indicator of the
nonzero reals. -/
example {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    supportProj hA = cfc (fun x : ℝ => if x = 0 then 0 else 1) A :=
  supportProj_def hA

/-- The pseudo-inverse square root is the continuous functional calculus of the inverse square
root on the positive part of the spectrum and `0` elsewhere. -/
example {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    invSqrt hA = cfc (fun x : ℝ => if 0 < x then (Real.sqrt x)⁻¹ else 0) A :=
  invSqrt_def hA

/-- The support projection is Hermitian. -/
example {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (supportProj hA).IsHermitian :=
  supportProj_isHermitian hA

/-- The pseudo-inverse square root is Hermitian. -/
example {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (invSqrt hA).IsHermitian :=
  invSqrt_isHermitian hA

/-- The support projection is positive semidefinite. -/
example {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : (supportProj hA).PosSemidef :=
  supportProj_posSemidef hA

/-- The support projection is idempotent. -/
example {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    supportProj hA * supportProj hA = supportProj hA :=
  supportProj_mul_self hA

/-- The support projection acts as an identity on the matrix. -/
example {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : supportProj hA * A = A :=
  supportProj_mul hA

/-- The same on the other side. -/
example {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : A * supportProj hA = A :=
  mul_supportProj hA

/-- The pseudo-inverse square root inverts the matrix exactly on its support. -/
example {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    invSqrt hA.isHermitian * A * invSqrt hA.isHermitian = supportProj hA.isHermitian :=
  invSqrt_mul_self_mul_invSqrt hA

/-- The square root and the pseudo-inverse square root multiply to the support projection. -/
example {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    sqrt A * invSqrt hA.isHermitian = supportProj hA.isHermitian :=
  sqrt_mul_invSqrt hA

/-- The support projection also acts as an identity on the square root. -/
example {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    supportProj hA.isHermitian * sqrt A = sqrt A :=
  supportProj_mul_sqrt hA

/-- The same on the other side. -/
example {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    sqrt A * supportProj hA.isHermitian = sqrt A :=
  sqrt_mul_supportProj hA

/-- The zero matrix is covered by the same lemmas as every other singular matrix. -/
example : supportProj (Matrix.isHermitian_zero (n := ι) (α := ℂ)) = 0 :=
  supportProj_zero

/-- The pseudo-inverse square root of the zero matrix is zero, not undefined. -/
example : invSqrt (Matrix.isHermitian_zero (n := ι) (α := ℂ)) = 0 :=
  invSqrt_zero

/-- The support projection of a real diagonal matrix is the diagonal indicator of its nonzero
entries, which covers the nonzero singular matrices. -/
example (v : ι → ℝ) :
    supportProj (isHermitian_diagonal_ofReal v)
      = Matrix.diagonal fun i => ((if v i = 0 then (0 : ℝ) else 1 : ℝ) : ℂ) :=
  supportProj_diagonal v

/-- The pseudo-inverse square root of a nonnegative real diagonal matrix is diagonal,
entrywise, and vanishes on the kernel. -/
example {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    invSqrt (isHermitian_diagonal_ofReal v)
      = Matrix.diagonal fun i => ((if 0 < v i then (Real.sqrt (v i))⁻¹ else 0 : ℝ) : ℂ) :=
  invSqrt_diagonal hv

end Support

/-! ## Support containments forced by the marginal equations -/

section Containment

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- A Hermitian idempotent whose trace pairing with a positive semidefinite matrix returns the
whole trace compresses that matrix to itself. No invertibility is used. -/
example {M Q : Matrix n n ℂ} (hM : M.PosSemidef) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (h : (Q * M).trace = M.trace) : Q * M * Q = M :=
  posSemidef_eq_conj_of_trace hM hQ hQQ h

/-- A state is supported under the support projection of its left marginal. -/
example {M : Matrix (m × n) (m × n) ℂ} (hM : M.PosSemidef) {γ : Matrix n n ℂ}
    (hγ : γ.IsHermitian) (h : traceLeft M = γ) :
    ((1 : Matrix m m ℂ) ⊗ₖ supportProj hγ) * M * ((1 : Matrix m m ℂ) ⊗ₖ supportProj hγ) = M :=
  supportProj_containment_left hM hγ h

/-- Its square root is supported there too. -/
example {M : Matrix (m × n) (m × n) ℂ} (hM : M.PosSemidef) {γ : Matrix n n ℂ}
    (hγ : γ.IsHermitian) (h : traceLeft M = γ) :
    ((1 : Matrix m m ℂ) ⊗ₖ supportProj hγ) * sqrt M * ((1 : Matrix m m ℂ) ⊗ₖ supportProj hγ)
      = sqrt M :=
  sqrt_containment_left hM hγ h

/-- A state is supported under the support projection of its right marginal. -/
example {M : Matrix (m × n) (m × n) ℂ} (hM : M.PosSemidef) {γ : Matrix m m ℂ}
    (hγ : γ.IsHermitian) (h : traceRight M = γ) :
    (supportProj hγ ⊗ₖ (1 : Matrix n n ℂ)) * M * (supportProj hγ ⊗ₖ (1 : Matrix n n ℂ)) = M :=
  supportProj_containment_right hM hγ h

/-- Its square root is supported there too. -/
example {M : Matrix (m × n) (m × n) ℂ} (hM : M.PosSemidef) {γ : Matrix m m ℂ}
    (hγ : γ.IsHermitian) (h : traceRight M = γ) :
    (supportProj hγ ⊗ₖ (1 : Matrix n n ℂ)) * sqrt M * (supportProj hγ ⊗ₖ (1 : Matrix n n ℂ))
      = sqrt M :=
  sqrt_containment_right hM hγ h

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The overlap state of a datum, computed through the supplied `BC` observation. -/
example (d : Datum ιA ιB ιC) : gamma d = traceRight d.tau.val :=
  gamma_eq_traceRight_tau d

/-- Overlap agreement says the same matrix is the `B` marginal of the supplied `AB`
observation. -/
example (d : Datum ιA ιB ιC) : gamma d = traceLeft d.sigma.val :=
  gamma_eq_traceLeft_sigma d

/-- The overlap state is a lawful state: positive semidefinite of unit trace. -/
example (d : Datum ιA ιB ιC) : (gamma d).PosSemidef ∧ (gamma d).trace = 1 :=
  ⟨gamma_posSemidef d, gamma_trace d⟩

/-- The pseudo-inverse square root inverts the overlap state exactly on its support. -/
example (d : Datum ιA ιB ιC) :
    invSqrt (gammaIsHermitian d) * gamma d * invSqrt (gammaIsHermitian d)
      = supportProj (gammaIsHermitian d) :=
  invSqrt_gamma_invSqrt d

/-- The supplied `AB` observation is supported under the overlap support projection. -/
example (d : Datum ιA ιB ιC) :
    ((1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d)) * d.sigma.val
        * ((1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d)) = d.sigma.val :=
  sigma_support d

/-- The supplied `BC` observation is supported under the overlap support projection. -/
example (d : Datum ιA ιB ιC) :
    (supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)) * d.tau.val
        * (supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)) = d.tau.val :=
  tau_support d

/-- The square root of the supplied `AB` observation is supported there too. -/
example (d : Datum ιA ιB ιC) :
    ((1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d)) * sqrt d.sigma.val
        * ((1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d)) = sqrt d.sigma.val :=
  sqrt_sigma_support d

/-- The square root of the supplied `BC` observation is supported there too. -/
example (d : Datum ιA ιB ιC) :
    (supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)) * sqrt d.tau.val
        * (supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)) = sqrt d.tau.val :=
  sqrt_tau_support d

end Containment

/-! ## Identity extensions -/

section Extensions

variable {ιA ιB ιC : Type}

/-- Extending an operator on `B ⊗ C` is tensoring with the identity on `A`, with no
reindexing. -/
example [DecidableEq ιA] (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    extA (ιA := ιA) Y = (1 : Matrix ιA ιA ℂ) ⊗ₖ Y :=
  rfl

/-- Extending an operator on `B` tensors with identities on both sides. -/
example [DecidableEq ιA] [DecidableEq ιC] (X : Matrix ιB ιB ℂ) :
    extB (ιA := ιA) (ιC := ιC) X = (1 : Matrix ιA ιA ℂ) ⊗ₖ (X ⊗ₖ (1 : Matrix ιC ιC ℂ)) :=
  rfl

/-- Extending an operator on `A ⊗ B` carries the associator, in the direction of `traceC`. -/
example [DecidableEq ιC] (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    extC (ιC := ιC) X = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
      (X ⊗ₖ (1 : Matrix ιC ιC ℂ)) :=
  rfl

/-- Each extension is unital. -/
example [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ιC] :
    extA (ιA := ιA) (1 : Matrix (ιB × ιC) (ιB × ιC) ℂ) = 1 ∧
      extB (ιA := ιA) (ιC := ιC) (1 : Matrix ιB ιB ℂ) = 1 ∧
      extC (ιC := ιC) (1 : Matrix (ιA × ιB) (ιA × ιB) ℂ) = 1 :=
  ⟨extA_one, extB_one, extC_one⟩

/-- `extA` is multiplicative. -/
example [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [Fintype ιC]
    (Y Y' : Matrix (ιB × ιC) (ιB × ιC) ℂ) : extA (ιA := ιA) (Y * Y') = extA Y * extA Y' :=
  extA_mul Y Y'

/-- `extB` is multiplicative. -/
example [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [Fintype ιC] [DecidableEq ιC]
    (X X' : Matrix ιB ιB ℂ) : extB (ιA := ιA) (ιC := ιC) (X * X') = extB X * extB X' :=
  extB_mul X X'

/-- `extC` is multiplicative. -/
example [Fintype ιA] [Fintype ιB] [Fintype ιC] [DecidableEq ιC]
    (X X' : Matrix (ιA × ιB) (ιA × ιB) ℂ) : extC (ιC := ιC) (X * X') = extC X * extC X' :=
  extC_mul X X'

/-- Each extension preserves the conjugate transpose. -/
example [DecidableEq ιA] [DecidableEq ιC] (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ)
    (X : Matrix ιB ιB ℂ) (Z : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    extA (ιA := ιA) Yᴴ = (extA Y)ᴴ ∧ extB (ιA := ιA) (ιC := ιC) Xᴴ = (extB X)ᴴ ∧
      extC (ιC := ιC) Zᴴ = (extC Z)ᴴ :=
  ⟨extA_conjTranspose Y, extB_conjTranspose X, extC_conjTranspose Z⟩

/-- The `B` extension is the `A` extension of an identity-extended operator. -/
example [DecidableEq ιA] [DecidableEq ιC] (X : Matrix ιB ιB ℂ) :
    extB (ιA := ιA) (ιC := ιC) X = extA (X ⊗ₖ (1 : Matrix ιC ιC ℂ)) :=
  extB_eq_extA X

/-- It is equally the `C` extension of an identity-extended operator. -/
example [DecidableEq ιA] [DecidableEq ιC] (X : Matrix ιB ιB ℂ) :
    extB (ιA := ιA) (ιC := ιC) X = extC ((1 : Matrix ιA ιA ℂ) ⊗ₖ X) :=
  extB_eq_extC X

/-- Discarding `A` pulls an `A` extension straight out of the product. -/
example [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [Fintype ιC]
    (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ)
    (Y' : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    traceA (extA Y * M * extA Y') = Y * traceA M * Y' :=
  traceA_extA_mul_mul_extA Y M Y'

/-- Discarding `C` pulls a `C` extension straight out of the product. -/
example [Fintype ιA] [Fintype ιB] [Fintype ιC] [DecidableEq ιC]
    (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ)
    (X' : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceC (extC X * M * extC X') = X * traceC M * X' :=
  traceC_extC_mul_mul_extC X M X'

/-- Discarding `A` from a `C` extension leaves an identity-extended left marginal. -/
example [Fintype ιA] [DecidableEq ιC] (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    traceA (extC (ιC := ιC) X) = traceLeft X ⊗ₖ (1 : Matrix ιC ιC ℂ) :=
  traceA_extC X

/-- Discarding `C` from an `A` extension leaves an identity-extended right marginal. -/
example [DecidableEq ιA] [Fintype ιC] (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    traceC (extA (ιA := ιA) Y) = (1 : Matrix ιA ιA ℂ) ⊗ₖ traceRight Y :=
  traceC_extA Y

/-- The trace pairing of an `A` extension is the pairing against the `A` marginal. -/
example [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [Fintype ιC]
    (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    (extA Y * M).trace = (Y * traceA M).trace :=
  trace_extA_mul Y M

/-- The trace pairing of a `C` extension is the pairing against the `C` marginal. -/
example [Fintype ιA] [Fintype ιB] [Fintype ιC] [DecidableEq ιC]
    (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    (extC X * M).trace = (X * traceC M).trace :=
  trace_extC_mul X M

end Extensions

/-! ## Complete positivity and channels -/

section Channels

variable {ιB ιD ιF : Type} [Fintype ιB] [DecidableEq ιB] [Fintype ιD] [DecidableEq ιD]
  [Fintype ιF] [DecidableEq ιF]
variable {ιE : Type} [Fintype ιE] [DecidableEq ιE]

/-- Ampliation applies the map entrywise to the ancilla blocks: this is `id_E ⊗ Φ`. -/
example (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) (M : Matrix (ιE × ιB) (ιE × ιB) ℂ)
    (e e' : ιE) (d d' : ιD) :
    ampliate ιE Φ M (e, d) (e', d') = Φ (Matrix.of fun b b' => M (e, b) (e', b')) d d' :=
  ampliate_apply ιE Φ M e e' d d'

/-- Complete positivity is positivity after tensoring with the identity on every finite
ancilla `Fin k`. -/
example (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) :
    IsCompletelyPositive Φ ↔
      ∀ (k : ℕ) (M : Matrix (Fin k × ιB) (Fin k × ιB) ℂ),
        M.PosSemidef → (ampliate (Fin k) Φ M).PosSemidef :=
  Iff.rfl

/-- Positivity survives ampliation by an arbitrary finite ancilla, not only by `Fin k`. -/
example {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ} (h : IsCompletelyPositive Φ)
    {M : Matrix (ιE × ιB) (ιE × ιB) ℂ} (hM : M.PosSemidef) :
    (ampliate ιE Φ M).PosSemidef :=
  h.ampliate_posSemidef ιE hM

/-- A completely positive map is positive. -/
example {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ} (h : IsCompletelyPositive Φ)
    {X : Matrix ιB ιB ℂ} (hX : X.PosSemidef) : (Φ X).PosSemidef :=
  h.posSemidef hX

/-- Complete positivity is closed under composition. -/
example {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ} {Ψ : Matrix ιD ιD ℂ →ₗ[ℂ] Matrix ιF ιF ℂ}
    (hΨ : IsCompletelyPositive Ψ) (hΦ : IsCompletelyPositive Φ) :
    IsCompletelyPositive (Ψ ∘ₗ Φ) :=
  hΨ.comp hΦ

/-- Complete positivity is closed under addition. -/
example {Φ Ψ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ} (hΦ : IsCompletelyPositive Φ)
    (hΨ : IsCompletelyPositive Ψ) : IsCompletelyPositive (Φ + Ψ) :=
  hΦ.add hΨ

/-- A channel is completely positive. -/
example {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ} (h : IsChannel Φ) : IsCompletelyPositive Φ :=
  h.cp

/-- A channel preserves the trace on every input matrix, not only on states. -/
example {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ} (h : IsChannel Φ) (M : Matrix ιB ιB ℂ) :
    (Φ M).trace = M.trace :=
  h.tp M

/-- A channel maps states to states at matrix level. -/
example {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ} (h : IsChannel Φ) {X : Matrix ιB ιB ℂ}
    (hX : X.PosSemidef) : (Φ X).PosSemidef :=
  h.posSemidef hX

/-- Channels compose. -/
example {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ} {Ψ : Matrix ιD ιD ℂ →ₗ[ℂ] Matrix ιF ιF ℂ}
    (hΨ : IsChannel Ψ) (hΦ : IsChannel Φ) : IsChannel (Ψ ∘ₗ Φ) :=
  hΨ.comp hΦ

/-- The Kraus criterion: a finite sum of conjugations is completely positive. -/
example {κ : Type} [Fintype κ] (K : κ → Matrix ιD ιB ℂ)
    (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) (h : ∀ X, Φ X = ∑ i, K i * X * (K i)ᴴ) :
    IsCompletelyPositive Φ :=
  isCompletelyPositive_of_kraus K Φ h

/-- Conjugation acts as `X ↦ K X Kᴴ`. -/
example (K : Matrix ιD ιB ℂ) (X : Matrix ιB ιB ℂ) : conjMap K X = K * X * Kᴴ :=
  conjMap_apply K X

/-- Conjugation is completely positive. -/
example (K : Matrix ιD ιB ℂ) : IsCompletelyPositive (conjMap K) :=
  isCompletelyPositive_conjMap K

/-- The ampliation of a conjugation is conjugation by the ampliated matrix. -/
example (K : Matrix ιD ιB ℂ) (M : Matrix (ιE × ιB) (ιE × ιB) ℂ) :
    ampliate ιE (conjMap K) M
      = ((1 : Matrix ιE ιE ℂ) ⊗ₖ K) * M * ((1 : Matrix ιE ιE ℂ) ⊗ₖ K)ᴴ :=
  ampliate_conjMap K M

/-- Identity extension acts as `X ↦ X ⊗ I_C`. -/
example {ιC : Type} [Fintype ιC] [DecidableEq ιC] (X : Matrix ιB ιB ℂ) :
    kroneckerOneMap ιC X = X ⊗ₖ (1 : Matrix ιC ιC ℂ) :=
  kroneckerOneMap_apply X

/-- Identity extension is completely positive. -/
example {ιC : Type} [Fintype ιC] [DecidableEq ιC] :
    IsCompletelyPositive (kroneckerOneMap (ιB := ιB) ιC) :=
  isCompletelyPositive_kroneckerOneMap

/-- Its ampliation is identity extension after reassociating the index. -/
example {ιC : Type} [Fintype ιC] [DecidableEq ιC] (M : Matrix (ιE × ιB) (ιE × ιB) ℂ) :
    ampliate ιE (kroneckerOneMap ιC) M
      = Matrix.reindex (Equiv.prodAssoc ιE ιB ιC) (Equiv.prodAssoc ιE ιB ιC)
          (M ⊗ₖ (1 : Matrix ιC ιC ℂ)) :=
  ampliate_kroneckerOneMap M

/-- The trace supplement acts as `X ↦ Tr (Q X) • τ`. -/
example (Q : Matrix ιB ιB ℂ) (τ : Matrix ιD ιD ℂ) (X : Matrix ιB ιB ℂ) :
    traceSupplement Q τ X = (Q * X).trace • τ :=
  traceSupplement_apply Q τ X

/-- The trace supplement is completely positive when both matrices are positive
semidefinite. -/
example {Q : Matrix ιB ιB ℂ} {τ : Matrix ιD ιD ℂ} (hQ : Q.PosSemidef) (hτ : τ.PosSemidef) :
    IsCompletelyPositive (traceSupplement Q τ) :=
  isCompletelyPositive_traceSupplement hQ hτ

/-- Its ampliation, in closed form. -/
example (Q : Matrix ιB ιB ℂ) (τ : Matrix ιD ιD ℂ) (M : Matrix (ιE × ιB) (ιE × ιB) ℂ) :
    ampliate ιE (traceSupplement Q τ) M
      = traceRight (((1 : Matrix ιE ιE ℂ) ⊗ₖ Q) * M) ⊗ₖ τ :=
  ampliate_traceSupplement Q τ M

/-- Its trace. -/
example (Q : Matrix ιB ιB ℂ) (τ : Matrix ιD ιD ℂ) (X : Matrix ιB ιB ℂ) :
    (traceSupplement Q τ X).trace = (Q * X).trace * τ.trace :=
  trace_traceSupplement Q τ X

end Channels

section CStarBridge

open scoped CStarAlgebra MatrixOrder Matrix.Norms.L2Operator

variable {ιB ιD : Type} [Fintype ιB] [DecidableEq ιB] [Fintype ιD] [DecidableEq ιD]

/-- The positivity bridge mathlib does not supply: the abstract C\*-order of a matrix over a
matrix algebra is positive semidefiniteness of the flattened matrix. -/
example (I J : Type) [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : CStarMatrix I I (Matrix J J ℂ)) :
    0 ≤ M ↔ (cstarMatrixStarAlgEquiv I J M).PosSemidef :=
  cstarMatrix_nonneg_iff_posSemidef I J M

/-- A completely positive map in the finite matrix sense is a term of mathlib's
`CompletelyPositiveMap` type. -/
noncomputable example {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ} (h : IsCompletelyPositive Φ) :
    Matrix ιB ιB ℂ →CP Matrix ιD ιD ℂ :=
  h.toCompletelyPositiveMap

/-- The bridge keeps the underlying function. -/
example {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ} (h : IsCompletelyPositive Φ)
    (X : Matrix ιB ιB ℂ) : h.toCompletelyPositiveMap X = Φ X :=
  IsCompletelyPositive.toCompletelyPositiveMap_apply h X

end CStarBridge

/-! ## The recovery operation -/

section Recovery

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The recovery operator, with the identity extensions written out in the proposal's factor
order. -/
example (d : Datum ιA ιB ιC) :
    Theta d = extA (sqrt d.tau.val) * extB (invSqrt (gammaIsHermitian d))
      * extC (sqrt d.sigma.val) :=
  rfl

/-- The reconstructed state has underlying matrix `Θ_d Θ_d^*`. -/
example (d : Datum ιA ιB ιC) : (recover d).val = Theta d * (Theta d)ᴴ :=
  recover_val d

/-- It is positive semidefinite, unconditionally. -/
example (d : Datum ιA ιB ιC) : (recover d).val.PosSemidef :=
  recover_posSemidef d

/-- It has unit trace, unconditionally. -/
example (d : Datum ιA ιB ιC) : (recover d).val.trace = 1 :=
  recover_trace d

/-- Its `BC` observation is the supplied one, for every overlap-agreeing datum. -/
example (d : Datum ιA ιB ιC) : marginalBC (recover d) = d.tau :=
  marginalBC_recover d

/-- The mirrored unconditional law on the other order of the product. -/
example (d : Datum ιA ιB ιC) : traceC ((Theta d)ᴴ * Theta d) = d.sigma.val :=
  traceC_conjTranspose_mul_Theta d

/-- The support-defined Petz expression `R_d^0`. -/
example (d : Datum ιA ιB ιC) (X : Matrix ιB ιB ℂ) :
    petzCandidate d X = sqrt d.tau.val
      * ((invSqrt (gammaIsHermitian d) * X * invSqrt (gammaIsHermitian d))
          ⊗ₖ (1 : Matrix ιC ιC ℂ))
      * sqrt d.tau.val :=
  petzCandidate_apply d X

/-- The full-channel extension `R_d`. -/
example (d : Datum ιA ιB ιC) (X : Matrix ιB ιB ℂ) :
    petzChannel d X = petzCandidate d X
      + (((1 : Matrix ιB ιB ℂ) - supportProj (gammaIsHermitian d)) * X).trace • d.tau.val :=
  petzChannel_apply d X

/-- The candidate is completely positive. -/
example (d : Datum ιA ιB ιC) : IsCompletelyPositive (petzCandidate d) :=
  petzCandidate_isCompletelyPositive d

/-- On the whole input algebra the candidate has trace `Tr (P_B X)`, not `Tr X`. -/
example (d : Datum ιA ιB ιC) (X : Matrix ιB ιB ℂ) :
    (petzCandidate d X).trace = (supportProj (gammaIsHermitian d) * X).trace :=
  trace_petzCandidate d X

/-- The extension is completely positive and trace preserving on the whole algebra. -/
example (d : Datum ιA ιB ιC) : IsChannel (petzChannel d) :=
  petzChannel_isChannel d

/-- On inputs supported under `P_B` the supplement vanishes and the two maps agree. -/
example (d : Datum ιA ιB ιC) {X : Matrix ιB ιB ℂ}
    (hX : supportProj (gammaIsHermitian d) * X * supportProj (gammaIsHermitian d) = X) :
    petzChannel d X = petzCandidate d X :=
  petzChannel_eq_candidate_of_support d hX

/-- The candidate is calibrated from the supplied datum. -/
example (d : Datum ιA ιB ιC) : petzCandidate d (gamma d) = d.tau.val :=
  petzCandidate_gamma d

/-- So is the channel: it sends the overlap state to the supplied `τ_BC`. -/
example (d : Datum ιA ιB ιC) : petzChannel d (gamma d) = d.tau.val :=
  petzChannel_gamma d

/-- Applying the candidate to the supplied `AB` state returns the reconstruction. -/
example (d : Datum ιA ιB ιC) : ampliate ιA (petzCandidate d) d.sigma.val = (recover d).val :=
  ampliate_petzCandidate_sigma d

/-- The supplement contributes nothing on `σ_AB`, which is supported under `I_A ⊗ P_B`. -/
example (d : Datum ιA ιB ιC) :
    ampliate ιA (petzChannel d) d.sigma.val = ampliate ιA (petzCandidate d) d.sigma.val :=
  ampliate_petzChannel_sigma d

/-- The reconstruction is the channel applied to the supplied `AB` state, through both the
support formula and the full extension. -/
example (d : Datum ιA ιB ιC) :
    ampliate ιA (petzChannel d) d.sigma.val = ampliate ιA (petzCandidate d) d.sigma.val ∧
      ampliate ιA (petzChannel d) d.sigma.val = (recover d).val :=
  recover_eq_channel_apply d

end Recovery

/-! ## The singular-support boundary certificate -/

section SupplementControl

/-- The overlap state of the fair-bit datum is `diag (1, 0)`: the value `true` carries no
mass. -/
example :
    gamma Models.fairDatum = Matrix.diagonal (fun b : Bool => if b then (0 : ℂ) else 1) :=
  Models.gamma_fairDatum

/-- Its support projection is a proper subprojection of the identity. -/
example :
    supportProj (gammaIsHermitian Models.fairDatum)
      = Matrix.diagonal (fun b : Bool => if b then (0 : ℂ) else 1) :=
  Models.supportProj_fairDatum

/-- The overlap is rank deficient, so the route may not assume invertibility. -/
example : ¬ (gamma Models.fairDatum).PosDef :=
  Models.gamma_fairDatum_not_posDef

/-- The complementary projector is a positive semidefinite matrix. -/
example : Models.outsideInput.PosSemidef :=
  Models.outsideInput_posSemidef

/-- It is nonzero. -/
example : Models.outsideInput ≠ 0 :=
  Models.outsideInput_ne_zero

/-- It has unit trace, so it is a lawful input state. -/
example : Models.outsideInput.trace = 1 :=
  Models.trace_outsideInput

/-- Its support misses the overlap support entirely. -/
example : supportProj (gammaIsHermitian Models.fairDatum) * Models.outsideInput = 0 :=
  Models.supportProj_mul_outsideInput

/-- The support-defined candidate annihilates it. -/
example : petzCandidate Models.fairDatum Models.outsideInput = 0 :=
  Models.petzCandidate_outsideInput

/-- The full channel returns the supplied `τ_BC` on the same input. -/
example : petzChannel Models.fairDatum Models.outsideInput = Models.fairDatum.tau.val :=
  Models.petzChannel_outsideInput

end SupplementControl

/-! ## Purity and the pure-marginal extension theorem -/

section Purity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A state is pure when its matrix is the rank-one operator of a vector. -/
example (σ : Density ι) : IsPure σ ↔ ∃ ψ : ι → ℂ, σ.val = Matrix.vecMulVec ψ (star ψ) :=
  Iff.rfl

/-- The witnessing vector is a unit vector; no normalization is carried in the definition. -/
example {σ : Density ι} (hσ : IsPure σ) :
    ∃ ψ : ι → ℂ, σ.val = Matrix.vecMulVec ψ (star ψ) ∧ star ψ ⬝ᵥ ψ = 1 :=
  hσ.exists_unit_vector

/-- A pure state is the projection onto the line it names. -/
example {σ : Density ι} (hσ : IsPure σ) : σ.val * σ.val = σ.val :=
  hσ.mul_self

/-- The state of a unit vector is pure. -/
example (ψ : ι → ℂ) (h : star ψ ⬝ᵥ ψ = 1) : IsPure (Density.ofVector ψ h) :=
  isPure_ofVector ψ h

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- Any extension of a pure `AB` state is that state tensored with a state on `C`. The
factorization is a conclusion, not a hypothesis. -/
example {σ : Density (ιA × ιB)} (hσ : IsPure σ) (ρ : Density (ιA × ιB × ιC))
    (h : marginalAB ρ = σ) :
    ∃ ω : Density ιC, ρ.val = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC)
      (Equiv.prodAssoc ιA ιB ιC) (σ.val ⊗ₖ ω.val) :=
  pure_extension_factors hσ ρ h

/-- The `BC` marginal of such an extension is the `B` marginal of the pure state tensored with
the `C` block. -/
example {σ : Density (ιA × ιB)} (hσ : IsPure σ) (ρ : Density (ιA × ιB × ιC))
    (h : marginalAB ρ = σ) :
    ∃ ω : Density ιC, ρ.val = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC)
        (Equiv.prodAssoc ιA ιB ιC) (σ.val ⊗ₖ ω.val) ∧
      (marginalBC ρ).val = traceLeft σ.val ⊗ₖ ω.val :=
  marginalBC_of_pure_extension hσ ρ h

end Purity

/-! ## The Bell obstruction -/

section Bell

/-- The Bell state has value `1/2` exactly on the entries indexed by diagonal pairs. -/
example (i j : Fin 2 × Fin 2) :
    Models.bellState.val i j = if i.1 = i.2 ∧ j.1 = j.2 then 1 / 2 else 0 :=
  Models.bellState_val_apply i j

/-- The Bell state is pure. -/
example : IsPure Models.bellState :=
  Models.isPure_bellState

/-- Its right-hand marginal is maximally mixed. -/
example : traceLeft Models.bellState.val = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  Models.traceLeft_bellState

/-- Its left-hand marginal is maximally mixed. -/
example : traceRight Models.bellState.val = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  Models.traceRight_bellState

/-- The Bell datum supplies the Bell state as its `AB` observation. -/
example : Models.bellDatum.sigma = Models.bellState :=
  Models.bellDatum_sigma

/-- And as its `BC` observation. -/
example : Models.bellDatum.tau = Models.bellState :=
  Models.bellDatum_tau

/-- Its overlap observation is the maximally mixed state on `B`. -/
example :
    (traceLeftDensity Models.bellDatum.sigma).val
      = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) :=
  Models.bellDatum_overlap

/-- No joint state has the Bell state as both marginals. -/
example :
    ¬ ∃ ρ : Density (Fin 2 × Fin 2 × Fin 2),
      marginalAB ρ = Models.bellState ∧ marginalBC ρ = Models.bellState :=
  Models.not_exists_bell_joint

/-- The completion fiber of the Bell datum is empty. -/
example : IsEmpty (Completion Models.bellDatum) :=
  Models.bell_completion_isEmpty

/-- The comparison map is not surjective at `Fin 2`. -/
example :
    ¬ Function.Surjective
      (Anamnesis.compare : Density (Fin 2 × Fin 2 × Fin 2) → Datum (Fin 2) (Fin 2) (Fin 2)) :=
  Models.not_surjective_compare

/-- Overlap agreement does not suffice for a joint state. -/
example :
    ¬ ∀ σ : Density (Fin 2 × Fin 2), ∀ τ : Density (Fin 2 × Fin 2),
      traceLeftDensity σ = traceRightDensity τ →
        ∃ ρ : Density (Fin 2 × Fin 2 × Fin 2), marginalAB ρ = σ ∧ marginalBC ρ = τ :=
  Models.not_forall_overlap_completable

end Bell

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
