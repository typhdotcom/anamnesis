module

public import Amalgam.Core.Comparison
public import Amalgam.Core.Fiber
public import Anamnesis.Adjoint
public import Anamnesis.Bridge
public import Anamnesis.Channel
public import Anamnesis.Channel.CStarBridge
public import Anamnesis.Classical
public import Anamnesis.Comparison
public import Anamnesis.Completion
public import Anamnesis.Diagonal
public import Anamnesis.Diagonal.Recovery
public import Anamnesis.Entropy
public import Anamnesis.Entropy.Integral
public import Anamnesis.Entropy.Product
public import Anamnesis.Extension
public import Anamnesis.Marginal
public import Anamnesis.Markov
public import Anamnesis.Models.Bell
public import Anamnesis.Models.Cat
public import Anamnesis.Models.FairBits
public import Anamnesis.Models.FairBitsMarkov
public import Anamnesis.Models.FairBitsRecovery
public import Anamnesis.Models.WState
public import Anamnesis.Models.WStateFiber
public import Anamnesis.Petz.Marginal
public import Anamnesis.Petz.Modular
public import Anamnesis.Petz.Monotone
public import Anamnesis.Petz.Resolvent
public import Anamnesis.Petz.Transfer
public import Anamnesis.Pure
public import Anamnesis.Quantum.Matrix
public import Anamnesis.Recovery
public import Anamnesis.Spectral
public import Anamnesis.State
public import Anamnesis.Support
public import Anamnesis.Transport.Reindex
public import Anamnesis.Transport.Unitary
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
public import Mathlib.Analysis.CStarAlgebra.CStarMatrix
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Set.Prod
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Logic.Equiv.Prod
public import Mathlib.Basic.IsEmpty.Basic
public import Mathlib.Basic.Unique
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Status manifest

Every load-bearing mathematical claim `README.md` makes is restated here as an `example` with an
explicit type. Renaming, weakening, or deleting a result breaks this file, which is what makes
stale prose detectable. Generic claims are mirrored at the generality the README advertises:
arbitrary finite index types, with `DecidableEq` exactly where the quantum layer needs it and
without it in the classical layer. Concrete claims are mirrored on the concrete `Bool` and
`Fin 2` indices that carry them.

No library module imports this file; only the root `Anamnesis` aggregator does, so the manifest
compiles with every build.

Two things the file certifies are not project theorems: the pinned Amalgam comparison and fiber
API is reachable, through the examples in the last two sections; and the mathlib modules listed
as dependency reconnaissance exist at the pinned revision, which the imports above are the
evidence for.

The section headings match the README headings.
-/

@[expose] public section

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

/-- The recovery operator, with the identity extensions written out in the fixed factor
order `A, B, C`. -/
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

/-! ## Operational Markovness -/

section OperationalMarkov

variable {ιA ιB ιC ιD ιE : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC] [Fintype ιD] [DecidableEq ιD] [Fintype ιE] [DecidableEq ιE]

/-- Operational Markovness unfolded: some channel `B → BC` rebuilds `ρ` from its own `AB`
observation. The channel is existentially quantified and is not part of the data. -/
example (ρ : Density (ιA × ιB × ιC)) :
    Markov ρ ↔
      ∃ R : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ,
        IsChannel R ∧ ampliate ιA R (marginalAB ρ).val = ρ.val :=
  Iff.rfl

/-- Every witnessing channel sends the actual `B` marginal to the actual `BC` marginal. This
is a law, not a field of the definition. -/
example {ρ : Density (ιA × ιB × ιC)}
    {R : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ}
    (h : ampliate ιA R (marginalAB ρ).val = ρ.val) :
    R (marginalB ρ).val = (marginalBC ρ).val :=
  markov_marginal_law h

/-- A datum whose reconstruction carries the supplied `AB` observation reconstructs to a
Markov state, witnessed by the full recovery channel. -/
example (d : Datum ιA ιB ιC) (h : marginalAB (recover d) = d.sigma) : Markov (recover d) :=
  markov_recover_of_marginalAB d h

/-- Naturality: tracing out the ancilla after an ampliation is the map applied to the partial
trace. -/
example (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) (M : Matrix (ιE × ιB) (ιE × ιB) ℂ) :
    traceLeft (ampliate ιE Φ M) = Φ (traceLeft M) :=
  traceLeft_ampliate Φ M

/-- An ampliation acts on the right factor of a product only. -/
example (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) (X : Matrix ιE ιE ℂ) (Y : Matrix ιB ιB ℂ) :
    ampliate ιE Φ (X ⊗ₖ Y) = X ⊗ₖ Φ Y :=
  ampliate_kronecker Φ X Y

/-- Ampliating twice is ampliating by the product ancilla, up to the associator. -/
example (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ)
    (M : Matrix (ιE × ιA × ιB) (ιE × ιA × ιB) ℂ) :
    ampliate ιE (ampliate ιA Φ) M
      = (ampliate (ιE × ιA) Φ
            (M.submatrix ⇑(Equiv.prodAssoc ιE ιA ιB) ⇑(Equiv.prodAssoc ιE ιA ιB))).submatrix
          ⇑(Equiv.prodAssoc ιE ιA ιD).symm ⇑(Equiv.prodAssoc ιE ιA ιD).symm :=
  ampliate_ampliate Φ M

/-- Complete positivity is inherited by every ampliation. -/
example {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ} (h : IsCompletelyPositive Φ) :
    IsCompletelyPositive (ampliate ιE Φ) :=
  h.ampliate ιE

/-- So is the channel property. -/
example {Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ} (h : IsChannel Φ) :
    IsChannel (ampliate ιE Φ) :=
  h.ampliate ιE

/-- Discarding the right factor of a binary product is a channel. -/
example :
    IsChannel (traceRightₗ : Matrix (ιA × ιB) (ιA × ιB) ℂ →ₗ[ℂ] Matrix ιA ιA ℂ) :=
  isChannel_traceRightₗ

/-- Discarding the left factor of a binary product is a channel. -/
example : IsChannel (traceLeftₗ : Matrix (ιA × ιB) (ιA × ιB) ℂ →ₗ[ℂ] Matrix ιB ιB ℂ) :=
  isChannel_traceLeftₗ

/-- The bundled tripartite marginal maps compute as the marginals. -/
example (M : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :
    traceAₗ M = traceA M ∧ traceCₗ M = traceC M :=
  ⟨traceAₗ_apply M, traceCₗ_apply M⟩

/-- Discarding `A` from the tripartite space is a channel. -/
example : IsChannel (traceAₗ (ιA := ιA) (ιB := ιB) (ιC := ιC)) :=
  isChannel_traceAₗ

/-- Discarding `C` from the tripartite space is a channel. -/
example : IsChannel (traceCₗ (ιA := ιA) (ιB := ιB) (ιC := ιC)) :=
  isChannel_traceCₗ

end OperationalMarkov

/-! ## Entropy -/

section Entropy

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The `0 log 0 = 0` convention, in the scalar mathlib function the definition uses. -/
example : Real.negMulLog 0 = 0 :=
  Real.negMulLog_zero

/-- von Neumann entropy is spectral, counted with multiplicity, with natural logarithms. -/
example (ρ : Density ι) :
    vonNeumannEntropy ρ = ∑ i, Real.negMulLog (ρ.isHermitian.eigenvalues i) :=
  rfl

/-- Eigenvalues of a state are nonnegative. -/
example (ρ : Density ι) (i : ι) : 0 ≤ ρ.isHermitian.eigenvalues i :=
  ρ.eigenvalues_nonneg i

/-- They sum to one. -/
example (ρ : Density ι) : ∑ i, ρ.isHermitian.eigenvalues i = 1 :=
  ρ.sum_eigenvalues

/-- Hence each is at most one, which is what makes `negMulLog` nonnegative on them. -/
example (ρ : Density ι) (i : ι) : ρ.isHermitian.eigenvalues i ≤ 1 :=
  ρ.eigenvalues_le_one i

/-- Entropy is nonnegative. -/
example (ρ : Density ι) : 0 ≤ vonNeumannEntropy ρ :=
  vonNeumannEntropy_nonneg ρ

/-- The matrix logarithm is the continuous functional calculus of `Real.log`, so `log 0 = 0`. -/
example (A : Matrix ι ι ℂ) : matLog A = cfc Real.log A :=
  matLog_def A

/-- The trace form of the entropy, `S(ρ) = −Tr (ρ log ρ)`. -/
example (ρ : Density ι) : vonNeumannEntropy ρ = -((ρ.val * matLog ρ.val).trace.re) :=
  vonNeumannEntropy_eq_neg_trace ρ

/-- A pure state has zero entropy. -/
example (ρ : Density ι) (h : IsPure ρ) : vonNeumannEntropy ρ = 0 :=
  vonNeumannEntropy_of_isPure ρ h

/-- Entropy is a spectral invariant, hence unchanged by reindexing the matrix. -/
example (ρ : Density ι) (e : κ ≃ ι) (ρ' : Density κ) (h : ρ'.val = ρ.val.submatrix e e) :
    vonNeumannEntropy ρ' = vonNeumannEntropy ρ :=
  vonNeumannEntropy_submatrix_equiv ρ e ρ' h

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- Conditional mutual information is built from the four actual marginals of the state. -/
example (ρ : Density (ιA × ιB × ιC)) :
    cmi ρ = vonNeumannEntropy (marginalAB ρ) + vonNeumannEntropy (marginalBC ρ)
      - vonNeumannEntropy (marginalB ρ) - vonNeumannEntropy ρ :=
  rfl

variable {ρ σ : Matrix ι ι ℂ}

/-- Umegaki relative entropy is the real-valued trace pairing `Tr (ρ (log ρ − log σ))`. It is
finite-valued by construction and is meaningful only under support inclusion. -/
example : relEntropy ρ σ = (ρ * (matLog ρ - matLog σ)).trace.re :=
  rfl

/-- It vanishes on the diagonal. -/
example : relEntropy ρ ρ = 0 :=
  relEntropy_self ρ

/-- The transition weights between two eigenbases sum to one along each column. -/
example (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (j : ι) :
    ∑ i, overlapWeight hρ hσ i j = 1 :=
  sum_overlapWeight_left hρ hσ j

/-- And along each row. -/
example (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (i : ι) :
    ∑ j, overlapWeight hρ hσ i j = 1 :=
  sum_overlapWeight_right hρ hσ i

/-- Every trace pairing of two functional calculi diagonalizes in those weights. -/
example (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (f g : ℝ → ℝ) :
    (cfc f ρ * cfc g σ).trace
      = ∑ i, ∑ j, ((f (hρ.eigenvalues i) * g (hσ.eigenvalues j)
        * overlapWeight hρ hσ i j : ℝ) : ℂ) :=
  trace_cfc_mul_cfc hρ hσ f g

/-- Support inclusion kills the weights between the range of `ρ` and the kernel of `σ`. -/
example (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : ρ * supportProj hσ.1 = ρ) {i j : ι}
    (hi : hρ.1.eigenvalues i ≠ 0) (hj : hσ.1.eigenvalues j = 0) :
    overlapWeight hρ.1 hσ.1 i j = 0 :=
  overlapWeight_eq_zero hρ hσ h hi hj

/-- The spectral pairing formula for relative entropy. -/
example (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    relEntropy ρ σ = ∑ i, ∑ j, overlapWeight hρ.1 hσ.1 i j
      * (hρ.1.eigenvalues i * (Real.log (hρ.1.eigenvalues i)
        - Real.log (hσ.1.eigenvalues j))) :=
  relEntropy_eq_sum hρ hσ

end Entropy

/-! ## Support inclusion -/

section SupportInclusion

open scoped MatrixOrder

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ρ σ : Matrix ι ι ℂ}

/-- Support inclusion is kernel inclusion, with no reference to a subspace. -/
example : SuppLE ρ σ ↔ ∀ v : ι → ℂ, σ *ᵥ v = 0 → ρ *ᵥ v = 0 :=
  Iff.rfl

/-- Its algebraic form: the support projection of `σ` acts as an identity on `ρ`. -/
example (hσ : σ.IsHermitian) : SuppLE ρ σ ↔ ρ * supportProj hσ = ρ :=
  suppLE_iff_mul_supportProj hσ

/-- The same on the other side, for Hermitian `ρ`. -/
example (h : SuppLE ρ σ) (hσ : σ.IsHermitian) (hρ : ρ.IsHermitian) :
    supportProj hσ * ρ = ρ :=
  h.supportProj_mul hσ hρ

/-- Support inclusion is inclusion of the support projections in the Loewner order. -/
example (h : SuppLE ρ σ) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    supportProj hρ ≤ supportProj hσ :=
  h.supportProj_le hρ hσ

/-- On the support of `σ` a positive semidefinite `ρ` is dominated by a multiple of `σ`. -/
example (h : SuppLE ρ σ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ∃ c : ℝ, 0 ≤ c ∧ ((c : ℂ) • σ - ρ).PosSemidef :=
  h.exists_le_smul hρ hσ

/-- Support inclusion transfers along every positive linear map. -/
example {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hΦ : ∀ M : Matrix ι ι ℂ, M.PosSemidef → (Φ M).PosSemidef) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (h : SuppLE ρ σ) : SuppLE (Φ ρ) (Φ σ) :=
  h.map hΦ hρ hσ

/-- The support projection of a Kronecker product splits. -/
example {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    supportProj (isHermitian_kronecker hA hB) = supportProj hA ⊗ₖ supportProj hB :=
  supportProj_kronecker hA hB

/-- So does the pseudo-inverse square root. -/
example {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    invSqrt (isHermitian_kronecker hA.1 hB.1) = invSqrt hA.1 ⊗ₖ invSqrt hB.1 :=
  invSqrt_kronecker hA hB

/-- Both commute with reindexing along an equivalence. -/
example {A : Matrix ι ι ℂ} (hA : A.PosSemidef) (e : κ ≃ ι) :
    supportProj (hA.1.submatrix e) = (supportProj hA.1).submatrix e e ∧
      invSqrt (hA.1.submatrix e) = (invSqrt hA.1).submatrix e e :=
  ⟨supportProj_submatrix_equiv hA.1 e, invSqrt_submatrix_equiv hA e⟩

/-- Support inclusion is stable under reindexing. -/
example (h : SuppLE ρ σ) (e : κ ≃ ι) : SuppLE (ρ.submatrix e e) (σ.submatrix e e) :=
  suppLE_submatrix_equiv h e

/-- And under Kronecker products. -/
example {ρ₁ σ₁ : Matrix ι ι ℂ} {ρ₂ σ₂ : Matrix κ κ ℂ} (h₁ : SuppLE ρ₁ σ₁) (h₂ : SuppLE ρ₂ σ₂)
    (hσ₁ : σ₁.IsHermitian) (hσ₂ : σ₂.IsHermitian) : SuppLE (ρ₁ ⊗ₖ ρ₂) (σ₁ ⊗ₖ σ₂) :=
  suppLE_kronecker h₁ h₂ hσ₁ hσ₂

/-- A positive semidefinite matrix on a product sits inside the product of the supports of its
two marginals. -/
example {M : Matrix (ι × κ) (ι × κ) ℂ} (hM : M.PosSemidef) :
    SuppLE M (traceRight M ⊗ₖ traceLeft M) :=
  suppLE_kronecker_marginals hM

/-- The continuous functional calculus evaluated through an arbitrary unitary
diagonalization, not only the canonical one. -/
example {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (U * Matrix.diagonal (fun i => ((d i : ℝ) : ℂ)) * star U)
      = U * Matrix.diagonal (fun i => ((f (d i) : ℝ) : ℂ)) * star U :=
  cfc_unitary_conj_diagonal hU d f

/-- On a real diagonal matrix it is entrywise. -/
example (d : ι → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun i => ((d i : ℝ) : ℂ))
      = Matrix.diagonal fun i => ((f (d i) : ℝ) : ℂ) :=
  cfc_diagonal d f

/-- On a Kronecker product it is computed on the product eigenbasis. -/
example {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (f : ℝ → ℝ) :
    cfc f (A ⊗ₖ B)
      = ((hA.eigenvectorUnitary : Matrix ι ι ℂ) ⊗ₖ (hB.eigenvectorUnitary : Matrix κ κ ℂ))
        * Matrix.diagonal
          (fun q : ι × κ => ((f (hA.eigenvalues q.1 * hB.eigenvalues q.2) : ℝ) : ℂ))
        * star ((hA.eigenvectorUnitary : Matrix ι ι ℂ)
          ⊗ₖ (hB.eigenvectorUnitary : Matrix κ κ ℂ)) :=
  cfc_kronecker hA hB f

end SupportInclusion

/-! ## Adjoints, Schwarz maps, and the Petz map -/

section Adjoints

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Hilbert–Schmidt pairing. -/
example (X Y : Matrix ι κ ℂ) : hsInner X Y = (Xᴴ * Y).trace :=
  rfl

/-- Vectorization reads a matrix as a function on the product index. -/
example (X : Matrix ι κ ℂ) (p : ι × κ) : vec X p = X p.1 p.2 :=
  rfl

/-- It is an isometry for the Hilbert–Schmidt pairing. -/
example (X Y : Matrix ι κ ℂ) : star (vec X) ⬝ᵥ vec Y = hsInner X Y :=
  star_vec_dotProduct_vec X Y

/-- A linear map on matrices acts on the vectorized space by its matrix in the standard
basis. -/
example (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (X : Matrix ι ι ℂ) :
    vecOf Φ *ᵥ vec X = vec (Φ X) :=
  vecOf_mulVec Φ X

/-- The Hilbert–Schmidt adjoint is characterized by `⟨Φ† Y, X⟩ = ⟨Y, Φ X⟩`. -/
example (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Y : Matrix κ κ ℂ) (X : Matrix ι ι ℂ) :
    hsInner (hsAdjoint Φ Y) X = hsInner Y (Φ X) :=
  hsInner_hsAdjoint Φ Y X

/-- And is the unique such map. -/
example (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (Ψ : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ)
    (h : ∀ Y X, hsInner (Ψ Y) X = hsInner Y (Φ X)) : Ψ = hsAdjoint Φ :=
  hsAdjoint_unique Φ Ψ h

/-- Unitality of the adjoint is exactly trace preservation of the map. -/
example (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) :
    hsAdjoint Φ 1 = 1 ↔ ∀ M, (Φ M).trace = M.trace :=
  hsAdjoint_one_iff Φ

/-- So the adjoint of a channel is unital. -/
example {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (h : IsChannel Φ) : hsAdjoint Φ 1 = 1 :=
  h.hsAdjoint_one

/-- Positivity transfers to the adjoint. -/
example {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}
    (hΦ : ∀ M : Matrix ι ι ℂ, M.PosSemidef → (Φ M).PosSemidef) {Y : Matrix κ κ ℂ}
    (hY : Y.PosSemidef) : (hsAdjoint Φ Y).PosSemidef :=
  hsAdjoint_posSemidef hΦ hY

/-- On the vectorized space the adjoint is the conjugate transpose. -/
example (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) : vecOf (hsAdjoint Φ) = (vecOf Φ)ᴴ :=
  vecOf_hsAdjoint Φ

/-- The adjoint commutes with ampliation, which is what carries complete positivity. -/
example (Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (ιE : Type) [Fintype ιE] [DecidableEq ιE] :
    ampliate ιE (hsAdjoint Φ) = hsAdjoint (ampliate ιE Φ) :=
  ampliate_hsAdjoint Φ ιE

/-- Complete positivity transfers to the adjoint, with no Kraus family. -/
example {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (h : IsCompletelyPositive Φ) :
    IsCompletelyPositive (hsAdjoint Φ) :=
  h.hsAdjoint

/-- Kadison–Schwarz for a unital 2-positive map. -/
example {Ψ : Matrix κ κ ℂ →ₗ[ℂ] Matrix ι ι ℂ} (h1 : Ψ 1 = 1)
    (h2 : ∀ M : Matrix (Fin 2 × κ) (Fin 2 × κ) ℂ, M.PosSemidef →
      (ampliate (Fin 2) Ψ M).PosSemidef) (Y : Matrix κ κ ℂ) :
    (Ψ (Yᴴ * Y) - (Ψ Y)ᴴ * Ψ Y).PosSemidef :=
  kadison_schwarz h1 h2 Y

/-- Hence the adjoint of a channel is a Schwarz map. -/
example {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (h : IsChannel Φ) (Y : Matrix κ κ ℂ) :
    (hsAdjoint Φ (Yᴴ * Y) - (hsAdjoint Φ Y)ᴴ * hsAdjoint Φ Y).PosSemidef :=
  h.hsAdjoint_schwarz Y

/-- And in the mirrored order. -/
example {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} (h : IsChannel Φ) (Y : Matrix κ κ ℂ) :
    (hsAdjoint Φ (Y * Yᴴ) - hsAdjoint Φ Y * (hsAdjoint Φ Y)ᴴ).PosSemidef :=
  h.hsAdjoint_schwarz' Y

/-- The adjoint of the right partial trace is identity extension on the right. -/
example :
    hsAdjoint (traceRightₗ : Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℂ] Matrix ι ι ℂ)
      = kroneckerOneMap κ :=
  hsAdjoint_traceRightₗ

/-- The adjoint of the left partial trace is identity extension on the left. -/
example (Y : Matrix κ κ ℂ) :
    hsAdjoint (traceLeftₗ : Matrix (ι × κ) (ι × κ) ℂ →ₗ[ℂ] Matrix κ κ ℂ) Y
      = (1 : Matrix ι ι ℂ) ⊗ₖ Y :=
  hsAdjoint_traceLeftₗ_apply Y

variable {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ} {σ : Matrix ι ι ℂ}

/-- The Petz map of `Φ` at the reference state `σ`. -/
example (hΦσ : (Φ σ).IsHermitian) (Y : Matrix κ κ ℂ) :
    petzMap Φ σ hΦσ Y = sqrt σ * hsAdjoint Φ (invSqrt hΦσ * Y * invSqrt hΦσ) * sqrt σ :=
  petzMap_apply Φ σ hΦσ Y

/-- It is completely positive. -/
example (h : IsCompletelyPositive Φ) (hΦσ : (Φ σ).IsHermitian) :
    IsCompletelyPositive (petzMap Φ σ hΦσ) :=
  petzMap_isCompletelyPositive h σ hΦσ

/-- The one ingredient of the fixed point: trace preservation makes the adjoint send the
support projection of `Φ σ` to an operator fixing `σ^{1/2}`. -/
example (h : IsChannel Φ) (hσ : σ.PosSemidef) :
    hsAdjoint Φ (supportProj (h.cp.posSemidef hσ).1) * sqrt σ = sqrt σ :=
  h.hsAdjoint_supportProj_mul_sqrt hσ

/-- It fixes the reference state unconditionally, with no invertibility. -/
example (h : IsChannel Φ) (hσ : σ.PosSemidef) :
    petzMap Φ σ (h.cp.posSemidef hσ).1 (Φ σ) = σ :=
  petzMap_map_self h hσ

end Adjoints

/-! ## Monotonicity of relative entropy and canonical recovery -/

section Monotonicity

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ρ σ : Matrix ι ι ℂ} {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}

/-- The relative modular operator `Z ↦ ρ Z σ⁻¹` is a Kronecker matrix on the vectorized
space, with the spectral pseudo-inverse in the right factor. -/
example (hσ : σ.IsHermitian) : Delta hσ ρ = ρ ⊗ₖ (pinv hσ)ᵀ :=
  rfl

/-- It is positive semidefinite, with no invertibility hypothesis. -/
example (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) : (Delta hσ.1 ρ).PosSemidef :=
  Delta_posSemidef hρ hσ

/-- It acts as two-sided multiplication on the vectorized space. -/
example (hσ : σ.IsHermitian) (Z : Matrix ι ι ℂ) :
    Delta hσ ρ *ᵥ vec Z = vec (ρ * Z * pinv hσ) :=
  Delta_mulVec_vec hσ ρ Z

/-- The contraction of a channel at a reference state carries `(Φσ)^{1/2}` to `σ^{1/2}`;
trace preservation, not invertibility of `Φ σ`, is what makes this true. -/
example (hΦ : IsChannel Φ) (hσ : σ.PosSemidef) :
    contraction Φ σ (hΦ.cp.posSemidef hσ).1 *ᵥ vec (sqrt (Φ σ)) = vec (sqrt σ) :=
  contraction_mulVec_vec_sqrt hΦ hσ

/-- Its adjoint carries `σ^{1/2}` back to `(Φσ)^{1/2}`. -/
example (hΦ : IsChannel Φ) (hσ : σ.PosSemidef) :
    (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ *ᵥ vec (sqrt σ) = vec (sqrt (Φ σ)) :=
  conjTranspose_contraction_mulVec_vec_sqrt hΦ hσ

/-- Kadison–Schwarz makes it a contraction. -/
example (hΦ : IsChannel Φ) (hσ : σ.PosSemidef) :
    ((1 : Matrix (κ × κ) (κ × κ) ℂ)
      - (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ
        * contraction Φ σ (hΦ.cp.posSemidef hσ).1).PosSemidef :=
  contraction_contractive hΦ hσ

/-- And makes the image modular operator dominate the conjugated one. -/
example (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ) :
    (Delta (hΦ.cp.posSemidef hσ).1 (Φ ρ)
      - (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ * Delta hσ.1 ρ
        * contraction Φ σ (hΦ.cp.posSemidef hσ).1).PosSemidef :=
  posSemidef_Delta_sub_conj hΦ hρ hσ h

end Monotonicity

section Resolvent

variable {p q : Type} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]

/-- Operator antitonicity of the inverse. -/
example {P Q : Matrix p p ℂ} (hP : P.PosDef) (hQ : Q.PosDef) (h : (Q - P).PosSemidef) :
    (P⁻¹ - Q⁻¹).PosSemidef :=
  posSemidef_inv_sub_inv hP hQ h

/-- The resolvent operator Jensen inequality for a contraction, with the defect term that is
`φ_t (0) = 0` at work. -/
example {V : Matrix p q ℂ} (hV : (1 - Vᴴ * V).PosSemidef) {X : Matrix p p ℂ}
    (hX : X.PosSemidef) {t : ℝ} (ht : 0 < t) :
    ((t : ℂ) • (Vᴴ * (X + (t : ℂ) • 1)⁻¹ * V) + (1 - Vᴴ * V)
      - (t : ℂ) • (Vᴴ * X * V + (t : ℂ) • 1)⁻¹).PosSemidef :=
  posSemidef_resolvent_jensen hV hX ht

/-- The defect term is necessary: without it the inequality fails for `x ↦ (x + t)⁻¹`, which
does not vanish at `0`. -/
example [Nonempty q] {t : ℝ} (ht : 0 < t) :
    ∃ (V : Matrix p q ℂ) (X : Matrix p p ℂ), (1 - Vᴴ * V).PosSemidef ∧ X.PosSemidef ∧
      ¬ ((t : ℂ) • (Vᴴ * (X + (t : ℂ) • 1)⁻¹ * V)
          - (t : ℂ) • (Vᴴ * X * V + (t : ℂ) • 1)⁻¹).PosSemidef :=
  exists_not_posSemidef_resolvent_jensen_of_no_defect ht

/-- The two combined: a dominating `Y ≥ Vᴴ X V` may be substituted on the right. -/
example {V : Matrix p q ℂ} (hV : (1 - Vᴴ * V).PosSemidef) {X : Matrix p p ℂ}
    (hX : X.PosSemidef) {Y : Matrix q q ℂ} (hY : Y.PosSemidef)
    (hXY : (Y - Vᴴ * X * V).PosSemidef) {t : ℝ} (ht : 0 < t) :
    ((t : ℂ) • (Vᴴ * (X + (t : ℂ) • 1)⁻¹ * V) + (1 - Vᴴ * V)
      - (t : ℂ) • (Y + (t : ℂ) • 1)⁻¹).PosSemidef :=
  posSemidef_resolvent_compare hV hX hY hXY ht

end Resolvent

section Integral

/-- The scalar integral representation of `x log x`: the combined kernel converges where its
two pieces separately do not. -/
example {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 → b ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ), logKernel a b t = a * (Real.log a - Real.log b) :=
  integral_logKernel ha hb hab

/-- The kernel itself. -/
example (a b t : ℝ) : logKernel a b t = a * (a - b) / ((1 + t) * (a + b * t)) :=
  rfl

/-- A family indexed by a finite set of nonnegative reals whose resolvent combinations vanish
for every positive parameter is identically zero. -/
example {S : Finset ℝ} (hS : ∀ x ∈ S, 0 ≤ x) {n : Type} (v : ℝ → n → ℂ)
    (h : ∀ t : ℝ, 0 < t → ∑ x ∈ S, ((x + t : ℝ) : ℂ)⁻¹ • v x = 0) : ∀ x ∈ S, v x = 0 :=
  eq_zero_of_forall_sum_inv_add_smul hS v h

end Integral

section MonotoneClosing

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ρ σ : Matrix ι ι ℂ} {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}

/-- The resolvent form of the relative modular operator at the reference vector. -/
example (hσ : σ.IsHermitian) (t : ℝ) :
    resolventForm hσ ρ t
      = (star (vec (sqrt σ)) ⬝ᵥ ((Delta hσ ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ))).re :=
  rfl

/-- The resolvent form is monotone under a channel, on a pair with support inclusion. -/
example (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ) {t : ℝ}
    (ht : 0 < t) :
    resolventForm (hΦ.cp.posSemidef hσ).1 (Φ ρ) t ≤ resolventForm hσ.1 ρ t :=
  resolventForm_map_le hΦ hρ hσ h ht

/-- Relative entropy is a single scalar integral of that form. -/
example (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ) :
    relEntropy ρ σ = ∫ t in Set.Ioi (0 : ℝ),
      (ρ.trace.re / (1 + t) - σ.trace.re + t * resolventForm hσ.1 ρ t) :=
  relEntropy_eq_integral hρ hσ h

/-- Monotonicity of relative entropy under every channel, on a pair with support inclusion.
No invertibility, no limit of faithful states, no Kraus or Stinespring decomposition. -/
example (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ) :
    relEntropy (Φ ρ) (Φ σ) ≤ relEntropy ρ σ :=
  relEntropy_map_le hΦ hρ hσ h

/-- Equality forces equality of the resolvent forms at every positive parameter. -/
example (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ)
    (heq : relEntropy (Φ ρ) (Φ σ) = relEntropy ρ σ) (t : ℝ) (ht : 0 < t) :
    resolventForm (hΦ.cp.posSemidef hσ).1 (Φ ρ) t = resolventForm hσ.1 ρ t :=
  resolventForm_eq_of_relEntropy_eq hΦ hρ hσ h heq t ht

/-- Which is an operator identity on the reference vector, transferred by the contraction. -/
example (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ)
    (heq : relEntropy (Φ ρ) (Φ σ) = relEntropy ρ σ) {t : ℝ} (ht : 0 < t) :
    (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ
        *ᵥ ((Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ))
      = (Delta (hΦ.cp.posSemidef hσ).1 (Φ ρ) + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt (Φ σ)) :=
  resolvent_transfer_of_relEntropy_eq hΦ hρ hσ h heq ht

/-- Canonical Petz recovery: equality in monotonicity means the Petz map of `Φ` at `σ`
returns `ρ` from `Φ ρ`. -/
example (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ)
    (heq : relEntropy (Φ ρ) (Φ σ) = relEntropy ρ σ) :
    petzMap Φ σ (hΦ.cp.posSemidef hσ).1 (Φ ρ) = ρ :=
  petzMap_apply_eq_of_relEntropy_eq hΦ hρ hσ h heq

end MonotoneClosing

/-! ## The partial-trace specialization -/

section PartialTraceSpecialization

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The adjoint of `Tr_C` is the identity extension `extC`. -/
example (Y : Matrix (ιA × ιB) (ιA × ιB) ℂ) :
    hsAdjoint (traceCₗ (ιA := ιA) (ιB := ιB) (ιC := ιC)) Y = extC Y :=
  hsAdjoint_traceCₗ_apply Y

/-- The adjoint of `Tr_A` is the identity extension `extA`. -/
example (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) :
    hsAdjoint (traceAₗ (ιA := ιA) (ιB := ιB) (ιC := ιC)) Y = extA Y :=
  hsAdjoint_traceAₗ_apply Y

/-- The `A`-leg support projection acts as an identity on the extended `AB` marginal, which is
what cancels that leg without inverting anything. -/
example (ρ : Density (ιA × ιB × ιC)) :
    (supportProj (marginalA ρ).posSemidef.isHermitian ⊗ₖ (1 : Matrix (ιB × ιC) (ιB × ιC) ℂ))
        * extC (marginalAB ρ).val
        * (supportProj (marginalA ρ).posSemidef.isHermitian
          ⊗ₖ (1 : Matrix (ιB × ιC) (ιB × ιC) ℂ))
      = extC (marginalAB ρ).val :=
  extC_supportProj_containment ρ

/-- The `C`-leg support projection acts as an identity on the extended `BC` marginal. -/
example (ρ : Density (ιA × ιB × ιC)) :
    extA (ιA := ιA) ((1 : Matrix ιB ιB ℂ) ⊗ₖ supportProj (marginalC ρ).posSemidef.isHermitian)
        * extA (marginalBC ρ).val
        * extA ((1 : Matrix ιB ιB ℂ) ⊗ₖ supportProj (marginalC ρ).posSemidef.isHermitian)
      = extA (marginalBC ρ).val :=
  extA_supportProj_containment ρ

/-- The Petz map of `Tr_C` at `ρ_A ⊗ ρ_BC`, applied to `ρ_AB`, is the reconstruction
`Θ_d Θ_dᴴ` of the datum `d = compare ρ`. -/
example (ρ : Density (ιA × ιB × ιC)) :
    petzMap traceCₗ ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val) (isHermitian_traceC_ref ρ)
      (marginalAB ρ).val = (recover (Anamnesis.compare ρ)).val :=
  petzMap_traceC_apply_marginalAB ρ

/-- The mirrored order `C — B — A`: the Petz map of `Tr_A` at `ρ_AB ⊗ ρ_C`, applied to
`ρ_BC`, is `Θ_dᴴ Θ_d`. -/
example (ρ : Density (ιA × ιB × ιC)) :
    petzMap traceAₗ (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
        ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val)) (isHermitian_traceA_ref ρ)
        (marginalBC ρ).val
      = (Theta (Anamnesis.compare ρ))ᴴ * Theta (Anamnesis.compare ρ) :=
  petzMap_traceA_apply_marginalBC ρ

/-- The two reference states are stable under the corresponding partial traces. -/
example (ρ : Density (ιA × ιB × ιC)) :
    traceC ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val)
      = (marginalA ρ).val ⊗ₖ (marginalB ρ).val :=
  traceC_marginalA_kronecker_marginalBC ρ

/-- And in the mirrored order. -/
example (ρ : Density (ιA × ιB × ιC)) :
    traceA (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
        ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val))
      = (marginalB ρ).val ⊗ₖ (marginalC ρ).val :=
  traceA_reindex_marginalAB_kronecker_marginalC ρ

end PartialTraceSpecialization

/-! ## Strong subadditivity and the entropic bridge -/

section Bridge

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The logarithm of a Kronecker product, compressed to the support of the product. -/
example {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    matLog (A ⊗ₖ B)
      = (matLog A ⊗ₖ (1 : Matrix κ κ ℂ) + (1 : Matrix ι ι ℂ) ⊗ₖ matLog B)
        * (supportProj hA.1 ⊗ₖ supportProj hB.1) :=
  matLog_kronecker hA hB

/-- So the trace pairing with the logarithm of a product reference splits into the two
marginal pairings, on a state supported under the reference. -/
example {M : Matrix (ι × κ) (ι × κ) ℂ} {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hM : M.PosSemidef) (hA : A.PosSemidef) (hB : B.PosSemidef) (h : SuppLE M (A ⊗ₖ B)) :
    (M * matLog (A ⊗ₖ B)).trace
      = (traceRight M * matLog A).trace + (traceLeft M * matLog B).trace :=
  trace_mul_matLog_kronecker hM hA hB h

/-- Relative entropy against the product of a state's own two marginals. -/
example (ρ : Density (ι × κ)) :
    relEntropy ρ.val ((traceRightDensity ρ).val ⊗ₖ (traceLeftDensity ρ).val)
      = vonNeumannEntropy (traceRightDensity ρ) + vonNeumannEntropy (traceLeftDensity ρ)
        - vonNeumannEntropy ρ :=
  relEntropy_marginal_kronecker ρ

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- Support inclusion for the reference pair of the `A ⊗ (BC)` order. -/
example (ρ : Density (ιA × ιB × ιC)) :
    SuppLE ρ.val ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val) :=
  suppLE_marginalA_kronecker_marginalBC ρ

/-- And for the reference pair of the `(AB) ⊗ C` order. -/
example (ρ : Density (ιA × ιB × ιC)) :
    SuppLE ρ.val (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
      ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val)) :=
  suppLE_reindex_marginalAB_kronecker_marginalC ρ

/-- And for the two images of those pairs under the corresponding partial trace. -/
example (ρ : Density (ιA × ιB × ιC)) :
    SuppLE (marginalAB ρ).val ((marginalA ρ).val ⊗ₖ (marginalB ρ).val) ∧
      SuppLE (marginalBC ρ).val ((marginalB ρ).val ⊗ₖ (marginalC ρ).val) :=
  ⟨suppLE_marginalAB ρ, suppLE_marginalBC ρ⟩

/-- Conditional mutual information as the monotonicity gap of `Tr_C`. -/
example (ρ : Density (ιA × ιB × ιC)) :
    cmi ρ = relEntropy ρ.val ((marginalA ρ).val ⊗ₖ (marginalBC ρ).val)
      - relEntropy (marginalAB ρ).val ((marginalA ρ).val ⊗ₖ (marginalB ρ).val) :=
  cmi_eq_relEntropy_sub ρ

/-- The same number as the monotonicity gap of `Tr_A`. -/
example (ρ : Density (ιA × ιB × ιC)) :
    cmi ρ = relEntropy ρ.val (Matrix.reindex (Equiv.prodAssoc ιA ιB ιC)
        (Equiv.prodAssoc ιA ιB ιC) ((marginalAB ρ).val ⊗ₖ (marginalC ρ).val))
      - relEntropy (marginalBC ρ).val ((marginalB ρ).val ⊗ₖ (marginalC ρ).val) :=
  cmi_eq_relEntropy_sub' ρ

/-- Strong subadditivity. -/
example (ρ : Density (ιA × ιB × ιC)) : 0 ≤ cmi ρ :=
  cmi_nonneg ρ

/-- A Markov state has vanishing conditional mutual information. -/
example {ρ : Density (ιA × ιB × ιC)} (h : Markov ρ) : cmi ρ = 0 :=
  Markov.cmi_eq_zero h

/-- Vanishing conditional mutual information forces `ρ = Θ_d Θ_dᴴ` for its own datum. -/
example {ρ : Density (ιA × ιB × ιC)} (h : cmi ρ = 0) :
    recover (Anamnesis.compare ρ) = ρ :=
  recover_compare_of_cmi_eq_zero h

/-- And the mirrored identity `ρ = Θ_dᴴ Θ_d`. -/
example {ρ : Density (ιA × ιB × ιC)} (h : cmi ρ = 0) :
    (Theta (Anamnesis.compare ρ))ᴴ * Theta (Anamnesis.compare ρ) = ρ.val :=
  conjTranspose_mul_Theta_compare_of_cmi_eq_zero h

/-- The two together are normality of the recovery operator. -/
example {ρ : Density (ιA × ιB × ιC)} (h : cmi ρ = 0) :
    IsStarNormal (Theta (Anamnesis.compare ρ)) :=
  isStarNormal_Theta_compare_of_cmi_eq_zero h

/-- Vanishing conditional mutual information gives operational Markovness. -/
example {ρ : Density (ιA × ιB × ιC)} (h : cmi ρ = 0) : Markov ρ :=
  markov_of_cmi_eq_zero h

/-- The entropic bridge, both directions. -/
example (ρ : Density (ιA × ιB × ιC)) : Markov ρ ↔ cmi ρ = 0 :=
  markov_iff_cmi_eq_zero ρ

end Bridge

/-! ## The Markov completion criterion -/

section Criterion

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The conditional `AB` marginal law: the reconstruction carries the supplied `AB`
observation exactly when its recovery operator is normal. -/
example (d : Datum ιA ιB ιC) :
    marginalAB (recover d) = d.sigma ↔ IsStarNormal (Theta d) :=
  marginalAB_recover_iff_isStarNormal d

/-- Round trip: a normal datum is the datum of its own reconstruction. -/
example (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d)) :
    Anamnesis.compare (recover d) = d :=
  compare_recover d h

/-- Round trip: a Markov state is the reconstruction of its own datum. -/
example {ρ : Density (ιA × ιB × ιC)} (h : Markov ρ) : recover (Anamnesis.compare ρ) = ρ :=
  recover_compare h

/-- A normal datum reconstructs to an operational Markov state. -/
example (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d)) : Markov (recover d) :=
  markov_recover d h

/-- The Markov completions of a datum are the completions that are Markov states. -/
example (d : Datum ιA ιB ιC) :
    MarkovCompletion d = {ρ : Completion d // Markov ρ.val} :=
  rfl

/-- Every Markov completion is the reconstruction. -/
example (d : Datum ιA ιB ιC) (ρ : MarkovCompletion d) : ρ.val.val = recover d :=
  markovCompletion_val_eq_recover d ρ

/-- A datum has at most one Markov completion, whether or not it has one. -/
example (d : Datum ιA ιB ιC) : Subsingleton (MarkovCompletion d) :=
  markovCompletion_subsingleton d

/-- It has one exactly when its recovery operator is normal. -/
example (d : Datum ιA ιB ιC) :
    Nonempty (MarkovCompletion d) ↔ IsStarNormal (Theta d) :=
  markovCompletion_nonempty_iff_isStarNormal d

/-- Equivalently, exactly one. -/
example (d : Datum ιA ιB ιC) :
    Nonempty (Unique (MarkovCompletion d)) ↔ IsStarNormal (Theta d) :=
  nonempty_unique_markovCompletion_iff d

/-- The central completion statement, pointwise. -/
example (d : Datum ιA ιB ιC) :
    (∃ ρ : Density (ιA × ιB × ιC), Anamnesis.compare ρ = d ∧ Markov ρ) ↔
      IsStarNormal (Theta d) :=
  exists_markov_completion_iff d

/-- Markov joint states correspond to data with a normal recovery operator. -/
noncomputable example :
    {ρ : Density (ιA × ιB × ιC) // Markov ρ}
      ≃ {d : Datum ιA ιB ιC // IsStarNormal (Theta d)} :=
  markovEquiv

/-- Its forward map is the actual comparison. -/
example (ρ : {ρ : Density (ιA × ιB × ιC) // Markov ρ}) :
    (markovEquiv ρ).val = Anamnesis.compare ρ.val :=
  markovEquiv_apply_coe ρ

/-- Its inverse is the actual reconstruction. -/
example (d : {d : Datum ιA ιB ιC // IsStarNormal (Theta d)}) :
    (markovEquiv.symm d).val = recover d.val :=
  markovEquiv_symm_apply_coe d

end Criterion

/-! ## The entropy gap -/

section EntropyGap

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The reconstruction of a normal datum has vanishing conditional mutual information. -/
example (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d)) : cmi (recover d) = 0 :=
  cmi_recover d h

/-- Over the whole ordinary completion fiber, the entropy deficit against the reconstruction
is the conditional mutual information. -/
example (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d)) (ρ : Completion d) :
    vonNeumannEntropy (recover d) - vonNeumannEntropy ρ.val = cmi ρ.val :=
  entropy_gap d h ρ

/-- So the reconstruction maximizes entropy on that fiber. -/
example (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d)) (ρ : Completion d) :
    vonNeumannEntropy ρ.val ≤ vonNeumannEntropy (recover d) :=
  entropy_le_recover d h ρ

/-- And is the unique maximizer. -/
example (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d)) (ρ : Completion d) :
    vonNeumannEntropy ρ.val = vonNeumannEntropy (recover d) ↔ ρ.val = recover d :=
  entropy_eq_recover_iff d h ρ

end EntropyGap

/-! ## The W-state separation -/

section WState

/-- The W state is the rank-one projection of the W vector. -/
example : Models.wState.val = Matrix.vecMulVec Models.wVector (star Models.wVector) :=
  Models.wState_val

/-- It is pure. -/
example : IsPure Models.wState :=
  Models.isPure_wState

/-- The common two-qubit marginal: `1/3` at `(00, 00)` and on the `01, 10` block. -/
example : Models.wMarginal.val = Matrix.of fun x y : Fin 2 × Fin 2 =>
    if (x = (0, 0) ∧ y = (0, 0)) ∨ (x.1 ≠ x.2 ∧ y.1 ≠ y.2) then (1 / 3 : ℂ) else 0 :=
  Models.wMarginal_val

/-- Both supplied observations of the W state are that matrix. -/
example : marginalAB Models.wState = Models.wMarginal ∧
    marginalBC Models.wState = Models.wMarginal :=
  ⟨Models.marginalAB_wState, Models.marginalBC_wState⟩

/-- The W datum supplies it as both observations. -/
example : Models.wDatum.sigma = Models.wMarginal ∧ Models.wDatum.tau = Models.wMarginal :=
  ⟨Models.wDatum_sigma, Models.wDatum_tau⟩

/-- The W state compares to the W datum. -/
example : Anamnesis.compare Models.wState = Models.wDatum :=
  Models.compare_wState

/-- The overlap state is `diag (2/3, 1/3)`. -/
example : gamma Models.wDatum = Matrix.diagonal ![(2 / 3 : ℂ), 1 / 3] :=
  Models.gamma_wDatum

/-- The square root of the common observation: `√3/3` at `(00, 00)` and `√6/6` on the `01, 10`
block, from the production `sqrt`. -/
example : sqrt Models.wMarginal.val = Matrix.of fun x y : Fin 2 × Fin 2 =>
    if x = (0, 0) ∧ y = (0, 0) then ((Real.sqrt 3 : ℂ) / 3)
    else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then ((Real.sqrt 6 : ℂ) / 6) else 0 :=
  Models.sqrt_wMarginal

/-- The pseudo-inverse square root of the overlap state is `diag (√6/2, √3)`, from the
production `invSqrt`. -/
example : invSqrt (gammaIsHermitian Models.wDatum)
    = Matrix.diagonal ![(Real.sqrt 6 : ℂ) / 2, (Real.sqrt 3 : ℂ)] :=
  Models.invSqrt_gamma_wDatum

/-- The first exact entry. -/
example :
    (Theta Models.wDatum * (Theta Models.wDatum)ᴴ) Models.wIndex001 Models.wIndex001 = 1 / 4 :=
  Models.Theta_mul_conjTranspose_wDatum_001

/-- The second exact entry. -/
example :
    ((Theta Models.wDatum)ᴴ * Theta Models.wDatum) Models.wIndex001 Models.wIndex001 = 1 / 6 :=
  Models.conjTranspose_mul_Theta_wDatum_001

/-- The two disagree, so the recovery operator is not normal. -/
example : ¬ IsStarNormal (Theta Models.wDatum) :=
  Models.not_isStarNormal_Theta_wDatum

/-- The ordinary completion fiber is nonempty: the W state completes its own datum. -/
example : Nonempty (Completion Models.wDatum) :=
  Models.nonempty_completion_wDatum

/-- The W state is not a Markov state. -/
example : ¬ Markov Models.wState :=
  Models.not_markov_wState

/-- Its conditional mutual information is nonzero. -/
example : cmi Models.wState ≠ 0 :=
  Models.cmi_wState_ne_zero

/-- The Markov subfiber of the W datum is empty. -/
example : IsEmpty (MarkovCompletion Models.wDatum) :=
  Models.w_markovCompletion_isEmpty

/-- The separation: a completed datum with no Markov completion. -/
example :
    Nonempty (Completion Models.wDatum) ∧ IsEmpty (MarkovCompletion Models.wDatum) :=
  Models.w_separation

end WState

/-! ## The diagonal specialization -/

section DiagonalSpecialization

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The overlap state of a diagonal datum is the diagonal of the common `B` marginal. -/
example (d : ClassicalDatum ιA ιB ιC) :
    gamma (diagonalDatum d) = Matrix.diagonal fun b => ((d.pAB.marginLeft.val b : ℝ) : ℂ) :=
  gamma_diagonalDatum d

/-- The recovery operator of a diagonal datum is diagonal, its entry the gluing formula before
squaring. -/
example (d : ClassicalDatum ιA ιB ιC) :
    Theta (diagonalDatum d) = Matrix.diagonal fun x : ιA × ιB × ιC =>
      ((Real.sqrt (d.pBC.val (x.2.1, x.2.2))
        * (if 0 < d.pAB.marginLeft.val x.2.1 then (Real.sqrt (d.pAB.marginLeft.val x.2.1))⁻¹
            else 0)
        * Real.sqrt (d.pAB.val (x.1, x.2.1)) : ℝ) : ℂ) :=
  Theta_diagonalDatum d

/-- The quantum reconstruction of an embedded classical datum is the embedded gluing, zero-mass
branch included. -/
example (d : ClassicalDatum ιA ιB ιC) :
    recover (diagonalDatum d) = diagonalEmbed (glue d) :=
  recover_diagonalDatum d

/-- Diagonal data always pass the normality test, whatever the rank of the overlap. -/
example (d : ClassicalDatum ιA ιB ιC) : IsStarNormal (Theta (diagonalDatum d)) :=
  isStarNormal_Theta_diagonalDatum d

/-- The embedded gluing of a classical datum is an operationally Markov state. -/
example (d : ClassicalDatum ιA ιB ιC) : Markov (diagonalEmbed (glue d)) :=
  markov_diagonalEmbed_glue d

/-- Reconstructing a diagonal state from its own observations gives the embedded gluing of its
classical observations. -/
example (p : Dist (ιA × ιB × ιC)) :
    recover (Anamnesis.compare (diagonalEmbed p)) = diagonalEmbed (glue (classicalCompare p)) :=
  recover_compare_diagonalEmbed p

/-- Classical conditional independence is operational Markovness of the diagonal embedding. -/
example (p : Dist (ιA × ιB × ιC)) : CondIndep p ↔ Markov (diagonalEmbed p) :=
  condIndep_iff_markov_diagonalEmbed p

/-- Conditional mutual information of a diagonal state vanishes exactly on conditionally
independent distributions. -/
example (p : Dist (ιA × ιB × ιC)) : cmi (diagonalEmbed p) = 0 ↔ CondIndep p :=
  cmi_diagonalEmbed_eq_zero_iff p

/-- The spectral entropy of a diagonal state is the Shannon entropy of the distribution, with
`0 log 0 = 0`. -/
example (p : Dist ι) : vonNeumannEntropy (diagonalEmbed p) = ∑ i, Real.negMulLog (p.val i) :=
  vonNeumannEntropy_diagonalEmbed p

end DiagonalSpecialization

/-! ## Transport under local unitaries -/

section TransportUnitary

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Conjugation of a state by a unitary. -/
example (U : Matrix.unitaryGroup ι ℂ) (ρ : Density ι) :
    (conjDensity U ρ).val = (U : Matrix ι ι ℂ) * ρ.val * star (U : Matrix ι ι ℂ) :=
  conjDensity_val U ρ

/-- Conjugation by a unitary is an equivalence of state spaces. -/
example (U : Matrix.unitaryGroup ι ℂ) : Density ι ≃ Density ι :=
  conjDensityEquiv U

/-- The unitary carrying a pair index is the Kronecker product of the two factors. -/
example (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ) :
    (pairUnitary U V : Matrix (ι × κ) (ι × κ) ℂ)
      = (U : Matrix ι ι ℂ) ⊗ₖ (V : Matrix κ κ ℂ) :=
  pairUnitary_coe U V

/-- Summing out the left factor is covariant under a product unitary. -/
example (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ) (σ : Density (ι × κ)) :
    traceLeftDensity (conjDensity (pairUnitary U V) σ) = conjDensity V (traceLeftDensity σ) :=
  traceLeftDensity_conjDensity U V σ

/-- Summing out the right factor is covariant under a product unitary. -/
example (U : Matrix.unitaryGroup ι ℂ) (V : Matrix.unitaryGroup κ ℂ) (σ : Density (ι × κ)) :
    traceRightDensity (conjDensity (pairUnitary U V) σ) = conjDensity U (traceRightDensity σ) :=
  traceRightDensity_conjDensity U V σ

/-- Von Neumann entropy is a unitary conjugation invariant. -/
example (U : Matrix.unitaryGroup ι ℂ) (ρ : Density ι) :
    vonNeumannEntropy (conjDensity U ρ) = vonNeumannEntropy ρ :=
  vonNeumannEntropy_conjDensity U ρ

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The local unitary is `U_A ⊗ (U_B ⊗ U_C)` on the right-associated joint index. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) :
    (localUnitary U V W : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ)
      = (U : Matrix ιA ιA ℂ) ⊗ₖ ((V : Matrix ιB ιB ℂ) ⊗ₖ (W : Matrix ιC ιC ℂ)) :=
  localUnitary_coe U V W

/-- The local unitary action on a joint state. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    (conjLocal U V W ρ).val
      = ((U : Matrix ιA ιA ℂ) ⊗ₖ ((V : Matrix ιB ιB ℂ) ⊗ₖ (W : Matrix ιC ιC ℂ))) * ρ.val
        * star ((U : Matrix ιA ιA ℂ) ⊗ₖ ((V : Matrix ιB ιB ℂ) ⊗ₖ (W : Matrix ιC ιC ℂ))) :=
  conjLocal_val U V W ρ

/-- The `AB` marginal square commutes. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    marginalAB (conjLocal U V W ρ) = conjDensity (pairUnitary U V) (marginalAB ρ) :=
  marginalAB_conjLocal U V W ρ

/-- The `BC` marginal square commutes. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    marginalBC (conjLocal U V W ρ) = conjDensity (pairUnitary V W) (marginalBC ρ) :=
  marginalBC_conjLocal U V W ρ

/-- The overlap marginal square commutes. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    marginalB (conjLocal U V W ρ) = conjDensity V (marginalB ρ) :=
  marginalB_conjLocal U V W ρ

/-- Conjugating a datum is Amalgam's transport of a compatible pair along the three
conjugations. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) :
    conjDatum U V W
      = Function.Pullback.congr (conjDensityEquiv (pairUnitary U V))
          (conjDensityEquiv (pairUnitary V W)) (conjDensityEquiv V)
          (traceLeftDensity_conjDensity U V) (traceRightDensity_conjDensity V W) :=
  conjDatum_eq_congr U V W

/-- The two observations of a conjugated datum are the conjugated observations. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    (conjDatum U V W d).sigma = conjDensity (pairUnitary U V) d.sigma
      ∧ (conjDatum U V W d).tau = conjDensity (pairUnitary V W) d.tau :=
  ⟨conjDatum_sigma U V W d, conjDatum_tau U V W d⟩

/-- The comparison square commutes: comparing a conjugated state gives the conjugated datum. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    Anamnesis.compare (conjLocal U V W ρ) = conjDatum U V W (Anamnesis.compare ρ) :=
  compare_conjLocal U V W ρ

/-- The recovery operator is equivariant. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    Theta (conjDatum U V W d)
      = (localUnitary U V W : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) * Theta d
        * star (localUnitary U V W : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ) :=
  Theta_conjDatum U V W d

/-- Normality of the recovery operator is a local unitary invariant. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    IsStarNormal (Theta (conjDatum U V W d)) ↔ IsStarNormal (Theta d) :=
  isStarNormal_Theta_conjDatum_iff U V W d

/-- The reconstruction of a conjugated datum is the conjugated reconstruction. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    recover (conjDatum U V W d) = conjLocal U V W (recover d) :=
  recover_conjDatum U V W d

/-- Conditional mutual information is a local unitary invariant. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    cmi (conjLocal U V W ρ) = cmi ρ :=
  cmi_conjLocal U V W ρ

/-- The Markov property is a local unitary invariant. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    Markov (conjLocal U V W ρ) ↔ Markov ρ :=
  markov_conjLocal_iff U V W ρ

/-- The completion fiber transports along a local unitary. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    Completion d ≃ Completion (conjDatum U V W d) :=
  completionCongr U V W d

/-- That transport is computed by the local unitary action. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) (ρ : Completion d) :
    ((completionCongr U V W d ρ : Completion (conjDatum U V W d)) :
        Density (ιA × ιB × ιC)) = conjLocal U V W ρ.val :=
  completionCongr_apply_coe U V W d ρ

/-- It restricts to the Markov subfiber. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) :
    MarkovCompletion d ≃ MarkovCompletion (conjDatum U V W d) :=
  markovCompletionCongr U V W d

/-- With the same computation law. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) (ρ : MarkovCompletion d) :
    ((markovCompletionCongr U V W d ρ).val.val : Density (ιA × ιB × ιC))
      = conjLocal U V W ρ.val.val :=
  markovCompletionCongr_apply_coe U V W d ρ

/-- The closing equivalence is natural in the local unitary. -/
example (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : {ρ : Density (ιA × ιB × ιC) // Markov ρ}) :
    (markovEquiv ⟨conjLocal U V W ρ.val,
        (markov_conjLocal_iff U V W ρ.val).mpr ρ.property⟩).val
      = conjDatum U V W (markovEquiv ρ).val :=
  markovEquiv_conjLocal U V W ρ

end TransportUnitary

/-! ## Transport under relabelling -/

section TransportReindex

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Relabelling a state along an equivalence of index types. -/
example (e : ι ≃ κ) (ρ : Density ι) :
    (reindexDensity e ρ).val = Matrix.reindex e e ρ.val :=
  reindexDensity_val e ρ

/-- Relabelling is an equivalence of state spaces. -/
example (e : ι ≃ κ) : Density ι ≃ Density κ :=
  reindexDensityEquiv e

/-- Relabelling preserves the von Neumann entropy. -/
example (e : ι ≃ κ) (ρ : Density ι) :
    vonNeumannEntropy (reindexDensity e ρ) = vonNeumannEntropy ρ :=
  vonNeumannEntropy_reindexDensity e ρ

variable {m n m' n' : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  [Fintype m'] [DecidableEq m'] [Fintype n'] [DecidableEq n']

/-- Summing out the left factor commutes with a product relabelling. -/
example (e₁ : m ≃ m') (e₂ : n ≃ n') (σ : Density (m × n)) :
    traceLeftDensity (reindexDensity (Equiv.prodCongr e₁ e₂) σ)
      = reindexDensity e₂ (traceLeftDensity σ) :=
  traceLeftDensity_reindexDensity e₁ e₂ σ

/-- Summing out the right factor commutes with a product relabelling. -/
example (e₁ : m ≃ m') (e₂ : n ≃ n') (σ : Density (m × n)) :
    traceRightDensity (reindexDensity (Equiv.prodCongr e₁ e₂) σ)
      = reindexDensity e₁ (traceRightDensity σ) :=
  traceRightDensity_reindexDensity e₁ e₂ σ

variable {ιA ιB ιC ιA' ιB' ιC' : Type}
  [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC]
  [Fintype ιA'] [DecidableEq ιA'] [Fintype ιB'] [DecidableEq ιB'] [Fintype ιC'] [DecidableEq ιC']

/-- A local relabelling acts componentwise on the right-associated joint index. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (a : ιA) (b : ιB) (c : ιC) :
    localEquiv eA eB eC (a, b, c) = (eA a, eB b, eC c) :=
  localEquiv_apply eA eB eC a b c

/-- Local relabelling of a joint state. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (ρ : Density (ιA × ιB × ιC)) :
    (reindexLocal eA eB eC ρ).val
      = Matrix.reindex (localEquiv eA eB eC) (localEquiv eA eB eC) ρ.val :=
  reindexLocal_val eA eB eC ρ

/-- The two observations of a relabelled datum are the relabelled observations. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (d : Datum ιA ιB ιC) :
    (reindexDatum eA eB eC d).sigma = reindexDensity (Equiv.prodCongr eA eB) d.sigma
      ∧ (reindexDatum eA eB eC d).tau = reindexDensity (Equiv.prodCongr eB eC) d.tau :=
  ⟨reindexDatum_sigma eA eB eC d, reindexDatum_tau eA eB eC d⟩

/-- The `AB` marginal square commutes. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (ρ : Density (ιA × ιB × ιC)) :
    marginalAB (reindexLocal eA eB eC ρ) = reindexDensity (eA.prodCongr eB) (marginalAB ρ) :=
  marginalAB_reindexLocal eA eB eC ρ

/-- The `BC` marginal square commutes. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (ρ : Density (ιA × ιB × ιC)) :
    marginalBC (reindexLocal eA eB eC ρ) = reindexDensity (eB.prodCongr eC) (marginalBC ρ) :=
  marginalBC_reindexLocal eA eB eC ρ

/-- The overlap marginal square commutes. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (ρ : Density (ιA × ιB × ιC)) :
    marginalB (reindexLocal eA eB eC ρ) = reindexDensity eB (marginalB ρ) :=
  marginalB_reindexLocal eA eB eC ρ

/-- The comparison square commutes. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (ρ : Density (ιA × ιB × ιC)) :
    Anamnesis.compare (reindexLocal eA eB eC ρ)
      = reindexDatum eA eB eC (Anamnesis.compare ρ) :=
  compare_reindexLocal eA eB eC ρ

/-- The overlap state of a relabelled datum is the relabelled overlap state. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (d : Datum ιA ιB ιC) :
    gamma (reindexDatum eA eB eC d) = (gamma d).submatrix ⇑eB.symm ⇑eB.symm :=
  gamma_reindexDatum eA eB eC d

/-- The recovery operator is equivariant. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (d : Datum ιA ιB ιC) :
    Theta (reindexDatum eA eB eC d)
      = Matrix.reindex (localEquiv eA eB eC) (localEquiv eA eB eC) (Theta d) :=
  Theta_reindexDatum eA eB eC d

/-- Normality of the recovery operator is a relabelling invariant. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (d : Datum ιA ιB ιC) :
    IsStarNormal (Theta (reindexDatum eA eB eC d)) ↔ IsStarNormal (Theta d) :=
  isStarNormal_Theta_reindexDatum_iff eA eB eC d

/-- The reconstruction of a relabelled datum is the relabelled reconstruction. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (d : Datum ιA ιB ιC) :
    recover (reindexDatum eA eB eC d) = reindexLocal eA eB eC (recover d) :=
  recover_reindexDatum eA eB eC d

/-- Conditional mutual information is a relabelling invariant. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (ρ : Density (ιA × ιB × ιC)) :
    cmi (reindexLocal eA eB eC ρ) = cmi ρ :=
  cmi_reindexLocal eA eB eC ρ

/-- The Markov property is a relabelling invariant. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (ρ : Density (ιA × ιB × ιC)) :
    Markov (reindexLocal eA eB eC ρ) ↔ Markov ρ :=
  markov_reindexLocal_iff eA eB eC ρ

/-- The completion fiber transports along a local relabelling. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (d : Datum ιA ιB ιC) :
    Completion d ≃ Completion (reindexDatum eA eB eC d) :=
  completionReindex eA eB eC d

/-- That transport is computed by the local relabelling. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (d : Datum ιA ιB ιC)
    (ρ : Completion d) :
    (completionReindex eA eB eC d ρ : Density (ιA' × ιB' × ιC'))
      = reindexLocal eA eB eC ρ.val :=
  completionReindex_apply_coe eA eB eC d ρ

/-- It restricts to the Markov subfiber. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (d : Datum ιA ιB ιC) :
    MarkovCompletion d ≃ MarkovCompletion (reindexDatum eA eB eC d) :=
  markovCompletionReindex eA eB eC d

/-- With the same computation law. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (d : Datum ιA ιB ιC)
    (ρ : MarkovCompletion d) :
    ((markovCompletionReindex eA eB eC d ρ).val : Density (ιA' × ιB' × ιC'))
      = reindexLocal eA eB eC ρ.val.val :=
  markovCompletionReindex_apply_coe eA eB eC d ρ

/-- The closing equivalence is natural in local relabelling. -/
example (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC')
    (ρ : {ρ : Density (ιA × ιB × ιC) // Markov ρ}) :
    (markovEquiv ⟨reindexLocal eA eB eC ρ.val,
        (markov_reindexLocal_iff eA eB eC ρ.val).mpr ρ.property⟩).val
      = reindexDatum eA eB eC (markovEquiv ρ).val :=
  markovEquiv_reindexLocal eA eB eC ρ

end TransportReindex

/-! ## The fair-bit controls -/

section FairBitControls

/-- The reconstruction of the fair-bit datum is the diagonal embedding of the independent
control. -/
example : recover Models.fairDatum = diagonalEmbed Models.indep :=
  Models.recover_fairDatum

/-- The fair-bit datum passes the normality test, despite its rank-deficient overlap. -/
example : IsStarNormal (Theta Models.fairDatum) :=
  Models.isStarNormal_Theta_fairDatum

/-- The reconstruction carries the supplied `AB` observation. -/
example : marginalAB (recover Models.fairDatum) = Models.fairDatum.sigma :=
  Models.marginalAB_recover_fairDatum

/-- The reconstruction carries the supplied `BC` observation. -/
example : marginalBC (recover Models.fairDatum) = Models.fairDatum.tau :=
  Models.marginalBC_recover_fairDatum

/-- The reconstruction is an operationally Markov state. -/
example : Markov (recover Models.fairDatum) :=
  Models.markov_recover_fairDatum

/-- The fair-bit datum has exactly one Markov completion. -/
example : Nonempty (Unique (MarkovCompletion Models.fairDatum)) :=
  Models.fair_markovCompletion_unique

/-- Control 3 conjoined, with the singular-support certificate kept visible. -/
example :
    IsStarNormal (Theta Models.fairDatum) ∧ ¬ (gamma Models.fairDatum).PosDef
      ∧ recover Models.fairDatum = diagonalEmbed Models.indep
      ∧ marginalAB (recover Models.fairDatum) = Models.fairDatum.sigma
      ∧ marginalBC (recover Models.fairDatum) = Models.fairDatum.tau
      ∧ Markov (recover Models.fairDatum)
      ∧ Nonempty (Unique (MarkovCompletion Models.fairDatum)) :=
  Models.fair_control

/-- The support branch of the recovery channel, exercised on the same datum. -/
example :
    Models.outsideInput ≠ 0 ∧ Models.outsideInput.trace = 1
      ∧ petzCandidate Models.fairDatum Models.outsideInput = 0
      ∧ petzChannel Models.fairDatum Models.outsideInput = Models.fairDatum.tau.val :=
  Models.fair_support_branch

/-- The diagonal embedding of the independent control is a Markov state. -/
example : Markov (diagonalEmbed Models.indep) :=
  Models.markov_diagonalEmbed_indep

/-- The diagonal embedding of the correlated control is not. -/
example : ¬ Markov (diagonalEmbed Models.corr) :=
  Models.not_markov_diagonalEmbed_corr

/-- The correlated control has nonzero conditional mutual information. -/
example : cmi (diagonalEmbed Models.corr) ≠ 0 :=
  Models.cmi_diagonalEmbed_corr_ne_zero

/-- Reconstructing from the observations of the correlated control returns the independent
control. -/
example : recover (Anamnesis.compare (diagonalEmbed Models.corr)) = diagonalEmbed Models.indep :=
  Models.recover_compare_diagonalEmbed_corr

/-- Control 4 conjoined: two distinct joint states supply the same observations, exactly one is
Markov, and reconstruction from those observations returns that one. -/
example :
    diagonalEmbed Models.indep ≠ diagonalEmbed Models.corr
      ∧ Anamnesis.compare (diagonalEmbed Models.indep)
        = Anamnesis.compare (diagonalEmbed Models.corr)
      ∧ Markov (diagonalEmbed Models.indep) ∧ ¬ Markov (diagonalEmbed Models.corr)
      ∧ recover (Anamnesis.compare (diagonalEmbed Models.corr)) = diagonalEmbed Models.indep :=
  Models.fair_selection

end FairBitControls

/-! ## The cat family -/

section CatFamily

/-- The cat state is pure. -/
example (p : unitInterval) : IsPure (Models.catState p) :=
  Models.isPure_catState p

/-- The cat state and the dephased mixture supply the same datum. -/
example (p : unitInterval) :
    Anamnesis.compare (Models.catState p)
      = Anamnesis.compare (diagonalEmbed (Models.catDist p)) :=
  Models.compare_catState p

/-- The cat datum passes the normality test. -/
example (p : unitInterval) : IsStarNormal (Theta (Models.catDatum p)) :=
  Models.isStarNormal_Theta_catDatum p

/-- The reconstruction of the cat datum is the dephased mixture. -/
example (p : unitInterval) :
    recover (Models.catDatum p) = diagonalEmbed (Models.catDist p) :=
  Models.recover_catDatum p

/-- The cat datum has exactly one Markov completion. -/
example (p : unitInterval) : Nonempty (Unique (MarkovCompletion (Models.catDatum p))) :=
  Models.cat_markovCompletion_unique p

/-- The conditional mutual information of the cat state is the binary entropy of its weight. -/
example (p : unitInterval) : cmi (Models.catState p) = Real.binEntropy p :=
  Models.cmi_catState p

/-- The cat state is Markov exactly at the endpoints. -/
example (p : unitInterval) : Markov (Models.catState p) ↔ (p : ℝ) = 0 ∨ (p : ℝ) = 1 :=
  Models.markov_catState_iff p

/-- Reconstruction returns the cat state exactly at the endpoints. -/
example (p : unitInterval) :
    recover (Models.catDatum p) = Models.catState p ↔ (p : ℝ) = 0 ∨ (p : ℝ) = 1 :=
  Models.recover_catDatum_eq_iff p

/-- The overlap of the cat vector with the reconstruction. -/
example (p : unitInterval) :
    star (Models.catVector p) ⬝ᵥ (recover (Models.catDatum p)).val *ᵥ Models.catVector p
      = (((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2 : ℝ) : ℂ) :=
  Models.catVector_recover_catVector p

/-- The same overlap as a trace pairing. -/
example (p : unitInterval) :
    ((recover (Models.catDatum p)).val * (Models.catState p).val).trace
      = (((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2 : ℝ) : ℂ) :=
  Models.trace_recover_mul_catState p

/-- The GHZ member has amplitude `1/√2` on `000` and `111`. -/
example (x : Bool × Bool × Bool) :
    Models.catVector Models.catHalf x
      = if x.1 = x.2.1 ∧ x.2.1 = x.2.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 :=
  Models.catVector_catHalf x

/-- The GHZ state has conditional mutual information `log 2` and is not Markov. -/
example : cmi Models.ghzState = Real.log 2 ∧ ¬ Markov Models.ghzState :=
  ⟨Models.cmi_ghzState, Models.not_markov_ghzState⟩

/-- Reconstruction from the GHZ observations and its overlap `1/2`. -/
example :
    recover (Models.catDatum Models.catHalf) = diagonalEmbed (Models.catDist Models.catHalf)
      ∧ star (Models.catVector Models.catHalf)
          ⬝ᵥ (recover (Models.catDatum Models.catHalf)).val *ᵥ Models.catVector Models.catHalf
          = 1 / 2 :=
  Models.recover_ghz

end CatFamily

/-! ## The five controls -/

section FiveControls

/-- Control 1: overlap agreement does not suffice, the Bell fiber is empty. -/
example : IsEmpty (Completion Models.bellDatum) :=
  Models.bell_completion_isEmpty

/-- Control 2: a nonempty fiber with an empty Markov subfiber. -/
example :
    Nonempty (Completion Models.wDatum) ∧ IsEmpty (MarkovCompletion Models.wDatum) :=
  Models.w_separation

/-- Control 3: a normal datum with a rank-deficient overlap and a unique Markov completion. -/
example :
    IsStarNormal (Theta Models.fairDatum) ∧ ¬ (gamma Models.fairDatum).PosDef
      ∧ recover Models.fairDatum = diagonalEmbed Models.indep
      ∧ marginalAB (recover Models.fairDatum) = Models.fairDatum.sigma
      ∧ marginalBC (recover Models.fairDatum) = Models.fairDatum.tau
      ∧ Markov (recover Models.fairDatum)
      ∧ Nonempty (Unique (MarkovCompletion Models.fairDatum)) :=
  Models.fair_control

/-- Control 4: that unique Markov completion does not determine the joint state. -/
example :
    diagonalEmbed Models.indep ≠ diagonalEmbed Models.corr
      ∧ Anamnesis.compare (diagonalEmbed Models.indep)
        = Anamnesis.compare (diagonalEmbed Models.corr)
      ∧ Markov (diagonalEmbed Models.indep) ∧ ¬ Markov (diagonalEmbed Models.corr)
      ∧ recover (Anamnesis.compare (diagonalEmbed Models.corr)) = diagonalEmbed Models.indep :=
  Models.fair_selection

/-- Control 5: along the cat family, the unique Markov completion of a pure joint state is its
dephasing, at conditional mutual information `Real.binEntropy p`. -/
example {p : unitInterval} (h₀ : 0 < (p : ℝ)) (h₁ : (p : ℝ) < 1) :
    Anamnesis.compare (Models.catState p) = Anamnesis.compare (diagonalEmbed (Models.catDist p))
      ∧ IsStarNormal (Theta (Models.catDatum p))
      ∧ recover (Models.catDatum p) = diagonalEmbed (Models.catDist p)
      ∧ Markov (recover (Models.catDatum p)) ∧ ¬ Markov (Models.catState p)
      ∧ recover (Models.catDatum p) ≠ Models.catState p
      ∧ cmi (Models.catState p) = Real.binEntropy p
      ∧ star (Models.catVector p) ⬝ᵥ (recover (Models.catDatum p)).val *ᵥ Models.catVector p
          = (((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2 : ℝ) : ℂ) :=
  Models.cat_selection h₀ h₁

end FiveControls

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
