module

public import Amalgam.Core.Comparison
public import Anamnesis.Marginal
public import Anamnesis.State
public import Mathlib.Data.Set.Prod

/-!
# The marginal comparison and its completion fiber

The observation data of the reconstruction problem is a state on `ιA × ιB` and a state on
`ιB × ιC` whose `B` marginals agree. That is exactly a compatible pair for the span of the two
marginalization maps into `Density ιB`, so `Anamnesis.Datum` is mathlib's `Function.Pullback` of
those two maps, with the readable aliases `Anamnesis.Datum.sigma`, `Anamnesis.Datum.tau`, and
`Anamnesis.Datum.overlap` for the pullback's `fst`, `snd`, and `comm`.

A joint state on `ιA × ιB × ιC` supplies such a pair, because `Anamnesis.marginalB_eq` says its
two `B` marginals agree. `Anamnesis.compare` is the comparison map of that commuting square,
built by Amalgam's `Function.Pullback.lift`, so `Anamnesis.Completion` is literally a fiber of a
lift and Amalgam's fiber API applies verbatim:

* `Anamnesis.completion_equiv` identifies `Completion d` with the subtype of joint states
  satisfying both actual marginal equations, and
  `Anamnesis.completion_equiv_apply_coe` / `Anamnesis.completion_equiv_symm_apply_coe` show the
  identification leaves the underlying joint state alone;
* `Anamnesis.nonempty_completion_iff` and `Anamnesis.subsingleton_completion_iff` are the
  pointwise existence and uniqueness criteria for completions of a given datum.

Nothing here assumes invertibility, faithfulness, or full support, and nothing here asserts that
any particular datum has a completion: existence and uniqueness are the content of later
modules.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker

namespace Anamnesis

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- Overlap-agreeing observation data: a state on `ιA × ιB`, a state on `ιB × ιC`, and the
equation saying their `B` marginals coincide. This is the compatible-pair set of the span of the
two marginalization maps into `Density ιB`. -/
abbrev Datum (ιA ιB ιC : Type) [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
    [Fintype ιC] [DecidableEq ιC] :=
  Function.Pullback
    (traceLeftDensity : Density (ιA × ιB) → Density ιB)
    (traceRightDensity : Density (ιB × ιC) → Density ιB)

namespace Datum

/-- The supplied `AB` observation of a datum; the pullback's first projection. -/
abbrev sigma (d : Datum ιA ιB ιC) : Density (ιA × ιB) := d.fst

/-- The supplied `BC` observation of a datum; the pullback's second projection. -/
abbrev tau (d : Datum ιA ιB ιC) : Density (ιB × ιC) := d.snd

/-- The overlap agreement carried by a datum: the two supplied observations have the same `B`
marginal. This is the pullback's `comm`. -/
theorem overlap (d : Datum ιA ιB ιC) :
    traceLeftDensity d.sigma = traceRightDensity d.tau :=
  d.comm

/-- Data are determined by their two supplied observations. -/
theorem ext' {d e : Datum ιA ιB ιC} (h₁ : d.sigma = e.sigma) (h₂ : d.tau = e.tau) : d = e :=
  Function.Pullback.ext h₁ h₂

end Datum

/-- The comparison map: a joint state goes to the pair of its two supplied marginals, which is a
compatible pair by `Anamnesis.marginalB_eq`. -/
def compare : Density (ιA × ιB × ιC) → Datum ιA ιB ιC :=
  Function.Pullback.lift marginalAB marginalBC marginalB_eq

/-- `compare` is Amalgam's comparison map for the commuting square of the two marginalizations,
by definition rather than up to an unfolding. -/
theorem compare_eq_lift :
    (compare : Density (ιA × ιB × ιC) → Datum ιA ιB ιC) =
      Function.Pullback.lift marginalAB marginalBC marginalB_eq :=
  rfl

@[simp]
theorem sigma_compare (ρ : Density (ιA × ιB × ιC)) : (compare ρ).sigma = marginalAB ρ :=
  rfl

@[simp]
theorem tau_compare (ρ : Density (ιA × ιB × ιC)) : (compare ρ).tau = marginalBC ρ :=
  rfl

/-- A joint state compares to `d` exactly when both of its supplied marginals are the ones `d`
prescribes. -/
theorem compare_eq_iff {ρ : Density (ιA × ιB × ιC)} {d : Datum ιA ιB ιC} :
    compare ρ = d ↔ marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau :=
  Function.Pullback.lift_eq_iff

/-- The completion fiber of a datum: the joint states that compare to it. -/
abbrev Completion (d : Datum ιA ιB ιC) : Type :=
  {ρ : Density (ιA × ιB × ιC) // compare ρ = d}

/-- The completion fiber is the type of joint states carrying both prescribed marginal
equations. This is Amalgam's `Function.Pullback.fiberLiftEquiv` for the marginalization square,
and both marginal equations appear literally on the right. -/
def completion_equiv (d : Datum ιA ιB ιC) :
    Completion d ≃
      {ρ : Density (ιA × ιB × ιC) // marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau} :=
  Function.Pullback.fiberLiftEquiv (h := marginalB_eq) d

/-- `completion_equiv` leaves the underlying joint state unchanged. -/
@[simp]
theorem completion_equiv_apply_coe (d : Datum ιA ιB ιC) (ρ : Completion d) :
    (completion_equiv d ρ : Density (ιA × ιB × ιC)) = (ρ : Density (ιA × ιB × ιC)) :=
  rfl

/-- `completion_equiv.symm` leaves the underlying joint state unchanged. -/
@[simp]
theorem completion_equiv_symm_apply_coe (d : Datum ιA ιB ιC)
    (ρ : {ρ : Density (ιA × ιB × ιC) // marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau}) :
    ((completion_equiv d).symm ρ : Density (ιA × ιB × ιC)) = (ρ : Density (ιA × ιB × ιC)) :=
  rfl

/-- A datum has a completion exactly when some joint state has both prescribed marginals. -/
theorem nonempty_completion_iff (d : Datum ιA ιB ιC) :
    Nonempty (Completion d) ↔ ∃ ρ, marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau :=
  Function.Pullback.nonempty_fiber_lift_iff marginalB_eq d

/-- Completions of a datum are unique when they exist exactly when any two joint states with
both prescribed marginals coincide. -/
theorem subsingleton_completion_iff (d : Datum ιA ιB ιC) :
    Subsingleton (Completion d) ↔
      ∀ ρ σ : Density (ιA × ιB × ιC),
        marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau →
          marginalAB σ = d.sigma ∧ marginalBC σ = d.tau → ρ = σ :=
  Function.Pullback.subsingleton_fiber_lift_iff marginalB_eq d

/-- A datum has exactly one completion exactly when exactly one joint state has both prescribed
marginals. -/
theorem nonempty_unique_completion_iff (d : Datum ιA ιB ιC) :
    Nonempty (Unique (Completion d)) ↔
      ∃! ρ : Density (ιA × ιB × ιC), marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau :=
  Function.Pullback.nonempty_unique_fiber_lift_iff marginalB_eq d

/-- Every datum is completed exactly when the comparison is surjective. -/
theorem surjective_compare_iff :
    Function.Surjective (compare : Density (ιA × ιB × ιC) → Datum ιA ιB ιC) ↔
      ∀ σ : Density (ιA × ιB), ∀ τ : Density (ιB × ιC),
        traceLeftDensity σ = traceRightDensity τ →
          ∃ ρ, marginalAB ρ = σ ∧ marginalBC ρ = τ :=
  Function.Pullback.surjective_lift_iff marginalB_eq

/-- Completions are unique wherever they exist exactly when the comparison is injective. -/
theorem injective_compare_iff :
    Function.Injective (compare : Density (ιA × ιB × ιC) → Datum ιA ιB ιC) ↔
      ∀ ρ σ : Density (ιA × ιB × ιC),
        marginalAB ρ = marginalAB σ → marginalBC ρ = marginalBC σ → ρ = σ :=
  Function.Pullback.injective_lift_iff marginalB_eq

end Anamnesis
