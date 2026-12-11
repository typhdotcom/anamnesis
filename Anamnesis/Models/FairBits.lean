module

public import Amalgam.Core.Comparison
public import Anamnesis.Classical
public import Anamnesis.Comparison
public import Anamnesis.Diagonal
public import Anamnesis.Marginal
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.NormNum.Core

/-!
# The fair-bit control: equal observations, distinct joints

Two fair bits `A` and `C` and a constant `B`. The constant value is realized inside a
two-element `B`, so the value `true` carries no mass and the zero-mass branch of the classical
theory is actually exercised (`Anamnesis.Models.marginB_indep_true`).

* `Anamnesis.Models.indep` gives `A` and `C` independent fair bits.
* `Anamnesis.Models.corr` gives `A = C`, both fair.

They are distinct distributions with the same `AB` and `BC` marginals, so the classical
comparison is not injective. The first is conditionally independent and is the gluing of the
common observation datum; the second is not conditionally independent.

Embedding both diagonally transports the statement to the quantum comparison of
`Anamnesis/Comparison.lean`: `Anamnesis.Models.compare_diagonal_indep_eq_corr` and
`Anamnesis.Models.diagonalEmbed_indep_ne_corr` exhibit two distinct joint states with the same
supplied `AB` and `BC` observations, so `Anamnesis.compare` is not injective and the completion
fiber of that datum has at least two elements.

## What is and is not established

Established: two distinct joint distributions with the same supplied marginals, one classically
conditionally independent and one not, and their diagonal embeddings as two distinct joint
states with the same supplied quantum observations.

Not established here: nothing is claimed about operational quantum Markovness, Petz recovery,
entropy, or about any reconstruction map selecting one of the two states. Those are
established in other modules.
-/

@[expose] public section

namespace Anamnesis

namespace Models

/-- The independent control: `B` is constantly `false`, and `A`, `C` are independent fair bits.
The value `true` of `B` carries no mass. -/
noncomputable def indep : Dist (Bool × Bool × Bool) where
  val x := if x.2.1 then 0 else 1 / 4
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num

/-- The correlated control: `B` is constantly `false`, and `A`, `C` are fair bits with `A = C`.
The value `true` of `B` carries no mass. -/
noncomputable def corr : Dist (Bool × Bool × Bool) where
  val x := if x.2.1 then 0 else if x.1 = x.2.2 then 1 / 2 else 0
  nonneg x := by split_ifs <;> norm_num
  sum_eq_one := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num

/-- The independent control assigns `1/4` to every point with `B = false` and `0` elsewhere. -/
theorem indep_apply (a b c : Bool) :
    indep.val (a, b, c) = if b = false then 1 / 4 else 0 := by
  cases b <;> rfl

/-- The correlated control assigns `1/2` to every point with `B = false` and `A = C`, and `0`
elsewhere. -/
theorem corr_apply (a b c : Bool) :
    corr.val (a, b, c) = if b = false ∧ a = c then 1 / 2 else 0 := by
  cases b <;> cases a <;> cases c <;> norm_num [corr]

/-! ### The classical statements -/

/-- The two controls have the same `AB` observation. -/
theorem marginAB_indep_eq_corr : indep.marginAB = corr.marginAB := by
  ext x
  obtain ⟨a, b⟩ := x
  cases a <;> cases b <;> norm_num [Dist.marginAB, indep, corr, Fintype.sum_bool]

/-- The two controls have the same `BC` observation. -/
theorem marginBC_indep_eq_corr : indep.marginBC = corr.marginBC := by
  ext x
  obtain ⟨b, c⟩ := x
  cases b <;> cases c <;> norm_num [Dist.marginBC, indep, corr, Fintype.sum_bool]

/-- The two controls supply the same classical observation datum. -/
theorem classicalCompare_indep_eq_corr : classicalCompare indep = classicalCompare corr :=
  Function.Pullback.ext marginAB_indep_eq_corr marginBC_indep_eq_corr

/-- The two controls are nevertheless different distributions: they differ at `(false, false,
true)`, where the independent one has mass `1/4` and the correlated one has mass `0`. -/
theorem indep_ne_corr : indep ≠ corr := by
  intro h
  have hval : indep.val (false, false, true) = corr.val (false, false, true) := by rw [h]
  norm_num [indep, corr] at hval

/-- The `B` marginal of the independent control vanishes at `true`: the constant value of `B` is
realized inside a two-element index, so the zero-mass branch of the classical theory applies to
this datum. -/
theorem marginB_indep_true : indep.marginB.val true = 0 := by
  norm_num [Dist.marginB, indep, Fintype.sum_bool]

/-- The `B` marginal of the independent control is all of the mass at `false`. -/
theorem marginB_indep_false : indep.marginB.val false = 1 := by
  norm_num [Dist.marginB, indep, Fintype.sum_bool]

/-- The `B` marginal of the correlated control vanishes at `true` as well. -/
theorem marginB_corr_true : corr.marginB.val true = 0 := by
  norm_num [Dist.marginB, corr, Fintype.sum_bool]

/-- The independent control is conditionally independent. -/
theorem condIndep_indep : CondIndep indep := by
  intro a b c
  cases a <;> cases b <;> cases c <;>
    norm_num [indep, Dist.marginAB, Dist.marginBC, Dist.marginB, Fintype.sum_bool]

/-- The correlated control is not conditionally independent: at `a = b = c = false` its joint
mass `1/2` times the `B` mass `1` is `1/2`, while the product of the observations is
`(1/2) * (1/2) = 1/4`. -/
theorem not_condIndep_corr : ¬ CondIndep corr := by
  intro h
  have hfail := h false false false
  norm_num [corr, Dist.marginAB, Dist.marginBC, Dist.marginB, Fintype.sum_bool] at hfail

/-- The independent control is the conditionally independent completion of the common datum:
it is the gluing of its own observations. -/
theorem glue_compare_indep : glue (classicalCompare indep) = indep :=
  (condIndep_unique condIndep_indep _ rfl rfl).symm

/-- Gluing the common datum does not return the correlated control, since gluing returns the
independent one. -/
theorem glue_compare_corr_ne : glue (classicalCompare corr) ≠ corr := by
  rw [← classicalCompare_indep_eq_corr, glue_compare_indep]
  exact indep_ne_corr

/-- The classical comparison is not injective: two distinct joint distributions supply the same
observations. -/
theorem not_injective_classicalCompare :
    ¬ Function.Injective (classicalCompare (ιA := Bool) (ιB := Bool) (ιC := Bool)) :=
  fun h => indep_ne_corr (h classicalCompare_indep_eq_corr)

/-! ### Transport to the quantum comparison -/

/-- The diagonal embeddings of the two controls supply the same quantum observation datum: the
same `AB` state and the same `BC` state. -/
theorem compare_diagonal_indep_eq_corr :
    compare (diagonalEmbed indep) = compare (diagonalEmbed corr) :=
  compare_diagonalEmbed_eq_iff.mpr classicalCompare_indep_eq_corr

/-- The diagonal embeddings of the two controls are distinct joint states. -/
theorem diagonalEmbed_indep_ne_corr : diagonalEmbed indep ≠ diagonalEmbed corr :=
  diagonalEmbed_ne_iff.mpr indep_ne_corr

/-- The quantum comparison is not injective: two distinct joint states have the same supplied
`AB` and `BC` observations. This is marginal non-uniqueness only; no Markovness, recovery, or
entropy claim is made. -/
theorem not_injective_compare :
    ¬ Function.Injective (compare (ιA := Bool) (ιB := Bool) (ιC := Bool)) :=
  fun h => diagonalEmbed_indep_ne_corr (h compare_diagonal_indep_eq_corr)

/-- The observation datum shared by the two diagonal controls. -/
noncomputable abbrev fairDatum : Datum Bool Bool Bool := compare (diagonalEmbed indep)

/-- The shared datum is the diagonal embedding of the shared classical datum. -/
theorem fairDatum_eq : fairDatum = diagonalDatum (classicalCompare indep) :=
  compare_diagonalEmbed indep

/-- The shared datum has a completion, namely the diagonal embedding of the independent
control. -/
theorem nonempty_completion_fairDatum : Nonempty (Completion fairDatum) :=
  (nonempty_completion_iff fairDatum).mpr ⟨diagonalEmbed indep, rfl, rfl⟩

/-- The diagonal embedding of the correlated control also completes the shared datum. -/
theorem marginals_diagonalEmbed_corr :
    marginalAB (diagonalEmbed corr) = fairDatum.sigma ∧
      marginalBC (diagonalEmbed corr) = fairDatum.tau :=
  compare_eq_iff.mp compare_diagonal_indep_eq_corr.symm

/-- The diagonal embedding of the independent control, as a completion of the shared datum. -/
noncomputable def indepCompletion : Completion fairDatum :=
  ⟨diagonalEmbed indep, rfl⟩

/-- The diagonal embedding of the correlated control, as a completion of the same datum. -/
noncomputable def corrCompletion : Completion fairDatum :=
  ⟨diagonalEmbed corr, compare_diagonal_indep_eq_corr.symm⟩

/-- The two completions of the shared datum are distinct. -/
theorem indepCompletion_ne_corrCompletion : indepCompletion ≠ corrCompletion :=
  fun h => diagonalEmbed_indep_ne_corr (congrArg Subtype.val h)

/-- The two completions stay distinct under the identification of the completion fiber with the
subtype carrying both prescribed marginal equations. -/
theorem completion_equiv_indepCompletion_ne :
    completion_equiv fairDatum indepCompletion ≠ completion_equiv fairDatum corrCompletion :=
  fun h => indepCompletion_ne_corrCompletion ((completion_equiv fairDatum).injective h)

/-- The completion fiber of the shared datum has at least two elements: the diagonal embeddings
of the two controls are distinct joint states with the prescribed `AB` and `BC` observations.
Nothing is claimed here about which of them a reconstruction would produce. -/
theorem not_subsingleton_completion_fairDatum : ¬ Subsingleton (Completion fairDatum) := by
  rw [subsingleton_completion_iff]
  intro h
  exact diagonalEmbed_indep_ne_corr
    (h (diagonalEmbed indep) (diagonalEmbed corr) ⟨rfl, rfl⟩ marginals_diagonalEmbed_corr)

end Models

end Anamnesis
