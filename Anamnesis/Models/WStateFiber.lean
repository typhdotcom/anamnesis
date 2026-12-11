module

public import Anamnesis.Bridge
public import Anamnesis.Completion
public import Anamnesis.Comparison
public import Anamnesis.Entropy
public import Anamnesis.Markov
public import Anamnesis.Models.WState
public import Mathlib.Basic.IsEmpty.Basic

/-!
# The W fiber: a completed datum with no Markov completion

The W datum of `Anamnesis/Models/WState.lean` has a nonempty ordinary completion fiber and a
non-normal recovery operator, so `Anamnesis.Models.w_markovCompletion_isEmpty` empties its Markov
subfiber and `Anamnesis.Models.w_separation` separates the two fibers. The W state itself is not
Markov, and its conditional mutual information is nonzero.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

namespace Models

/-- The W state is not a Markov state: it would force its own recovery operator to be normal. -/
theorem not_markov_wState : ¬ Markov wState := by
  intro h
  have hnorm := Markov.isStarNormal h
  rw [compare_wState] at hnorm
  exact not_isStarNormal_Theta_wDatum hnorm

/-- The W state has strictly positive conditional mutual information. -/
theorem cmi_wState_ne_zero : cmi wState ≠ 0 :=
  fun h => not_markov_wState (markov_of_cmi_eq_zero h)

/-- The Markov subfiber of the W datum is empty. -/
theorem w_markovCompletion_isEmpty : IsEmpty (MarkovCompletion wDatum) :=
  not_nonempty_iff.mp fun h =>
    not_isStarNormal_Theta_wDatum ((markovCompletion_nonempty_iff_isStarNormal wDatum).mp h)

/-- The W separation: the datum is completed, yet no completion of it is Markov. -/
theorem w_separation :
    Nonempty (Completion wDatum) ∧ IsEmpty (MarkovCompletion wDatum) :=
  ⟨nonempty_completion_wDatum, w_markovCompletion_isEmpty⟩

end Models

end Anamnesis
