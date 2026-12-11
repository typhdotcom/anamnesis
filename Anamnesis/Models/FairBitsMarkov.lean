module

public import Anamnesis.Comparison
public import Anamnesis.Completion
public import Anamnesis.Diagonal
public import Anamnesis.Diagonal.Recovery
public import Anamnesis.Entropy
public import Anamnesis.Marginal
public import Anamnesis.Markov
public import Anamnesis.Models.FairBits
public import Anamnesis.Models.FairBitsRecovery
public import Anamnesis.Recovery
public import Anamnesis.Support
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The fair-bit controls: Markov completion, and what it fails to determine

Control 3. The fair-bit datum `Anamnesis.Models.fairDatum` is diagonal, so it passes the
normality test on a rank-deficient overlap: its reconstruction is the embedded independent
control, it carries the supplied `AB` and `BC` observations, it is a Markov state, and it is the
unique Markov completion (`Anamnesis.Models.fair_control`). The support branch of the recovery
channel is exercised on the same datum (`Anamnesis.Models.fair_support_branch`).

Control 4. The correlated control is a second completion of the same datum, is not Markov, and
has nonzero conditional mutual information. Reconstruction from the shared observations returns
the independent control, so a unique Markov completion does not determine the actual joint state
(`Anamnesis.Models.fair_selection`).
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

namespace Models

/-! ## Control 3: Markov completion on a rank-deficient overlap -/

/-- The reconstruction of the fair-bit datum is the diagonal embedding of the independent
control. -/
theorem recover_fairDatum : recover fairDatum = diagonalEmbed indep := by
  rw [fairDatum_eq, recover_diagonalDatum, glue_compare_indep]

/-- The fair-bit datum passes the normality test, despite its rank-deficient overlap. -/
theorem isStarNormal_Theta_fairDatum : IsStarNormal (Theta fairDatum) := by
  rw [fairDatum_eq]
  exact isStarNormal_Theta_diagonalDatum _

/-- The reconstruction carries the supplied `AB` observation. -/
theorem marginalAB_recover_fairDatum : marginalAB (recover fairDatum) = fairDatum.sigma :=
  (marginalAB_recover_iff_isStarNormal fairDatum).mpr isStarNormal_Theta_fairDatum

/-- The reconstruction carries the supplied `BC` observation. -/
theorem marginalBC_recover_fairDatum : marginalBC (recover fairDatum) = fairDatum.tau :=
  marginalBC_recover fairDatum

/-- The reconstruction of the fair-bit datum is an operationally Markov state. -/
theorem markov_recover_fairDatum : Markov (recover fairDatum) :=
  markov_recover fairDatum isStarNormal_Theta_fairDatum

/-- The fair-bit datum has exactly one Markov completion. -/
theorem fair_markovCompletion_unique : Nonempty (Unique (MarkovCompletion fairDatum)) :=
  (nonempty_unique_markovCompletion_iff fairDatum).mpr isStarNormal_Theta_fairDatum

/-- The diagonal embedding of the independent control is a Markov state. -/
theorem markov_diagonalEmbed_indep : Markov (diagonalEmbed indep) :=
  (condIndep_iff_markov_diagonalEmbed indep).mp condIndep_indep

/-- Control 3 conjoined, with the singular-support certificate kept visible. -/
theorem fair_control :
    IsStarNormal (Theta fairDatum) ∧ ¬ (gamma fairDatum).PosDef
      ∧ recover fairDatum = diagonalEmbed indep
      ∧ marginalAB (recover fairDatum) = fairDatum.sigma
      ∧ marginalBC (recover fairDatum) = fairDatum.tau
      ∧ Markov (recover fairDatum) ∧ Nonempty (Unique (MarkovCompletion fairDatum)) :=
  ⟨isStarNormal_Theta_fairDatum, gamma_fairDatum_not_posDef, recover_fairDatum,
    marginalAB_recover_fairDatum, marginalBC_recover_fairDatum, markov_recover_fairDatum,
    fair_markovCompletion_unique⟩

/-- The support branch: a nonzero unit-trace input outside `P_B` on which the support formula and
the full channel differ. -/
theorem fair_support_branch :
    outsideInput ≠ 0 ∧ outsideInput.trace = 1 ∧ petzCandidate fairDatum outsideInput = 0
      ∧ petzChannel fairDatum outsideInput = fairDatum.tau.val :=
  ⟨outsideInput_ne_zero, trace_outsideInput, petzCandidate_outsideInput,
    petzChannel_outsideInput⟩

/-! ## Control 4: uniqueness of the Markov completion does not determine the joint state -/

/-- The diagonal embedding of the correlated control is not a Markov state. -/
theorem not_markov_diagonalEmbed_corr : ¬ Markov (diagonalEmbed corr) :=
  fun h => not_condIndep_corr ((condIndep_iff_markov_diagonalEmbed corr).mpr h)

/-- The correlated control has strictly positive conditional mutual information. -/
theorem cmi_diagonalEmbed_corr_ne_zero : cmi (diagonalEmbed corr) ≠ 0 :=
  fun h => not_condIndep_corr ((cmi_diagonalEmbed_eq_zero_iff corr).mp h)

/-- Reconstructing from the observations of the correlated control returns the independent
control, not the state one started from. -/
theorem recover_compare_diagonalEmbed_corr :
    recover (compare (diagonalEmbed corr)) = diagonalEmbed indep := by
  rw [← compare_diagonal_indep_eq_corr]
  exact recover_fairDatum

/-- Control 4 conjoined: two distinct joint states supply the same observations, exactly one is
Markov, and reconstruction from those observations returns that one. -/
theorem fair_selection :
    diagonalEmbed indep ≠ diagonalEmbed corr
      ∧ compare (diagonalEmbed indep) = compare (diagonalEmbed corr)
      ∧ Markov (diagonalEmbed indep) ∧ ¬ Markov (diagonalEmbed corr)
      ∧ recover (compare (diagonalEmbed corr)) = diagonalEmbed indep :=
  ⟨diagonalEmbed_indep_ne_corr, compare_diagonal_indep_eq_corr, markov_diagonalEmbed_indep,
    not_markov_diagonalEmbed_corr, recover_compare_diagonalEmbed_corr⟩

end Models

end Anamnesis
