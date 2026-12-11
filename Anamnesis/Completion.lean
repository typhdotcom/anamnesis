module

public import Anamnesis.Bridge
public import Anamnesis.Comparison
public import Anamnesis.Entropy
public import Anamnesis.Marginal
public import Anamnesis.Markov
public import Anamnesis.Recovery
public import Anamnesis.State
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Basic.Unique

/-!
# The conditional law, the Markov fiber, and the entropy gap

`Anamnesis.marginalAB_recover_iff_isStarNormal` is the conditional `AB` marginal law: the
reconstruction of a datum carries the supplied `AB` observation exactly when its recovery operator
is normal. `Anamnesis.MarkovCompletion` is the subfiber of Markov completions of a datum; it is a
subsingleton, and it is nonempty exactly under the same normality test, so
`Anamnesis.markovEquiv` identifies Markov states with normal data.

`Anamnesis.entropy_gap` measures every ordinary completion against the reconstruction: the entropy
deficit is the conditional mutual information, so `Anamnesis.recover d` maximizes entropy on the
fiber and `Anamnesis.entropy_eq_recover_iff` characterizes the maximizer.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-! ## The conditional `AB` marginal law -/

/-- The reconstruction carries the supplied `AB` observation exactly when `Θ_d` is normal. -/
theorem marginalAB_recover_iff_isStarNormal (d : Datum ιA ιB ιC) :
    marginalAB (recover d) = d.sigma ↔ IsStarNormal (Theta d) := by
  constructor
  · intro h
    have hcmp : compare (recover d) = d :=
      Datum.ext' ((sigma_compare (recover d)).trans h)
        ((tau_compare (recover d)).trans (marginalBC_recover d))
    have hnorm := Markov.isStarNormal (markov_recover_of_marginalAB d h)
    rwa [hcmp] at hnorm
  · intro h
    have hcomm : (Theta d)ᴴ * Theta d = Theta d * (Theta d)ᴴ := by
      have hs := h.star_comm_self.eq
      rwa [Matrix.star_eq_conjTranspose] at hs
    refine Density.val_injective ?_
    rw [marginalAB_val, recover_val, ← hcomm, traceC_conjTranspose_mul_Theta]

/-- A normal recovery operator makes the reconstruction a completion of its own datum. -/
theorem compare_recover (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d)) :
    compare (recover d) = d :=
  Datum.ext'
    ((sigma_compare (recover d)).trans ((marginalAB_recover_iff_isStarNormal d).mpr h))
    ((tau_compare (recover d)).trans (marginalBC_recover d))

/-- A normal recovery operator makes the reconstruction a Markov state. -/
theorem markov_recover (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d)) : Markov (recover d) :=
  markov_recover_of_marginalAB d ((marginalAB_recover_iff_isStarNormal d).mpr h)

/-- Every Markov state is the reconstruction of its own datum. -/
theorem recover_compare {ρ : Density (ιA × ιB × ιC)} (h : Markov ρ) : recover (compare ρ) = ρ :=
  Markov.recover_compare h

/-! ## The Markov completion fiber -/

/-- The Markov completions of a datum: the completions that are Markov states. -/
def MarkovCompletion (d : Datum ιA ιB ιC) : Type := {ρ : Completion d // Markov ρ.val}

/-- Every Markov completion is the reconstruction. -/
theorem markovCompletion_val_eq_recover (d : Datum ιA ιB ιC) (ρ : MarkovCompletion d) :
    ρ.val.val = recover d := by
  have h := Markov.recover_compare ρ.property
  rw [ρ.val.property] at h
  exact h.symm

/-- A datum has at most one Markov completion. -/
instance markovCompletion_subsingleton (d : Datum ιA ιB ιC) :
    Subsingleton (MarkovCompletion d) :=
  ⟨fun ρ σ => Subtype.ext (Subtype.ext ((markovCompletion_val_eq_recover d ρ).trans
    (markovCompletion_val_eq_recover d σ).symm))⟩

/-- A datum has a Markov completion exactly when its recovery operator is normal. -/
theorem markovCompletion_nonempty_iff_isStarNormal (d : Datum ιA ιB ιC) :
    Nonempty (MarkovCompletion d) ↔ IsStarNormal (Theta d) := by
  constructor
  · rintro ⟨ρ⟩
    have hnorm := Markov.isStarNormal ρ.property
    rwa [ρ.val.property] at hnorm
  · exact fun h => ⟨⟨⟨recover d, compare_recover d h⟩, markov_recover d h⟩⟩

/-- A datum has exactly one Markov completion exactly when its recovery operator is normal. -/
theorem nonempty_unique_markovCompletion_iff (d : Datum ιA ιB ιC) :
    Nonempty (Unique (MarkovCompletion d)) ↔ IsStarNormal (Theta d) := by
  refine ⟨fun hu => (markovCompletion_nonempty_iff_isStarNormal d).mp ?_, fun h => ?_⟩
  · obtain ⟨u⟩ := hu
    exact ⟨u.default⟩
  · obtain ⟨x⟩ := (markovCompletion_nonempty_iff_isStarNormal d).mpr h
    exact ⟨uniqueOfSubsingleton x⟩

/-! ## The closing equivalence -/

/-- Markov states and data with a normal recovery operator correspond, by `compare` one way and
`recover` the other. -/
noncomputable def markovEquiv :
    {ρ : Density (ιA × ιB × ιC) // Markov ρ} ≃ {d : Datum ιA ιB ιC // IsStarNormal (Theta d)} where
  toFun ρ := ⟨compare ρ.val, Markov.isStarNormal ρ.property⟩
  invFun d := ⟨recover d.val, markov_recover d.val d.property⟩
  left_inv ρ := Subtype.ext (Markov.recover_compare ρ.property)
  right_inv d := Subtype.ext (compare_recover d.val d.property)

@[simp]
theorem markovEquiv_apply_coe (ρ : {ρ : Density (ιA × ιB × ιC) // Markov ρ}) :
    (markovEquiv ρ).val = compare ρ.val :=
  rfl

@[simp]
theorem markovEquiv_symm_apply_coe (d : {d : Datum ιA ιB ιC // IsStarNormal (Theta d)}) :
    (markovEquiv.symm d).val = recover d.val :=
  rfl

/-- The pointwise form of the central completion statement. -/
theorem exists_markov_completion_iff (d : Datum ιA ιB ιC) :
    (∃ ρ : Density (ιA × ιB × ιC), compare ρ = d ∧ Markov ρ) ↔ IsStarNormal (Theta d) := by
  constructor
  · rintro ⟨ρ, hcmp, hmk⟩
    have hnorm := Markov.isStarNormal hmk
    rwa [hcmp] at hnorm
  · exact fun h => ⟨recover d, compare_recover d h, markov_recover d h⟩

/-! ## The entropy gap over the completion fiber -/

/-- Conditional mutual information depends on the joint state only through its datum and its own
entropy. -/
private theorem cmi_eq_of_compare {d : Datum ιA ιB ιC} {ρ : Density (ιA × ιB × ιC)}
    (h : compare ρ = d) :
    cmi ρ = vonNeumannEntropy d.sigma + vonNeumannEntropy d.tau
      - vonNeumannEntropy (traceLeftDensity d.sigma) - vonNeumannEntropy ρ := by
  obtain ⟨h1, h2⟩ := compare_eq_iff.mp h
  unfold cmi
  rw [h1, h2, show marginalB ρ = traceLeftDensity d.sigma from congrArg traceLeftDensity h1]

/-- The reconstruction of a datum with a normal recovery operator is Markov, hence has vanishing
conditional mutual information. -/
theorem cmi_recover (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d)) : cmi (recover d) = 0 :=
  Markov.cmi_eq_zero (markov_recover d h)

/-- The entropy gap: over the completion fiber the entropy deficit against the reconstruction is
the conditional mutual information. -/
theorem entropy_gap (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d)) (ρ : Completion d) :
    vonNeumannEntropy (recover d) - vonNeumannEntropy ρ.val = cmi ρ.val := by
  have hz := cmi_recover d h
  rw [cmi_eq_of_compare (compare_recover d h)] at hz
  rw [cmi_eq_of_compare ρ.property]
  linarith

/-- The reconstruction maximizes entropy on the completion fiber. -/
theorem entropy_le_recover (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d)) (ρ : Completion d) :
    vonNeumannEntropy ρ.val ≤ vonNeumannEntropy (recover d) := by
  have hgap := entropy_gap d h ρ
  have hnn := cmi_nonneg ρ.val
  linarith

/-- The maximizer is unique: a completion of maximal entropy is the reconstruction. -/
theorem entropy_eq_recover_iff (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d))
    (ρ : Completion d) :
    vonNeumannEntropy ρ.val = vonNeumannEntropy (recover d) ↔ ρ.val = recover d := by
  constructor
  · intro hE
    have hgap := entropy_gap d h ρ
    have hcmi : cmi ρ.val = 0 := by linarith
    have hrec := Markov.recover_compare (markov_of_cmi_eq_zero hcmi)
    rw [ρ.property] at hrec
    exact hrec.symm
  · intro hval
    rw [hval]

end Anamnesis
