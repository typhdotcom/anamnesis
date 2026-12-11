module

public import Anamnesis.Adjoint
public import Anamnesis.Bridge
public import Anamnesis.Classical
public import Anamnesis.Comparison
public import Anamnesis.Completion
public import Anamnesis.Diagonal
public import Anamnesis.Diagonal.Recovery
public import Anamnesis.Entropy
public import Anamnesis.Marginal
public import Anamnesis.Markov
public import Anamnesis.Pure
public import Anamnesis.Recovery
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.UnitInterval

/-!
# The cat family: reconstruction is not identification

For a weight `p ∈ [0, 1]`, `Anamnesis.Models.catState p` is the pure three-qubit state of
`√p |000⟩ + √(1 - p) |111⟩` on `Bool × Bool × Bool`, with `false` the first basis vector.
Its two supplied observations are diagonal: they are the observations of the dephased mixture
`Anamnesis.Models.catDist p`, weight `p` at `000` and `1 - p` at `111`
(`Anamnesis.Models.compare_catState`). The diagonal specialization then gives the whole recovery
picture.

* `Θ` is normal and the reconstruction is the dephased mixture,
  `Anamnesis.Models.recover_catDatum`; it is the unique Markov completion.
* `cmi (catState p) = Real.binEntropy p`, natural logarithm (`Anamnesis.Models.cmi_catState`),
  so the cat is Markov exactly at `p = 0` and `p = 1`, and for `0 < p < 1` reconstruction returns
  a state different from the one that produced the observations.
* The overlap `⟨ψ_p| recover (catDatum p) |ψ_p⟩` is `p² + (1 - p)²`.
* At `p = 1/2` the state is the GHZ state, with `cmi = log 2`.

The overlap state is `diag (p, 1 - p)`, of full rank for `0 < p < 1` and rank one at the
endpoints, where the same statements pass through the zero-mass branch.
-/

@[expose] public section

open Matrix

namespace Anamnesis

namespace Models

/-! ## The branch weights and the dephased mixture -/

/-- The branch weight: `p` on the `false` branch and `1 - p` on the `true` branch. -/
noncomputable def catWeight (p : unitInterval) (b : Bool) : ℝ := if b then 1 - (p : ℝ) else p

@[simp]
theorem catWeight_false (p : unitInterval) : catWeight p false = p := rfl

@[simp]
theorem catWeight_true (p : unitInterval) : catWeight p true = 1 - (p : ℝ) := rfl

theorem catWeight_nonneg (p : unitInterval) (b : Bool) : 0 ≤ catWeight p b := by
  cases b
  · exact unitInterval.nonneg p
  · exact unitInterval.one_sub_nonneg p

/-- The dephased cat: weight `p` at `000`, `1 - p` at `111`, and `0` elsewhere. -/
noncomputable def catDist (p : unitInterval) : Dist (Bool × Bool × Bool) where
  val x := if x.1 = x.2.1 ∧ x.2.1 = x.2.2 then catWeight p x.1 else 0
  nonneg x := by
    split_ifs
    · exact catWeight_nonneg p _
    · exact le_rfl
  sum_eq_one := by
    simp [Fintype.sum_prod_type]

theorem catDist_apply (p : unitInterval) (a b c : Bool) :
    (catDist p).val (a, b, c) = if a = b ∧ b = c then catWeight p a else 0 :=
  rfl

/-- The dephased cat is conditionally independent: each branch is determined by its `B` value. -/
theorem condIndep_catDist (p : unitInterval) : CondIndep (catDist p) := by
  intro a b c
  cases a <;> cases b <;> cases c <;>
    simp [catDist_apply, Dist.marginB_apply, Dist.marginAB_apply, Dist.marginBC_apply]

/-! ## The cat state -/

/-- The cat vector `√p |000⟩ + √(1 - p) |111⟩`. -/
noncomputable def catVector (p : unitInterval) : Bool × Bool × Bool → ℂ :=
  fun x => if x.1 = x.2.1 ∧ x.2.1 = x.2.2 then ((Real.sqrt (catWeight p x.1) : ℝ) : ℂ) else 0

@[simp]
private theorem sqrt_catWeight_mul (p : unitInterval) (b : Bool) :
    ((Real.sqrt (catWeight p b) : ℝ) : ℂ) * ((Real.sqrt (catWeight p b) : ℝ) : ℂ)
      = (catWeight p b : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (catWeight_nonneg p b)]

/-- The cat vector is a unit vector. -/
theorem catVector_norm (p : unitInterval) : star (catVector p) ⬝ᵥ catVector p = 1 := by
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fintype.sum_bool, catVector]
  simp [-catWeight_false, -catWeight_true]
  simp only [catWeight_true, catWeight_false]
  push_cast
  ring

/-- The cat state `|ψ_p⟩⟨ψ_p|`. -/
noncomputable def catState (p : unitInterval) : Density (Bool × Bool × Bool) :=
  Density.ofVector (catVector p) (catVector_norm p)

theorem catState_val (p : unitInterval) :
    (catState p).val = Matrix.vecMulVec (catVector p) (star (catVector p)) :=
  rfl

/-- The cat state is pure. -/
theorem isPure_catState (p : unitInterval) : IsPure (catState p) :=
  isPure_ofVector _ _

/-! ## Its observations are those of the dephased mixture -/

/-- The `AB` observation of the cat state is diagonal: that of the dephased mixture. -/
theorem marginalAB_catState (p : unitInterval) :
    marginalAB (catState p) = marginalAB (diagonalEmbed (catDist p)) := by
  rw [marginalAB_diagonalEmbed]
  refine Density.ext ?_
  rw [marginalAB_val, catState_val, diagonalEmbed_val]
  ext ⟨a, b⟩ ⟨a', b'⟩
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp [traceC_apply, Matrix.vecMulVec_apply, catVector,
      Dist.marginAB_apply, catDist_apply, -catWeight_false, -catWeight_true]

/-- The `BC` observation of the cat state is diagonal: that of the dephased mixture. -/
theorem marginalBC_catState (p : unitInterval) :
    marginalBC (catState p) = marginalBC (diagonalEmbed (catDist p)) := by
  rw [marginalBC_diagonalEmbed]
  refine Density.ext ?_
  rw [marginalBC_val, catState_val, diagonalEmbed_val]
  ext ⟨b, c⟩ ⟨b', c'⟩
  cases b <;> cases c <;> cases b' <;> cases c' <;>
    simp [traceA_apply, Matrix.vecMulVec_apply, catVector,
      Dist.marginBC_apply, catDist_apply, -catWeight_false, -catWeight_true]

theorem marginalB_catState (p : unitInterval) :
    marginalB (catState p) = marginalB (diagonalEmbed (catDist p)) := by
  rw [marginalB, marginalB, marginalAB_catState]

/-- The cat state and the dephased mixture supply the same datum. -/
theorem compare_catState (p : unitInterval) :
    compare (catState p) = compare (diagonalEmbed (catDist p)) :=
  Datum.ext' (by rw [sigma_compare, sigma_compare, marginalAB_catState])
    (by rw [tau_compare, tau_compare, marginalBC_catState])

/-- The datum supplied by the cat state. -/
noncomputable abbrev catDatum (p : unitInterval) : Datum Bool Bool Bool := compare (catState p)

/-! ## Reconstruction -/

/-- The cat datum passes the normality test. -/
theorem isStarNormal_Theta_catDatum (p : unitInterval) : IsStarNormal (Theta (catDatum p)) := by
  rw [catDatum, compare_catState, compare_diagonalEmbed]
  exact isStarNormal_Theta_diagonalDatum _

/-- The reconstruction of the cat datum is the dephased mixture. -/
theorem recover_catDatum (p : unitInterval) :
    recover (catDatum p) = diagonalEmbed (catDist p) := by
  rw [catDatum, compare_catState, recover_compare_diagonalEmbed,
    ← glue_compare_of_condIndep (condIndep_catDist p)]

/-- The dephased mixture is a Markov state. -/
theorem markov_recover_catDatum (p : unitInterval) : Markov (recover (catDatum p)) :=
  markov_recover _ (isStarNormal_Theta_catDatum p)

/-- The cat datum has exactly one Markov completion. -/
theorem cat_markovCompletion_unique (p : unitInterval) :
    Nonempty (Unique (MarkovCompletion (catDatum p))) :=
  (nonempty_unique_markovCompletion_iff _).mpr (isStarNormal_Theta_catDatum p)

/-! ## Entropy -/

/-- The conditional mutual information of the cat state is the binary entropy of its weight,
in natural logarithm. -/
theorem cmi_catState (p : unitInterval) : cmi (catState p) = Real.binEntropy p := by
  have hAB : vonNeumannEntropy (marginalAB (catState p)) = Real.binEntropy p := by
    rw [marginalAB_catState, marginalAB_diagonalEmbed, vonNeumannEntropy_diagonalEmbed,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [Fintype.sum_prod_type, Dist.marginAB_apply, catDist_apply]
    ring
  have hBC : vonNeumannEntropy (marginalBC (catState p)) = Real.binEntropy p := by
    rw [marginalBC_catState, marginalBC_diagonalEmbed, vonNeumannEntropy_diagonalEmbed,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [Fintype.sum_prod_type, Dist.marginBC_apply, catDist_apply]
    ring
  have hB : vonNeumannEntropy (marginalB (catState p)) = Real.binEntropy p := by
    rw [marginalB_catState, marginalB_diagonalEmbed, vonNeumannEntropy_diagonalEmbed,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp [Dist.marginB_apply, catDist_apply]
    ring
  rw [cmi, hAB, hBC, hB, vonNeumannEntropy_of_isPure _ (isPure_catState p)]
  ring

/-- The cat state is Markov exactly at the endpoints, where it is a product state. -/
theorem markov_catState_iff (p : unitInterval) :
    Markov (catState p) ↔ (p : ℝ) = 0 ∨ (p : ℝ) = 1 := by
  rw [markov_iff_cmi_eq_zero, cmi_catState, Real.binEntropy_eq_zero]

/-- Reconstruction returns the cat state exactly at the endpoints. -/
theorem recover_catDatum_eq_iff (p : unitInterval) :
    recover (catDatum p) = catState p ↔ (p : ℝ) = 0 ∨ (p : ℝ) = 1 := by
  rw [← markov_catState_iff]
  exact ⟨fun h => h ▸ markov_recover_catDatum p, recover_compare⟩

/-- For `0 < p < 1` the reconstruction is a different state from the cat. -/
theorem recover_catDatum_ne {p : unitInterval} (h₀ : 0 < (p : ℝ)) (h₁ : (p : ℝ) < 1) :
    recover (catDatum p) ≠ catState p := by
  rw [Ne, recover_catDatum_eq_iff]
  rintro (h | h)
  · exact h₀.ne' h
  · exact h₁.ne h

/-! ## The overlap with the reconstruction -/

/-- The overlap of the cat vector with the reconstruction is `p² + (1 - p)²`. -/
theorem catVector_recover_catVector (p : unitInterval) :
    star (catVector p) ⬝ᵥ (recover (catDatum p)).val *ᵥ catVector p
      = (((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2 : ℝ) : ℂ) := by
  rw [recover_catDatum, diagonalEmbed_val]
  simp only [dotProduct, Pi.star_apply, Matrix.mulVec_diagonal, Fintype.sum_prod_type,
    Fintype.sum_bool, catVector, catDist_apply]
  simp [-catWeight_false, -catWeight_true]
  linear_combination (norm := (simp only [catWeight_true, catWeight_false]; push_cast; ring))
    (catWeight p false : ℂ) * sqrt_catWeight_mul p false
    + (catWeight p true : ℂ) * sqrt_catWeight_mul p true

/-- The same overlap as the trace pairing of the two states. -/
theorem trace_recover_mul_catState (p : unitInterval) :
    ((recover (catDatum p)).val * (catState p).val).trace
      = (((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2 : ℝ) : ℂ) := by
  rw [catState_val, ← dotProduct_mulVec_eq_trace, catVector_recover_catVector]

/-- The cat family conjoined, for `0 < p < 1`. -/
theorem cat_selection {p : unitInterval} (h₀ : 0 < (p : ℝ)) (h₁ : (p : ℝ) < 1) :
    compare (catState p) = compare (diagonalEmbed (catDist p))
      ∧ IsStarNormal (Theta (catDatum p))
      ∧ recover (catDatum p) = diagonalEmbed (catDist p)
      ∧ Markov (recover (catDatum p)) ∧ ¬ Markov (catState p)
      ∧ recover (catDatum p) ≠ catState p
      ∧ cmi (catState p) = Real.binEntropy p
      ∧ star (catVector p) ⬝ᵥ (recover (catDatum p)).val *ᵥ catVector p
          = (((p : ℝ) ^ 2 + (1 - (p : ℝ)) ^ 2 : ℝ) : ℂ) :=
  ⟨compare_catState p, isStarNormal_Theta_catDatum p, recover_catDatum p,
    markov_recover_catDatum p,
    fun h => by rcases (markov_catState_iff p).mp h with h | h <;> linarith,
    recover_catDatum_ne h₀ h₁, cmi_catState p, catVector_recover_catVector p⟩

/-! ## The GHZ member -/

/-- The weight `1/2`. -/
noncomputable def catHalf : unitInterval := ⟨2⁻¹, by norm_num, by norm_num⟩

/-- The GHZ state `(|000⟩ + |111⟩)/√2`, the balanced cat. -/
noncomputable abbrev ghzState : Density (Bool × Bool × Bool) := catState catHalf

/-- The GHZ vector has amplitude `1/√2` on `000` and `111`. -/
theorem catVector_catHalf (x : Bool × Bool × Bool) :
    catVector catHalf x
      = if x.1 = x.2.1 ∧ x.2.1 = x.2.2 then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0 := by
  have h : ∀ b, catWeight catHalf b = 2⁻¹ := by
    intro b
    cases b
    · rfl
    · show 1 - (2⁻¹ : ℝ) = 2⁻¹
      norm_num
  simp only [catVector, h, Real.sqrt_inv]

/-- The GHZ state has conditional mutual information `log 2`. -/
theorem cmi_ghzState : cmi ghzState = Real.log 2 := by
  rw [cmi_catState]
  exact Real.binEntropy_two_inv

/-- The GHZ state is not Markov. -/
theorem not_markov_ghzState : ¬ Markov ghzState := by
  rw [markov_catState_iff]
  rintro (h | h) <;> norm_num [catHalf] at h

/-- Reconstruction from the GHZ observations is the even mixture of `000` and `111`, and its
overlap with the GHZ vector is `1/2`. -/
theorem recover_ghz :
    recover (catDatum catHalf) = diagonalEmbed (catDist catHalf)
      ∧ star (catVector catHalf) ⬝ᵥ (recover (catDatum catHalf)).val *ᵥ catVector catHalf
          = 1 / 2 := by
  refine ⟨recover_catDatum catHalf, ?_⟩
  rw [catVector_recover_catVector]
  norm_num [catHalf]

end Models

end Anamnesis
