module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The scalar integral representation of `x log x`

For `a, b ≥ 0` with `a ≠ 0 → b ≠ 0`,
`a (log a - log b) = ∫_0^∞ a (a - b) / ((1 + t)(a + b t)) dt`. The integrand is
`Anamnesis.logKernel a b`; it is `O(t⁻²)` at infinity, whereas the two pieces
`a/(1+t)` and `a b/(a + b t)` of which it is the difference are only `O(t⁻¹)`.

Weighted finite sums of kernels split as `Anamnesis.sum_logKernel_eq` into a `(1+t)⁻¹` term, a
constant, and `t` times `Anamnesis.resolventSum`. When two such sums have equal first moments and
equal integrals, and one resolvent sum dominates the other, the two resolvent sums agree at every
`t > 0` (`Anamnesis.resolventSum_eq_of_integral_eq`).
-/

@[expose] public section

namespace Anamnesis

open MeasureTheory Set Filter Topology

/-- The kernel whose integral over `(0, ∞)` is `a (log a - log b)`. -/
noncomputable def logKernel (a b t : ℝ) : ℝ := a * (a - b) / ((1 + t) * (a + b * t))

theorem logKernel_apply (a b t : ℝ) :
    logKernel a b t = a * (a - b) / ((1 + t) * (a + b * t)) := rfl

theorem logKernel_eq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {t : ℝ} (ht : 0 < t) :
    logKernel a b t = a / (1 + t) - b + t * (b ^ 2 / (a + b * t)) := by
  have ht1 : (1 : ℝ) + t ≠ 0 := by positivity
  rcases eq_or_lt_of_le (by positivity : (0 : ℝ) ≤ a + b * t) with h | h
  · have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    simp [logKernel_apply, ha0, hb0]
  · rw [logKernel_apply]
    have h' : a + b * t ≠ 0 := ne_of_gt h
    field_simp
    ring

theorem add_mul_pos {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : ¬(a = 0 ∧ b = 0)) {t : ℝ}
    (ht : 0 < t) : 0 < a + b * t := by
  rcases lt_or_eq_of_le ha with h | h
  · positivity
  · have hb0 : 0 < b := lt_of_le_of_ne hb fun h2 => hab ⟨h.symm, h2.symm⟩
    rw [← h]; positivity

theorem continuousOn_logKernel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ContinuousOn (logKernel a b) (Set.Ioi 0) := by
  by_cases hab : a = 0 ∧ b = 0
  · have h0 : logKernel a b = fun _ : ℝ => (0 : ℝ) := by
      funext t; simp [logKernel_apply, hab.1]
    rw [h0]; exact continuousOn_const
  · refine ContinuousOn.div continuousOn_const
      ((continuousOn_const.add continuousOn_id).mul
        (continuousOn_const.add (continuousOn_const.mul continuousOn_id))) ?_
    intro t ht
    have h1 := add_mul_pos ha hb hab (mem_Ioi.mp ht)
    have h2 : (0 : ℝ) < 1 + t := by have : (0 : ℝ) < t := ht; linarith
    exact mul_ne_zero (ne_of_gt h2) (ne_of_gt h1)

/-- `a (log (1 + t) - log (a + b t))`, an antiderivative of `Anamnesis.logKernel a b`. -/
noncomputable def logPrimitive (a b t : ℝ) : ℝ :=
  a * (Real.log (1 + t) - Real.log (a + b * t))

theorem hasDerivAt_logPrimitive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (logPrimitive a b) (logKernel a b t) t := by
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have habt : (0 : ℝ) < a + b * t := by positivity
  have h1 : HasDerivAt (fun s : ℝ => 1 + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => a + b * s) b t := by
    simpa using ((hasDerivAt_id t).const_mul b).const_add a
  refine (((h1.log (ne_of_gt h1t)).sub (h2.log (ne_of_gt habt))).const_mul a).congr_deriv ?_
  rw [logKernel_apply]
  field_simp
  ring

theorem tendsto_logPrimitive {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (logPrimitive a b) atTop (𝓝 (-(a * Real.log b))) := by
  have hq : Tendsto (fun t : ℝ => (t⁻¹ + 1) / (a * t⁻¹ + b)) atTop (𝓝 (1 / b)) := by
    have hnum : Tendsto (fun t : ℝ => t⁻¹ + 1) atTop (𝓝 1) := by
      simpa using tendsto_inv_atTop_zero.add (tendsto_const_nhds (x := (1 : ℝ)))
    have hden : Tendsto (fun t : ℝ => a * t⁻¹ + b) atTop (𝓝 b) := by
      simpa using (tendsto_const_nhds.mul tendsto_inv_atTop_zero).add
        (tendsto_const_nhds (x := b))
    exact hnum.div hden (ne_of_gt hb)
  have hlog : Tendsto (fun t : ℝ => Real.log ((t⁻¹ + 1) / (a * t⁻¹ + b))) atTop
      (𝓝 (Real.log (1 / b))) :=
    (Real.continuousAt_log (by positivity)).tendsto.comp hq
  have hfin : Tendsto (logPrimitive a b) atTop (𝓝 (a * Real.log (1 / b))) := by
    refine (hlog.const_mul a).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have h1t : (0 : ℝ) < 1 + t := by linarith
    have habt : (0 : ℝ) < a + b * t := by positivity
    have hq' : (t⁻¹ + 1) / (a * t⁻¹ + b) = (1 + t) / (a + b * t) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]
      field_simp
    rw [logPrimitive, hq', Real.log_div (ne_of_gt h1t) (ne_of_gt habt)]
  simpa [Real.log_div, hb.ne'] using hfin

theorem logKernel_nonneg {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hba : b ≤ a) :
    0 ≤ logKernel a b t := by
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have habt : (0 : ℝ) < a + b * t := by positivity
  rw [logKernel_apply]
  exact div_nonneg (by nlinarith) (by positivity)

theorem logKernel_nonpos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hab : a ≤ b) :
    logKernel a b t ≤ 0 := by
  have h1t : (0 : ℝ) < 1 + t := by linarith
  have habt : (0 : ℝ) < a + b * t := by positivity
  rw [logKernel_apply]
  exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity)

theorem integrableOn_logKernel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 → b ≠ 0) :
    MeasureTheory.IntegrableOn (logKernel a b) (Set.Ioi 0) := by
  rcases eq_or_lt_of_le ha with h | ha'
  · have h0 : logKernel a b = fun _ : ℝ => (0 : ℝ) := by
      funext t; simp [logKernel_apply, ← h]
    rw [h0]; simp
  · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm (hab (ne_of_gt ha')))
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (logPrimitive a b) (logKernel a b x) x :=
      fun x hx => hasDerivAt_logPrimitive ha' hb' hx
    rcases le_total b a with h | h
    · exact integrableOn_Ioi_deriv_of_nonneg' hderiv
        (fun x hx => logKernel_nonneg ha' hb' hx h) (tendsto_logPrimitive ha' hb')
    · exact integrableOn_Ioi_deriv_of_nonpos' hderiv
        (fun x hx => logKernel_nonpos ha' hb' hx h) (tendsto_logPrimitive ha' hb')

theorem integral_logKernel {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≠ 0 → b ≠ 0) :
    ∫ t in Set.Ioi 0, logKernel a b t = a * (Real.log a - Real.log b) := by
  rcases eq_or_lt_of_le ha with h | ha'
  · have h0 : logKernel a b = fun _ : ℝ => (0 : ℝ) := by
      funext t; simp [logKernel_apply, ← h]
    rw [h0, ← h]; simp
  · have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm (hab (ne_of_gt ha')))
    have hderiv : ∀ x ∈ Ici (0 : ℝ), HasDerivAt (logPrimitive a b) (logKernel a b x) x :=
      fun x hx => hasDerivAt_logPrimitive ha' hb' hx
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_logKernel ha hb hab)
      (tendsto_logPrimitive ha' hb')]
    simp [logPrimitive]
    ring

variable {ι κ : Type} [Fintype ι] [Fintype κ] {w : ι → κ → ℝ} {a : ι → ℝ} {b : κ → ℝ}

/-- The resolvent sum `Σ_{i,j} w i j · b_j² / (a_i + b_j t)`. -/
noncomputable def resolventSum {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → ℝ) (a : ι → ℝ)
    (b : κ → ℝ) (t : ℝ) : ℝ := ∑ i, ∑ j, w i j * (b j ^ 2 / (a i + b j * t))

theorem continuousOn_resolventTerm {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ContinuousOn (fun t : ℝ => y ^ 2 / (x + y * t)) (Set.Ioi 0) := by
  by_cases hxy : x = 0 ∧ y = 0
  · have h0 : (fun t : ℝ => y ^ 2 / (x + y * t)) = fun _ : ℝ => (0 : ℝ) := by
      funext t; simp [hxy.1, hxy.2]
    rw [h0]; exact continuousOn_const
  · exact ContinuousOn.div continuousOn_const
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
      fun t ht => ne_of_gt (add_mul_pos hx hy hxy (mem_Ioi.mp ht))

theorem continuousOn_resolventSum (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) :
    ContinuousOn (resolventSum w a b) (Set.Ioi 0) :=
  continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    (continuousOn_resolventTerm (ha i) (hb j)).const_smul (w i j)

theorem sum_logKernel_eq (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) {t : ℝ} (ht : 0 < t) :
    ∑ i, ∑ j, w i j * logKernel (a i) (b j) t
      = (∑ i, ∑ j, w i j * a i) / (1 + t) - (∑ i, ∑ j, w i j * b j)
        + t * resolventSum w a b t := by
  rw [resolventSum, Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [logKernel_eq (ha i) (hb j) ht]
  ring

omit [Fintype ι] [Fintype κ] in
theorem integrableOn_logKernel_term (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hw : ∀ i j, a i ≠ 0 → b j = 0 → w i j = 0) (i : ι) (j : κ) :
    MeasureTheory.IntegrableOn (fun t => w i j * logKernel (a i) (b j) t) (Set.Ioi 0) := by
  by_cases hwij : w i j = 0
  · simp [hwij]
  · exact (integrableOn_logKernel (ha i) (hb j) fun h1 h2 => hwij (hw i j h1 h2)).const_mul _

omit [Fintype ι] in
theorem integrableOn_logKernel_row (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hw : ∀ i j, a i ≠ 0 → b j = 0 → w i j = 0) (i : ι) :
    MeasureTheory.IntegrableOn (fun t => ∑ j, w i j * logKernel (a i) (b j) t) (Set.Ioi 0) :=
  integrable_finsetSum _ fun j _ => integrableOn_logKernel_term ha hb hw i j

theorem integrableOn_sum_logKernel (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hw : ∀ i j, a i ≠ 0 → b j = 0 → w i j = 0) :
    MeasureTheory.IntegrableOn (fun t => ∑ i, ∑ j, w i j * logKernel (a i) (b j) t)
      (Set.Ioi 0) :=
  integrable_finsetSum _ fun i _ => integrableOn_logKernel_row ha hb hw i

/-- Finite weighted sums of kernels: the weighted relative-entropy sum as an integral. -/
theorem sum_mul_log_eq_integral {ι κ : Type} [Fintype ι] [Fintype κ] (w : ι → κ → ℝ)
    (a : ι → ℝ) (b : κ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j)
    (hw : ∀ i j, a i ≠ 0 → b j = 0 → w i j = 0) :
    ∑ i, ∑ j, w i j * (a i * (Real.log (a i) - Real.log (b j)))
      = ∫ t in Set.Ioi 0, ∑ i, ∑ j, w i j * logKernel (a i) (b j) t := by
  rw [integral_finsetSum _ fun i _ => integrableOn_logKernel_row ha hb hw i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => integrableOn_logKernel_term ha hb hw i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hwij : w i j = 0
  · simp [hwij]
  · rw [integral_const_mul,
      integral_logKernel (ha i) (hb j) fun h1 h2 => hwij (hw i j h1 h2)]

/-- A nonnegative function continuous on `(0, ∞)` with vanishing integral vanishes there. -/
theorem eq_zero_of_integral_eq_zero {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Ioi 0))
    (hnn : ∀ t, 0 < t → 0 ≤ g t) (hint : MeasureTheory.IntegrableOn g (Set.Ioi 0))
    (h : ∫ t in Set.Ioi 0, g t = 0) : ∀ t, 0 < t → g t = 0 := by
  have hae : 0 ≤ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht using hnn t ht
  have hz := (integral_eq_zero_iff_of_nonneg_ae hae hint).mp h
  have heq := Measure.eqOn_open_of_ae_eq hz isOpen_Ioi hg continuous_zero.continuousOn
  intro t ht
  simpa using heq (mem_Ioi.mpr ht)

/-- Equality of the two integrals forces equality of the resolvent sums for every `t > 0`. -/
theorem resolventSum_eq_of_integral_eq {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι']
    [Fintype κ'] {w : ι → κ → ℝ} {a : ι → ℝ} {b : κ → ℝ} {w' : ι' → κ' → ℝ} {a' : ι' → ℝ}
    {b' : κ' → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (ha' : ∀ i, 0 ≤ a' i)
    (hb' : ∀ j, 0 ≤ b' j) (hw : ∀ i j, a i ≠ 0 → b j = 0 → w i j = 0)
    (hw' : ∀ i j, a' i ≠ 0 → b' j = 0 → w' i j = 0)
    (hA : ∑ i, ∑ j, w i j * a i = ∑ i, ∑ j, w' i j * a' i)
    (hB : ∑ i, ∑ j, w i j * b j = ∑ i, ∑ j, w' i j * b' j)
    (hle : ∀ t, 0 < t → resolventSum w' a' b' t ≤ resolventSum w a b t)
    (hint : ∫ t in Set.Ioi 0, ∑ i, ∑ j, w i j * logKernel (a i) (b j) t
      = ∫ t in Set.Ioi 0, ∑ i, ∑ j, w' i j * logKernel (a' i) (b' j) t) :
    ∀ t, 0 < t → resolventSum w a b t = resolventSum w' a' b' t := by
  set f : ℝ → ℝ := fun t => ∑ i, ∑ j, w i j * logKernel (a i) (b j) t with hf
  set f' : ℝ → ℝ := fun t => ∑ i, ∑ j, w' i j * logKernel (a' i) (b' j) t with hf'
  set g : ℝ → ℝ := fun t => t * (resolventSum w a b t - resolventSum w' a' b' t) with hgdef
  have hfg : Set.EqOn (fun t => f t - f' t) g (Set.Ioi 0) := by
    intro t ht
    have h1 : f t = (∑ i, ∑ j, w i j * a i) / (1 + t) - (∑ i, ∑ j, w i j * b j)
        + t * resolventSum w a b t := sum_logKernel_eq ha hb (mem_Ioi.mp ht)
    have h2 : f' t = (∑ i, ∑ j, w' i j * a' i) / (1 + t) - (∑ i, ∑ j, w' i j * b' j)
        + t * resolventSum w' a' b' t := sum_logKernel_eq ha' hb' (mem_Ioi.mp ht)
    simp only [hgdef, h1, h2, hA, hB]
    ring
  have hI : MeasureTheory.IntegrableOn f (Set.Ioi 0) := integrableOn_sum_logKernel ha hb hw
  have hI' : MeasureTheory.IntegrableOn f' (Set.Ioi 0) := integrableOn_sum_logKernel ha' hb' hw'
  have hgint : MeasureTheory.IntegrableOn g (Set.Ioi 0) :=
    (hI.sub hI').congr_fun hfg measurableSet_Ioi
  have hgzero : ∫ t in Set.Ioi 0, g t = 0 := by
    rw [← setIntegral_congr_fun measurableSet_Ioi hfg, integral_sub hI hI', hint, sub_self]
  have hcont : ContinuousOn g (Set.Ioi 0) :=
    continuousOn_id.mul ((continuousOn_resolventSum ha hb).sub
      (continuousOn_resolventSum ha' hb'))
  have hnn : ∀ t, 0 < t → 0 ≤ g t := fun t ht => mul_nonneg ht.le (sub_nonneg.mpr (hle t ht))
  intro t ht
  have hgt := eq_zero_of_integral_eq_zero hcont hnn hgint hgzero t ht
  simp only [hgdef] at hgt
  exact sub_eq_zero.mp ((mul_eq_zero.mp hgt).resolve_left (ne_of_gt ht))

end Anamnesis
