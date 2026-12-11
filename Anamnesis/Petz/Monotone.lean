module

public import Anamnesis.Adjoint
public import Anamnesis.Channel
public import Anamnesis.Entropy
public import Anamnesis.Entropy.Integral
public import Anamnesis.Petz.Modular
public import Anamnesis.Petz.Transfer
public import Anamnesis.Quantum.Matrix
public import Anamnesis.Spectral
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Monotonicity of relative entropy and canonical Petz recovery

`Anamnesis.relEntropy_eq_integral` writes `S(ρ‖σ)` as a single scalar integral over `(0, ∞)` of
`Tr ρ / (1 + t) - Tr σ + t H_t(ρ‖σ)`, with `Anamnesis.resolventForm` the resolvent form of the
relative modular operator. Monotonicity of that form under a channel integrates to
`Anamnesis.relEntropy_map_le`, and in the equality case the nonnegative difference of the two
integrands has zero integral, so `Anamnesis.resolventForm_eq_of_relEntropy_eq` recovers equality of
the resolvent forms at every `t > 0`.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

open MeasureTheory

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {ρ σ : Matrix ι ι ℂ} {Φ : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ}

/-! ## The integral representation -/

section Integral

/-- The real part of the trace of a Hermitian matrix is the sum of its eigenvalues. -/
theorem trace_re_eq_sum_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    A.trace.re = ∑ i, hA.eigenvalues i := by
  have h : A.trace = ((∑ i, hA.eigenvalues i : ℝ) : ℂ) := by
    rw [hA.trace_eq_sum_eigenvalues, Complex.ofReal_sum]
    rfl
  rw [h, Complex.ofReal_re]

/-- The overlap weights vanish where the eigenvalue of `ρ` is nonzero and that of `σ` is zero. -/
theorem overlapWeight_vanishing (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ) :
    ∀ i j, hρ.1.eigenvalues i ≠ 0 → hσ.1.eigenvalues j = 0 → overlapWeight hρ.1 hσ.1 i j = 0 :=
  fun _ _ hi hj => overlapWeight_eq_zero hρ hσ (h.mul_supportProj hσ.1) hi hj

/-- The first moment of the weights in the left variable is `Tr ρ`. -/
theorem sum_overlapWeight_mul_left (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ∑ i, ∑ j, overlapWeight hρ.1 hσ.1 i j * hρ.1.eigenvalues i = ρ.trace.re := by
  rw [trace_re_eq_sum_eigenvalues hρ.1]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, sum_overlapWeight_right hρ.1 hσ.1 i, one_mul]

/-- The first moment of the weights in the right variable is `Tr σ`. -/
theorem sum_overlapWeight_mul_right (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) :
    ∑ i, ∑ j, overlapWeight hρ.1 hσ.1 i j * hσ.1.eigenvalues j = σ.trace.re := by
  rw [trace_re_eq_sum_eigenvalues hσ.1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, sum_overlapWeight_left hρ.1 hσ.1 j, one_mul]

/-- Relative entropy as the integral of the weighted kernel sum. -/
theorem relEntropy_eq_integral_logKernel (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : SuppLE ρ σ) :
    relEntropy ρ σ = ∫ t in Set.Ioi (0 : ℝ), ∑ i, ∑ j, overlapWeight hρ.1 hσ.1 i j
      * logKernel (hρ.1.eigenvalues i) (hσ.1.eigenvalues j) t := by
  rw [relEntropy_eq_sum hρ hσ]
  exact sum_mul_log_eq_integral _ _ _ (fun i => hρ.eigenvalues_nonneg i)
    (fun j => hσ.eigenvalues_nonneg j) (overlapWeight_vanishing hρ hσ h)

/-- The weighted kernel sum in closed form: two moments and the resolvent form. -/
theorem sum_logKernel_eq_resolventForm (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) {t : ℝ}
    (ht : 0 < t) :
    ∑ i, ∑ j, overlapWeight hρ.1 hσ.1 i j
        * logKernel (hρ.1.eigenvalues i) (hσ.1.eigenvalues j) t
      = ρ.trace.re / (1 + t) - σ.trace.re + t * resolventForm hσ.1 ρ t := by
  rw [sum_logKernel_eq (fun i => hρ.eigenvalues_nonneg i) (fun j => hσ.eigenvalues_nonneg j) ht,
    sum_overlapWeight_mul_left hρ hσ, sum_overlapWeight_mul_right hρ hσ,
    resolventForm_eq_resolventSum hρ hσ ht]

/-- The integral representation of relative entropy on a pair with support inclusion. -/
theorem relEntropy_eq_integral (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef) (h : SuppLE ρ σ) :
    relEntropy ρ σ = ∫ t in Set.Ioi (0 : ℝ),
      (ρ.trace.re / (1 + t) - σ.trace.re + t * resolventForm hσ.1 ρ t) := by
  rw [relEntropy_eq_integral_logKernel hρ hσ h]
  exact setIntegral_congr_fun measurableSet_Ioi
    fun _ ht => sum_logKernel_eq_resolventForm hρ hσ (Set.mem_Ioi.mp ht)

/-- The integrand of the integral representation is integrable on `(0, ∞)`. -/
theorem integrableOn_relEntropy_integrand (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : SuppLE ρ σ) :
    IntegrableOn (fun t : ℝ => ρ.trace.re / (1 + t) - σ.trace.re + t * resolventForm hσ.1 ρ t)
      (Set.Ioi 0) :=
  (integrableOn_sum_logKernel (fun i => hρ.eigenvalues_nonneg i)
      (fun j => hσ.eigenvalues_nonneg j) (overlapWeight_vanishing hρ hσ h)).congr_fun
    (fun _ ht => sum_logKernel_eq_resolventForm hρ hσ (Set.mem_Ioi.mp ht)) measurableSet_Ioi

end Integral

/-! ## Monotonicity and the equality case -/

section Monotone

/-- Lemma 12: monotonicity of relative entropy under every channel, on supports. -/
theorem relEntropy_map_le (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (h : SuppLE ρ σ) : relEntropy (Φ ρ) (Φ σ) ≤ relEntropy ρ σ := by
  have hΦρ : (Φ ρ).PosSemidef := hΦ.cp.posSemidef hρ
  have hΦσ : (Φ σ).PosSemidef := hΦ.cp.posSemidef hσ
  have hmap : SuppLE (Φ ρ) (Φ σ) := SuppLE.map (fun _ hM => hΦ.cp.posSemidef hM) hρ hσ h
  rw [relEntropy_eq_integral hΦρ hΦσ hmap, relEntropy_eq_integral hρ hσ h]
  refine setIntegral_mono_on (integrableOn_relEntropy_integrand hΦρ hΦσ hmap)
    (integrableOn_relEntropy_integrand hρ hσ h) measurableSet_Ioi fun t ht => ?_
  have ht' : (0 : ℝ) < t := Set.mem_Ioi.mp ht
  have htρ : (Φ ρ).trace.re = ρ.trace.re := by rw [hΦ.tp ρ]
  have htσ : (Φ σ).trace.re = σ.trace.re := by rw [hΦ.tp σ]
  show (Φ ρ).trace.re / (1 + t) - (Φ σ).trace.re + t * resolventForm hΦσ.1 (Φ ρ) t
    ≤ ρ.trace.re / (1 + t) - σ.trace.re + t * resolventForm hσ.1 ρ t
  rw [htρ, htσ]
  have hmono : t * resolventForm hΦσ.1 (Φ ρ) t ≤ t * resolventForm hσ.1 ρ t :=
    mul_le_mul_of_nonneg_left (resolventForm_map_le hΦ hρ hσ h ht') ht'.le
  linarith

/-- Lemma 13: equality forces equality of every resolvent form. -/
theorem resolventForm_eq_of_relEntropy_eq (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (h : SuppLE ρ σ)
    (heq : relEntropy (Φ ρ) (Φ σ) = relEntropy ρ σ) :
    ∀ t : ℝ, 0 < t →
      resolventForm (hΦ.cp.posSemidef hσ).1 (Φ ρ) t = resolventForm hσ.1 ρ t := by
  have hΦρ : (Φ ρ).PosSemidef := hΦ.cp.posSemidef hρ
  have hΦσ : (Φ σ).PosSemidef := hΦ.cp.posSemidef hσ
  have hmap : SuppLE (Φ ρ) (Φ σ) := SuppLE.map (fun _ hM => hΦ.cp.posSemidef hM) hρ hσ h
  have hA : ∑ i, ∑ j, overlapWeight hρ.1 hσ.1 i j * hρ.1.eigenvalues i
      = ∑ i, ∑ j, overlapWeight hΦρ.1 hΦσ.1 i j * hΦρ.1.eigenvalues i := by
    rw [sum_overlapWeight_mul_left hρ hσ, sum_overlapWeight_mul_left hΦρ hΦσ, hΦ.tp ρ]
  have hB : ∑ i, ∑ j, overlapWeight hρ.1 hσ.1 i j * hσ.1.eigenvalues j
      = ∑ i, ∑ j, overlapWeight hΦρ.1 hΦσ.1 i j * hΦσ.1.eigenvalues j := by
    rw [sum_overlapWeight_mul_right hρ hσ, sum_overlapWeight_mul_right hΦρ hΦσ, hΦ.tp σ]
  have hle : ∀ t : ℝ, 0 < t →
      resolventSum (overlapWeight hΦρ.1 hΦσ.1) hΦρ.1.eigenvalues hΦσ.1.eigenvalues t
        ≤ resolventSum (overlapWeight hρ.1 hσ.1) hρ.1.eigenvalues hσ.1.eigenvalues t := by
    intro t ht
    rw [← resolventForm_eq_resolventSum hΦρ hΦσ ht, ← resolventForm_eq_resolventSum hρ hσ ht]
    exact resolventForm_map_le hΦ hρ hσ h ht
  have hint : ∫ t in Set.Ioi (0 : ℝ), ∑ i, ∑ j, overlapWeight hρ.1 hσ.1 i j
        * logKernel (hρ.1.eigenvalues i) (hσ.1.eigenvalues j) t
      = ∫ t in Set.Ioi (0 : ℝ), ∑ i, ∑ j, overlapWeight hΦρ.1 hΦσ.1 i j
        * logKernel (hΦρ.1.eigenvalues i) (hΦσ.1.eigenvalues j) t := by
    rw [← relEntropy_eq_integral_logKernel hρ hσ h,
      ← relEntropy_eq_integral_logKernel hΦρ hΦσ hmap, heq]
  have hkey := resolventSum_eq_of_integral_eq (fun i => hρ.eigenvalues_nonneg i)
    (fun j => hσ.eigenvalues_nonneg j) (fun i => hΦρ.eigenvalues_nonneg i)
    (fun j => hΦσ.eigenvalues_nonneg j) (overlapWeight_vanishing hρ hσ h)
    (overlapWeight_vanishing hΦρ hΦσ hmap) hA hB hle hint
  intro t ht
  rw [resolventForm_eq_resolventSum hΦρ hΦσ ht, resolventForm_eq_resolventSum hρ hσ ht]
  exact (hkey t ht).symm

/-- Equality in monotonicity transfers the resolvent of the modular operator along the
contraction, at every positive parameter. -/
theorem resolvent_transfer_of_relEntropy_eq (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (h : SuppLE ρ σ)
    (heq : relEntropy (Φ ρ) (Φ σ) = relEntropy ρ σ) {t : ℝ} (ht : 0 < t) :
    (contraction Φ σ (hΦ.cp.posSemidef hσ).1)ᴴ
        *ᵥ ((Delta hσ.1 ρ + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt σ))
      = (Delta (hΦ.cp.posSemidef hσ).1 (Φ ρ) + (t : ℂ) • 1)⁻¹ *ᵥ vec (sqrt (Φ σ)) :=
  resolvent_transfer_of_eq hΦ hρ hσ h ht (resolventForm_eq_of_relEntropy_eq hΦ hρ hσ h heq t ht)

/-- Canonical Petz recovery: equality in monotonicity means the Petz map of `Φ` at `σ` returns
`ρ` from `Φ ρ`. -/
theorem petzMap_apply_eq_of_relEntropy_eq (hΦ : IsChannel Φ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) (h : SuppLE ρ σ)
    (heq : relEntropy (Φ ρ) (Φ σ) = relEntropy ρ σ) :
    petzMap Φ σ (hΦ.cp.posSemidef hσ).1 (Φ ρ) = ρ :=
  petzMap_apply_eq_of_resolvent hΦ hρ hσ h
    fun _ ht => resolvent_transfer_of_relEntropy_eq hΦ hρ hσ h heq ht

end Monotone

end Anamnesis
