module

public import Anamnesis.Bridge
public import Anamnesis.Classical
public import Anamnesis.Comparison
public import Anamnesis.Completion
public import Anamnesis.Diagonal
public import Anamnesis.Entropy
public import Anamnesis.Extension
public import Anamnesis.Marginal
public import Anamnesis.Markov
public import Anamnesis.Quantum.Matrix
public import Anamnesis.Recovery
public import Anamnesis.State
public import Anamnesis.Support
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The diagonal specialization of the recovery layer

On a diagonal datum every operator of the recovery formula is diagonal, so
`Anamnesis.Theta_diagonalDatum` computes `Θ` entrywise and `Anamnesis.recover_diagonalDatum`
identifies the quantum reconstruction with the embedded classical gluing, zero-mass branch
included. A diagonal operator commutes with its adjoint, so the normality test of
`Anamnesis/Completion.lean` is passed by every diagonal datum
(`Anamnesis.isStarNormal_Theta_diagonalDatum`).

Consequently the classical and quantum notions of conditional independence agree:
`Anamnesis.condIndep_iff_markov_diagonalEmbed` and `Anamnesis.cmi_diagonalEmbed_eq_zero_iff`.
The entropy calibration `Anamnesis.vonNeumannEntropy_diagonalEmbed` identifies the spectral
entropy of a diagonal state with the Shannon entropy of the distribution.
-/

@[expose] public section

open Matrix
open scoped Kronecker MatrixOrder ComplexOrder

namespace Anamnesis

/-! ## Identity extensions of diagonal matrices -/

section Extensions

variable {ιA ιB ιC : Type} [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ιC]

/-- The `A` extension of a diagonal matrix is diagonal, with the `A` index ignored. -/
private theorem extA_diagonal (v : ιB × ιC → ℂ) :
    extA (ιA := ιA) (Matrix.diagonal v)
      = Matrix.diagonal fun x : ιA × ιB × ιC => v x.2 := by
  ext ⟨a, x⟩ ⟨a', y⟩
  simp only [extA_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  split_ifs with h₁ h₂ h₃ h₄ <;> simp_all

/-- The `B` extension of a diagonal matrix is diagonal, with only the `B` index read. -/
private theorem extB_diagonal (v : ιB → ℂ) :
    extB (ιA := ιA) (ιC := ιC) (Matrix.diagonal v)
      = Matrix.diagonal fun x : ιA × ιB × ιC => v x.2.1 := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [extB_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  split_ifs with h₁ h₂ h₃ h₄ <;> simp_all

/-- The `C` extension of a diagonal matrix is diagonal, with the `C` index ignored. -/
private theorem extC_diagonal (v : ιA × ιB → ℂ) :
    extC (ιC := ιC) (Matrix.diagonal v)
      = Matrix.diagonal fun x : ιA × ιB × ιC => v (x.1, x.2.1) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  simp only [extC_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  split_ifs with h₁ h₂ h₃ h₄ <;> simp_all

end Extensions

/-! ## The recovery operator of a diagonal datum -/

section Recovery

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The overlap state of a diagonal datum is the diagonal of the common `B` marginal. -/
theorem gamma_diagonalDatum (d : ClassicalDatum ιA ιB ιC) :
    gamma (diagonalDatum d) = Matrix.diagonal fun b => ((d.pAB.marginLeft.val b : ℝ) : ℂ) := by
  have h : gamma (diagonalDatum d) = (traceRightDensity (diagonalEmbed d.pBC)).val := rfl
  rw [h, traceRightDensity_diagonalEmbed, diagonalEmbed_val, ← d.overlap]

/-- The square root of the `BC` observation of a diagonal datum. -/
private theorem sqrt_tau_diagonalDatum (d : ClassicalDatum ιA ιB ιC) :
    sqrt (diagonalDatum d).tau.val
      = Matrix.diagonal fun x : ιB × ιC => ((Real.sqrt (d.pBC.val x) : ℝ) : ℂ) := by
  rw [diagonalDatum_tau, diagonalEmbed_val, sqrt_diagonal d.pBC.nonneg]

/-- The square root of the `AB` observation of a diagonal datum. -/
private theorem sqrt_sigma_diagonalDatum (d : ClassicalDatum ιA ιB ιC) :
    sqrt (diagonalDatum d).sigma.val
      = Matrix.diagonal fun x : ιA × ιB => ((Real.sqrt (d.pAB.val x) : ℝ) : ℂ) := by
  rw [diagonalDatum_sigma, diagonalEmbed_val, sqrt_diagonal d.pAB.nonneg]

/-- The pseudo-inverse square root of the overlap of a diagonal datum, with its zero-mass
branch. -/
private theorem invSqrt_gamma_diagonalDatum (d : ClassicalDatum ιA ιB ιC) :
    invSqrt (gammaIsHermitian (diagonalDatum d))
      = Matrix.diagonal fun b => ((if 0 < d.pAB.marginLeft.val b then
          (Real.sqrt (d.pAB.marginLeft.val b))⁻¹ else 0 : ℝ) : ℂ) := by
  have h : invSqrt (gammaIsHermitian (diagonalDatum d))
      = invSqrt (isHermitian_diagonal_ofReal fun b => d.pAB.marginLeft.val b) := by
    rw [invSqrt_def, invSqrt_def, gamma_diagonalDatum]
  rw [h, invSqrt_diagonal d.pAB.marginLeft.nonneg]

/-- The recovery operator of a diagonal datum is diagonal, with the entry read off the gluing
formula before squaring. -/
theorem Theta_diagonalDatum (d : ClassicalDatum ιA ιB ιC) :
    Theta (diagonalDatum d) = Matrix.diagonal fun x : ιA × ιB × ιC =>
      ((Real.sqrt (d.pBC.val (x.2.1, x.2.2))
        * (if 0 < d.pAB.marginLeft.val x.2.1 then (Real.sqrt (d.pAB.marginLeft.val x.2.1))⁻¹
            else 0)
        * Real.sqrt (d.pAB.val (x.1, x.2.1)) : ℝ) : ℂ) := by
  rw [Theta, sqrt_tau_diagonalDatum, invSqrt_gamma_diagonalDatum, sqrt_sigma_diagonalDatum,
    extA_diagonal, extB_diagonal, extC_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun x => by push_cast; ring)

omit [DecidableEq ιA] [DecidableEq ιB] [DecidableEq ιC] in
/-- The square of the diagonal entry of `Θ` is the gluing formula, on both branches. -/
private theorem sq_theta_entry (d : ClassicalDatum ιA ιB ιC) (a : ιA) (b : ιB) (c : ιC) :
    (Real.sqrt (d.pBC.val (b, c))
        * (if 0 < d.pAB.marginLeft.val b then (Real.sqrt (d.pAB.marginLeft.val b))⁻¹ else 0)
        * Real.sqrt (d.pAB.val (a, b)))
      * (Real.sqrt (d.pBC.val (b, c))
        * (if 0 < d.pAB.marginLeft.val b then (Real.sqrt (d.pAB.marginLeft.val b))⁻¹ else 0)
        * Real.sqrt (d.pAB.val (a, b)))
      = (glue d).val (a, b, c) := by
  rw [glue_apply]
  split_ifs with hb
  · have h₁ : Real.sqrt (d.pBC.val (b, c)) * Real.sqrt (d.pBC.val (b, c)) = d.pBC.val (b, c) :=
      Real.mul_self_sqrt (d.pBC.nonneg _)
    have h₂ : Real.sqrt (d.pAB.val (a, b)) * Real.sqrt (d.pAB.val (a, b)) = d.pAB.val (a, b) :=
      Real.mul_self_sqrt (d.pAB.nonneg _)
    have h₃ : (Real.sqrt (d.pAB.marginLeft.val b))⁻¹ * (Real.sqrt (d.pAB.marginLeft.val b))⁻¹
        = (d.pAB.marginLeft.val b)⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hb.le]
    calc Real.sqrt (d.pBC.val (b, c)) * (Real.sqrt (d.pAB.marginLeft.val b))⁻¹
            * Real.sqrt (d.pAB.val (a, b))
          * (Real.sqrt (d.pBC.val (b, c)) * (Real.sqrt (d.pAB.marginLeft.val b))⁻¹
            * Real.sqrt (d.pAB.val (a, b)))
        = Real.sqrt (d.pBC.val (b, c)) * Real.sqrt (d.pBC.val (b, c))
            * ((Real.sqrt (d.pAB.marginLeft.val b))⁻¹ * (Real.sqrt (d.pAB.marginLeft.val b))⁻¹)
            * (Real.sqrt (d.pAB.val (a, b)) * Real.sqrt (d.pAB.val (a, b))) := by ring
      _ = d.pAB.val (a, b) * d.pBC.val (b, c) / d.pAB.marginLeft.val b := by
          rw [h₁, h₂, h₃, div_eq_mul_inv]; ring
  · ring

/-- The quantum reconstruction of an embedded classical datum is the embedded gluing, including
the zero-mass branch. -/
theorem recover_diagonalDatum (d : ClassicalDatum ιA ιB ιC) :
    recover (diagonalDatum d) = diagonalEmbed (glue d) := by
  refine Density.ext ?_
  rw [recover_val, Theta_diagonalDatum, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal, diagonalEmbed_val]
  refine congrArg Matrix.diagonal (funext fun x => ?_)
  obtain ⟨a, b, c⟩ := x
  rw [Pi.star_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  exact congrArg Complex.ofReal (sq_theta_entry d a b c)

/-- Diagonal data always pass the normality test. -/
theorem isStarNormal_Theta_diagonalDatum (d : ClassicalDatum ιA ιB ιC) :
    IsStarNormal (Theta (diagonalDatum d)) := by
  refine ⟨?_⟩
  rw [commute_iff_eq, Matrix.star_eq_conjTranspose, Theta_diagonalDatum,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  exact congrArg Matrix.diagonal (funext fun _ => mul_comm _ _)

/-- The embedded gluing of a classical datum is an operationally Markov state. -/
theorem markov_diagonalEmbed_glue (d : ClassicalDatum ιA ιB ιC) :
    Markov (diagonalEmbed (glue d)) := by
  rw [← recover_diagonalDatum]
  exact markov_recover _ (isStarNormal_Theta_diagonalDatum d)

/-- Reconstructing a diagonal state from its own observations gives the embedded gluing of its
classical observations. -/
theorem recover_compare_diagonalEmbed (p : Dist (ιA × ιB × ιC)) :
    recover (compare (diagonalEmbed p)) = diagonalEmbed (glue (classicalCompare p)) := by
  rw [compare_diagonalEmbed, recover_diagonalDatum]

/-- Classical conditional independence is operational Markovness of the diagonal embedding. -/
theorem condIndep_iff_markov_diagonalEmbed (p : Dist (ιA × ιB × ιC)) :
    CondIndep p ↔ Markov (diagonalEmbed p) := by
  constructor
  · intro hp
    have h := markov_diagonalEmbed_glue (classicalCompare p)
    rwa [← glue_compare_of_condIndep hp] at h
  · intro hm
    have h := Markov.recover_compare hm
    rw [recover_compare_diagonalEmbed] at h
    rw [← diagonalEmbed_injective h]
    exact glue_condIndep _

/-- Conditional mutual information of a diagonal state vanishes exactly on conditionally
independent distributions. -/
theorem cmi_diagonalEmbed_eq_zero_iff (p : Dist (ιA × ιB × ιC)) :
    cmi (diagonalEmbed p) = 0 ↔ CondIndep p := by
  rw [← markov_iff_cmi_eq_zero, condIndep_iff_markov_diagonalEmbed]

end Recovery

/-! ## The entropy calibration -/

section Entropy

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The spectral entropy of a diagonal state is the Shannon entropy of the distribution, with
`0 log 0 = 0`. -/
theorem vonNeumannEntropy_diagonalEmbed (p : Dist ι) :
    vonNeumannEntropy (diagonalEmbed p) = ∑ i, Real.negMulLog (p.val i) := by
  have htr : ((diagonalEmbed p).val * matLog (diagonalEmbed p).val).trace
      = ((∑ i, p.val i * Real.log (p.val i) : ℝ) : ℂ) := by
    rw [diagonalEmbed_val, matLog_diagonal, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal,
      Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (Complex.ofReal_mul _ _).symm
  rw [vonNeumannEntropy_eq_neg_trace, htr, Complex.ofReal_re, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.negMulLog, neg_mul]

end Entropy

end Anamnesis
