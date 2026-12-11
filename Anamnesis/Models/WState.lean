module

public import Amalgam.Core.Comparison
public import Anamnesis.Comparison
public import Anamnesis.Extension
public import Anamnesis.Marginal
public import Anamnesis.Pure
public import Anamnesis.Quantum.Matrix
public import Anamnesis.Recovery
public import Anamnesis.State
public import Anamnesis.Support
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Star.SelfAdjoint
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# The W-state control: a completed datum whose recovery operator is not normal

The W state `|W⟩ = (|001⟩ + |010⟩ + |100⟩)/√3` on `Fin 2 × Fin 2 × Fin 2` supplies both
observations of `Anamnesis.Models.wDatum`: its two marginals are the same two-qubit state
`(1/3)[[1,0,0,0],[0,1,1,0],[0,1,1,0],[0,0,0,0]]`. So the datum is completed by the W state itself,
`Anamnesis.Models.compare_wState` and `Anamnesis.Models.nonempty_completion_wDatum`.

The exact certificate is read off the production definitions. The overlap state is
`γ_B = diag(2/3, 1/3)` with `Anamnesis.invSqrt` equal to `diag(√6/2, √3)`, and both observations
have `Anamnesis.sqrt` equal to `√3/3` at `00` and `√6/6` on the `01, 10` block. Substituting these
into `Anamnesis.Theta` gives `(Θ Θ*)[001,001] = 1/4` and `(Θ* Θ)[001,001] = 1/6`, so `Θ` is not
normal: `Anamnesis.Models.not_isStarNormal_Theta_wDatum`.

## What is and is not established

Established: a datum of the production `Anamnesis.Datum` type with a nonempty
`Anamnesis.Completion` fiber whose recovery operator fails the normality test, every entry coming
from `Anamnesis.sqrt`, `Anamnesis.invSqrt` and the identity extensions of
`Anamnesis/Extension.lean`.

Not established here: nothing about Markov completions, recovery channels, or entropy.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

namespace Models

/-! ### The two-qubit matrices of the W marginal -/

/-- The basis vector `|00⟩` on `Fin 2 × Fin 2`. -/
def e00 : Fin 2 × Fin 2 → ℂ := fun x => if x = (0, 0) then 1 else 0

/-- The unnormalized vector `|01⟩ + |10⟩` on `Fin 2 × Fin 2`. -/
def eSym : Fin 2 × Fin 2 → ℂ := fun x => if x.1 = x.2 then 0 else 1

/-- The matrix `r |00⟩⟨00| + s (|01⟩ + |10⟩)(⟨01| + ⟨10|)`. -/
noncomputable def wPair (r s : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (r : ℂ) • Matrix.vecMulVec e00 (star e00) + (s : ℂ) • Matrix.vecMulVec eSym (star eSym)

private theorem wPair_apply (r s : ℝ) (x y : Fin 2 × Fin 2) :
    wPair r s x y =
      if x = (0, 0) ∧ y = (0, 0) then (r : ℂ)
      else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then (s : ℂ) else 0 := by
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [wPair, e00, eSym, Matrix.vecMulVec_apply, Prod.ext_iff]

theorem wPair_posSemidef {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (wPair r s).PosSemidef :=
  ((Matrix.posSemidef_vecMulVec_self_star e00).smul (Complex.zero_le_real.mpr hr)).add
    ((Matrix.posSemidef_vecMulVec_self_star eSym).smul (Complex.zero_le_real.mpr hs))

private theorem wPair_mul (r s r' s' : ℝ) :
    wPair r s * wPair r' s' = wPair (r * r') (2 * (s * s')) := by
  ext x y
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [Matrix.mul_apply, wPair_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private theorem wPair_trace (r s : ℝ) : (wPair r s).trace = (r : ℂ) + 2 * (s : ℂ) := by
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, wPair_apply]
  ring

/-! ### The W state -/

/-- The amplitude `1/√3` of the W vector, as a complex number. -/
noncomputable def wAmp : ℂ := ((Real.sqrt 3)⁻¹ : ℝ)

private theorem wAmp_star : (starRingEnd ℂ) wAmp = wAmp := by
  simp [wAmp]

private theorem wAmp_mul : wAmp * wAmp = 1 / 3 := by
  rw [wAmp, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

/-- The W vector `(|001⟩ + |010⟩ + |100⟩)/√3` on `Fin 2 × Fin 2 × Fin 2`. -/
noncomputable def wVector : Fin 2 × Fin 2 × Fin 2 → ℂ :=
  fun x => if (x.1 : ℕ) + (x.2.1 : ℕ) + (x.2.2 : ℕ) = 1 then wAmp else 0

/-- The W vector is a unit vector. -/
theorem wVector_norm : star wVector ⬝ᵥ wVector = 1 := by
  simp only [dotProduct, Pi.star_apply, Fintype.sum_prod_type, Fin.sum_univ_two, wVector]
  norm_num [wAmp_star, wAmp_mul]

/-- The W state `|W⟩⟨W|` on `Fin 2 × Fin 2 × Fin 2`. -/
noncomputable def wState : Density (Fin 2 × Fin 2 × Fin 2) :=
  Density.ofVector wVector wVector_norm

/-- The W state is the rank-one projection of the W vector. -/
theorem wState_val : wState.val = Matrix.vecMulVec wVector (star wVector) :=
  rfl

/-- The W state is pure. -/
theorem isPure_wState : IsPure wState :=
  isPure_ofVector wVector wVector_norm

/-! ### The common two-qubit marginal -/

/-- The common two-qubit marginal `(1/3)[[1,0,0,0],[0,1,1,0],[0,1,1,0],[0,0,0,0]]` in the basis
`00, 01, 10, 11`, as a density. -/
noncomputable def wMarginal : Density (Fin 2 × Fin 2) where
  val := wPair (1 / 3) (1 / 3)
  posSemidef := wPair_posSemidef (by norm_num) (by norm_num)
  trace_eq_one := by rw [wPair_trace]; norm_num

private theorem wMarginal_val_wPair : wMarginal.val = wPair (1 / 3) (1 / 3) :=
  rfl

/-- The entries of the common two-qubit marginal: `1/3` at `(00, 00)` and on the `01, 10` block,
and `0` elsewhere. -/
theorem wMarginal_val : wMarginal.val = Matrix.of fun x y : Fin 2 × Fin 2 =>
    if (x = (0, 0) ∧ y = (0, 0)) ∨ (x.1 ≠ x.2 ∧ y.1 ≠ y.2) then (1 / 3 : ℂ) else 0 := by
  ext x y
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [wMarginal_val_wPair, wPair_apply]

/-- The `AB` observation supplied by the W state. -/
theorem marginalAB_wState : marginalAB wState = wMarginal := by
  refine Density.val_injective ?_
  rw [marginalAB_val, wMarginal_val_wPair]
  ext x y
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [traceC_apply, Fin.sum_univ_two, wState_val, Matrix.vecMulVec_apply, wVector,
      wPair_apply, wAmp_star, wAmp_mul]

/-- The `BC` observation supplied by the W state is the same two-qubit state. -/
theorem marginalBC_wState : marginalBC wState = wMarginal := by
  refine Density.val_injective ?_
  rw [marginalBC_val, wMarginal_val_wPair]
  ext x y
  obtain ⟨a, b⟩ := x
  obtain ⟨c, d⟩ := y
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [traceA_apply, Fin.sum_univ_two, wState_val, Matrix.vecMulVec_apply, wVector,
      wPair_apply, wAmp_star, wAmp_mul]

/-! ### The overlap state and the datum -/

/-- The eigenvalues `2/3, 1/3` of the common one-qubit marginal. -/
private noncomputable def wGammaVec : Fin 2 → ℝ := ![2 / 3, 1 / 3]

private theorem traceLeft_wMarginal :
    traceLeft wMarginal.val = Matrix.diagonal fun i => ((wGammaVec i : ℝ) : ℂ) := by
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    norm_num [Fin.sum_univ_two, wMarginal_val_wPair, wPair_apply, Matrix.diagonal_apply, wGammaVec]

private theorem traceRight_wMarginal :
    traceRight wMarginal.val = Matrix.diagonal fun i => ((wGammaVec i : ℝ) : ℂ) := by
  ext a a'
  fin_cases a <;> fin_cases a' <;>
    norm_num [Fin.sum_univ_two, wMarginal_val_wPair, wPair_apply, Matrix.diagonal_apply, wGammaVec]

/-- Both one-qubit marginals of the common two-qubit observation are `diag(2/3, 1/3)`, so the
pair is an overlap-agreeing datum. -/
theorem w_overlap : traceLeftDensity wMarginal = traceRightDensity wMarginal :=
  Density.ext (by rw [traceLeftDensity_val, traceRightDensity_val, traceLeft_wMarginal,
    traceRight_wMarginal])

/-- The W datum: the common two-qubit marginal as both the `AB` and the `BC` observation. -/
noncomputable def wDatum : Datum (Fin 2) (Fin 2) (Fin 2) :=
  Function.Pullback.mk wMarginal wMarginal w_overlap

@[simp]
theorem wDatum_sigma : wDatum.sigma = wMarginal :=
  rfl

@[simp]
theorem wDatum_tau : wDatum.tau = wMarginal :=
  rfl

/-- The W state compares to the W datum. -/
theorem compare_wState : compare wState = wDatum :=
  Datum.ext' ((sigma_compare wState).trans marginalAB_wState)
    ((tau_compare wState).trans marginalBC_wState)

/-- The completion fiber of the W datum is nonempty: the W state completes its own datum. -/
theorem nonempty_completion_wDatum : Nonempty (Completion wDatum) :=
  ⟨⟨wState, compare_wState⟩⟩

private theorem gamma_wDatum_ofReal :
    gamma wDatum = Matrix.diagonal fun i => ((wGammaVec i : ℝ) : ℂ) :=
  traceRight_wMarginal

/-- The overlap state of the W datum is `diag(2/3, 1/3)`. -/
theorem gamma_wDatum : gamma wDatum = Matrix.diagonal ![(2 / 3 : ℂ), 1 / 3] := by
  rw [gamma_wDatum_ofReal]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  fin_cases i <;> norm_num [wGammaVec]

/-! ### The exact square root of the two-qubit observation -/

private theorem sqrt_three_sq : Real.sqrt 3 * Real.sqrt 3 = 3 :=
  Real.mul_self_sqrt (by norm_num)

private theorem sqrt_six_sq : Real.sqrt 6 * Real.sqrt 6 = 6 :=
  Real.mul_self_sqrt (by norm_num)

private theorem sqrt_wMarginal_wPair :
    sqrt wMarginal.val = wPair (Real.sqrt 3 / 3) (Real.sqrt 6 / 6) := by
  have h3 : Real.sqrt 3 / 3 * (Real.sqrt 3 / 3) = 1 / 3 := by
    rw [div_mul_div_comm, sqrt_three_sq]; norm_num
  have h6 : 2 * (Real.sqrt 6 / 6 * (Real.sqrt 6 / 6)) = 1 / 3 := by
    rw [div_mul_div_comm, sqrt_six_sq]; norm_num
  refine sqrt_eq_of_mul_self (wPair_posSemidef (by positivity) (by positivity)) ?_
  rw [wPair_mul, h3, h6, wMarginal_val_wPair]

/-- The positive semidefinite square root of the common two-qubit marginal: `√3/3` at `(00, 00)`
and `√6/6` on the `01, 10` block. -/
theorem sqrt_wMarginal : sqrt wMarginal.val = Matrix.of fun x y : Fin 2 × Fin 2 =>
    if x = (0, 0) ∧ y = (0, 0) then ((Real.sqrt 3 : ℂ) / 3)
    else if x.1 ≠ x.2 ∧ y.1 ≠ y.2 then ((Real.sqrt 6 : ℂ) / 6) else 0 := by
  ext x y
  rw [sqrt_wMarginal_wPair, wPair_apply, Matrix.of_apply]
  split_ifs <;> push_cast <;> ring

/-! ### The exact pseudo-inverse square root of the overlap state -/

private theorem invSqrt_two_thirds : (Real.sqrt (2 / 3))⁻¹ = Real.sqrt 6 / 2 := by
  have hpos : (0 : ℝ) < Real.sqrt 6 := Real.sqrt_pos.mpr (by norm_num)
  have h : Real.sqrt (2 / 3) = Real.sqrt 6 / 3 := by
    rw [show (2 : ℝ) / 3 = Real.sqrt 6 / 3 * (Real.sqrt 6 / 3) by
      rw [div_mul_div_comm, sqrt_six_sq]; norm_num]
    exact Real.sqrt_mul_self (by positivity)
  rw [h, inv_div, div_eq_div_iff (ne_of_gt hpos) (by norm_num : (2 : ℝ) ≠ 0)]
  linarith [sqrt_six_sq]

private theorem invSqrt_one_third : (Real.sqrt (1 / 3))⁻¹ = Real.sqrt 3 := by
  have hpos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h : Real.sqrt (1 / 3) = Real.sqrt 3 / 3 := by
    rw [show (1 : ℝ) / 3 = Real.sqrt 3 / 3 * (Real.sqrt 3 / 3) by
      rw [div_mul_div_comm, sqrt_three_sq]; norm_num]
    exact Real.sqrt_mul_self (by positivity)
  rw [h, inv_div, eq_comm, eq_div_iff (ne_of_gt hpos)]
  linarith [sqrt_three_sq]

/-- The pseudo-inverse square root of the overlap state of the W datum is `diag(√6/2, √3)`. -/
theorem invSqrt_gamma_wDatum : invSqrt (gammaIsHermitian wDatum)
    = Matrix.diagonal ![(Real.sqrt 6 : ℂ) / 2, (Real.sqrt 3 : ℂ)] := by
  have hv : ∀ i, 0 ≤ wGammaVec i := fun i => by fin_cases i <;> norm_num [wGammaVec]
  rw [invSqrt_def, gamma_wDatum_ofReal, ← invSqrt_def (isHermitian_diagonal_ofReal wGammaVec),
    invSqrt_diagonal hv]
  refine congrArg Matrix.diagonal (funext fun i => ?_)
  fin_cases i
  · show ((if (0 : ℝ) < 2 / 3 then (Real.sqrt (2 / 3))⁻¹ else 0 : ℝ) : ℂ)
        = (Real.sqrt 6 : ℂ) / 2
    rw [ite_eq_left (by norm_num : (0 : ℝ) < 2 / 3), invSqrt_two_thirds, Complex.ofReal_div]
    norm_num
  · show ((if (0 : ℝ) < 1 / 3 then (Real.sqrt (1 / 3))⁻¹ else 0 : ℝ) : ℂ)
        = (Real.sqrt 3 : ℂ)
    rw [ite_eq_left (by norm_num : (0 : ℝ) < 1 / 3), invSqrt_one_third]

/-! ### The recovery operator of the W datum -/

private noncomputable def wS : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  wPair (Real.sqrt 3 / 3) (Real.sqrt 6 / 6)

private noncomputable def wD : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(Real.sqrt 6 : ℂ) / 2, (Real.sqrt 3 : ℂ)]

private theorem theta_wDatum : Theta wDatum = extA wS * extB wD * extC wS := by
  rw [Theta, show wDatum.tau.val = wMarginal.val from rfl,
    show wDatum.sigma.val = wMarginal.val from rfl, sqrt_wMarginal_wPair, invSqrt_gamma_wDatum]
  rfl

/-- The index `|001⟩`. -/
def wIndex001 : Fin 2 × Fin 2 × Fin 2 := (0, (0, 1))

private theorem sqrt_three_sq_complex : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
  rw [← Complex.ofReal_mul, sqrt_three_sq]
  norm_num

private theorem sqrt_six_sq_complex : (Real.sqrt 6 : ℂ) * (Real.sqrt 6 : ℂ) = 6 := by
  rw [← Complex.ofReal_mul, sqrt_six_sq]
  norm_num

/-- The `|001⟩` row of `Θ`: the value `√3/6` at `|001⟩`, `|010⟩` and `|100⟩`, and `0` elsewhere. -/
private theorem theta_row (y : Fin 2 × Fin 2 × Fin 2) :
    Theta wDatum wIndex001 y =
      if y = (0, 0, 1) ∨ y = (0, 1, 0) ∨ y = (1, 0, 0) then (Real.sqrt 3 : ℂ) / 6 else 0 := by
  obtain ⟨a, b, c⟩ := y
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [wIndex001, theta_wDatum, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      wS, wD, wPair_apply, Matrix.diagonal_apply] <;>
    linear_combination (Real.sqrt 3 : ℂ) / 36 * sqrt_six_sq_complex

/-- The `|001⟩` column of `Θ`: the value `√3/6` at `|001⟩` and `|010⟩`, and `0` elsewhere. -/
private theorem theta_col (x : Fin 2 × Fin 2 × Fin 2) :
    Theta wDatum x wIndex001 =
      if x = (0, 0, 1) ∨ x = (0, 1, 0) then (Real.sqrt 3 : ℂ) / 6 else 0 := by
  obtain ⟨a, b, c⟩ := x
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [wIndex001, theta_wDatum, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      wS, wD, wPair_apply, Matrix.diagonal_apply] <;>
    linear_combination (Real.sqrt 3 : ℂ) / 36 * sqrt_six_sq_complex

/-- The first exact entry: `⟨001| Θ Θ* |001⟩ = 1/4`. -/
theorem Theta_mul_conjTranspose_wDatum_001 :
    (Theta wDatum * (Theta wDatum)ᴴ) wIndex001 wIndex001 = 1 / 4 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, theta_row, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  norm_num
  linear_combination (1 : ℂ) / 12 * sqrt_three_sq_complex

/-- The second exact entry: `⟨001| Θ* Θ |001⟩ = 1/6`. -/
theorem conjTranspose_mul_Theta_wDatum_001 :
    ((Theta wDatum)ᴴ * Theta wDatum) wIndex001 wIndex001 = 1 / 6 := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, theta_col, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  norm_num
  linear_combination (1 : ℂ) / 18 * sqrt_three_sq_complex

/-- The recovery operator of the W datum is not normal: the two products disagree at
`(|001⟩, |001⟩)`, where they take the values `1/4` and `1/6`. -/
theorem not_isStarNormal_Theta_wDatum : ¬ IsStarNormal (Theta wDatum) := by
  intro h
  have hcomm : (Theta wDatum)ᴴ * Theta wDatum = Theta wDatum * (Theta wDatum)ᴴ := by
    have hstar := h.star_comm_self.eq
    rwa [Matrix.star_eq_conjTranspose] at hstar
  have hentry : ((Theta wDatum)ᴴ * Theta wDatum) wIndex001 wIndex001
      = (Theta wDatum * (Theta wDatum)ᴴ) wIndex001 wIndex001 := by
    rw [hcomm]
  rw [conjTranspose_mul_Theta_wDatum_001, Theta_mul_conjTranspose_wDatum_001] at hentry
  norm_num at hentry

/-- The W control: the datum has a completion, yet its recovery operator is not normal. -/
theorem w_control : Nonempty (Completion wDatum) ∧ ¬ IsStarNormal (Theta wDatum) :=
  ⟨nonempty_completion_wDatum, not_isStarNormal_Theta_wDatum⟩

end Models

end Anamnesis
