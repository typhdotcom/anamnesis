module

public import Anamnesis.Classical
public import Anamnesis.Comparison
public import Anamnesis.Diagonal
public import Anamnesis.Models.FairBits
public import Anamnesis.Recovery
public import Anamnesis.Support
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The full-channel supplement on the fair-bit datum

The overlap state of `Anamnesis.Models.fairDatum` is `diag (1, 0)` in the `false, true` order, so
it is rank deficient and its support projection is a proper subprojection.
`Anamnesis.Models.outsideInput` is the complementary projector, a nonzero state supported
entirely outside `P_B`.

On it the support-defined candidate vanishes while the full channel returns the supplied `τ_BC`.
This exercises the branch that distinguishes `Anamnesis.petzCandidate` from
`Anamnesis.petzChannel`. Nothing here is a claim about Markovness or about uniqueness.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

namespace Models

/-! ## The rank-deficient overlap -/

/-- The overlap state of the fair-bit datum is `diag (1, 0)`: the value `true` of `B` carries no
mass. -/
theorem gamma_fairDatum :
    gamma fairDatum = Matrix.diagonal (fun b : Bool => if b then (0 : ℂ) else 1) := by
  rw [gamma_eq_traceRight_tau, tau_compare, marginalBC_diagonalEmbed, diagonalEmbed_val,
    traceRight_diagonal]
  refine congrArg Matrix.diagonal (funext fun b => ?_)
  cases b
  · simp [Dist.marginBC_apply, indep_apply]
    norm_num
  · simp [Dist.marginBC_apply, indep_apply]

private theorem isHermitian_boolDiagonal (u v : ℂ) (hu : (starRingEnd ℂ) u = u)
    (hv : (starRingEnd ℂ) v = v) :
    (Matrix.diagonal (fun b : Bool => if b then u else v)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
  refine congrArg Matrix.diagonal (funext fun b => ?_)
  cases b <;> simp [hu, hv]

/-- The support projection of the fair-bit overlap is the projector onto `false`, a proper
subprojection of the identity. -/
theorem supportProj_fairDatum :
    supportProj (gammaIsHermitian fairDatum)
      = Matrix.diagonal (fun b : Bool => if b then (0 : ℂ) else 1) := by
  have hidem : (Matrix.diagonal (fun b : Bool => if b then (0 : ℂ) else 1))
      * Matrix.diagonal (fun b : Bool => if b then (0 : ℂ) else 1)
      = Matrix.diagonal (fun b : Bool => if b then (0 : ℂ) else 1) := by
    rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun b => ?_)
    cases b <;> simp
  refine eq_supportProj_of (gammaIsHermitian fairDatum)
    (R := Matrix.diagonal (fun b : Bool => if b then (0 : ℂ) else 1))
    (isHermitian_boolDiagonal 0 1 (by simp) (by simp)) ?_ ?_
  · rw [gamma_fairDatum, hidem]
  · rw [gamma_fairDatum, hidem]

/-- The fair-bit overlap is not positive definite: the recovery route may not assume
invertibility. -/
theorem gamma_fairDatum_not_posDef : ¬ (gamma fairDatum).PosDef := by
  rw [gamma_fairDatum]
  intro h
  have hpos := Matrix.posDef_diagonal_iff.mp h true
  simp at hpos

/-! ## A state supported outside the overlap support -/

/-- The projector onto `true`, a state whose support misses the overlap support entirely. -/
def outsideInput : Matrix Bool Bool ℂ :=
  Matrix.diagonal (fun b : Bool => if b then (1 : ℂ) else 0)

theorem outsideInput_posSemidef : outsideInput.PosSemidef :=
  Matrix.posSemidef_diagonal_iff.mpr fun b => by cases b <;> simp

theorem outsideInput_ne_zero : outsideInput ≠ 0 := by
  intro h
  have hentry : outsideInput true true = 0 := by rw [h]; rfl
  rw [outsideInput, Matrix.diagonal_apply_eq] at hentry
  simp at hentry

theorem trace_outsideInput : outsideInput.trace = 1 := by
  rw [outsideInput, Matrix.trace_diagonal, Fintype.sum_bool]
  norm_num

/-- The overlap support projection annihilates the outside input. -/
theorem supportProj_mul_outsideInput :
    supportProj (gammaIsHermitian fairDatum) * outsideInput = 0 := by
  rw [supportProj_fairDatum, outsideInput, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_zero]
  refine congrArg Matrix.diagonal (funext fun b => ?_)
  cases b <;> simp

/-! ## The branch separating the candidate from the channel -/

/-- The support-defined candidate annihilates a state supported outside `P_B`. -/
theorem petzCandidate_outsideInput : petzCandidate fairDatum outsideInput = 0 := by
  have hg : invSqrt (gammaIsHermitian fairDatum) * outsideInput = 0 := by
    conv_lhs => rw [← invSqrt_mul_supportProj (gammaIsHermitian fairDatum)]
    rw [Matrix.mul_assoc, supportProj_mul_outsideInput, Matrix.mul_zero]
  rw [petzCandidate_apply, hg, Matrix.zero_mul, Matrix.zero_kronecker, Matrix.mul_zero,
    Matrix.zero_mul]

/-- The full channel returns the supplied `τ_BC` on the same input, so the supplement is not
cosmetic. -/
theorem petzChannel_outsideInput :
    petzChannel fairDatum outsideInput = fairDatum.tau.val := by
  rw [petzChannel_apply, petzCandidate_outsideInput, Matrix.sub_mul, Matrix.one_mul,
    supportProj_mul_outsideInput, sub_zero, trace_outsideInput, one_smul, zero_add]

end Models

end Anamnesis
