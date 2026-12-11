module

public import Anamnesis.Comparison
public import Anamnesis.Marginal
public import Anamnesis.Quantum.Matrix
public import Anamnesis.State
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unital
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Support projections and pseudo-inverse square roots

For a Hermitian `A`, `Anamnesis.supportProj` is the spectral projection onto the nonzero
eigenspaces and `Anamnesis.invSqrt` is the pseudo-inverse square root, both defined by the generic
continuous functional calculus of a function that vanishes at `0`. Every continuity side condition
is discharged by `Matrix.finite_real_spectrum.continuousOn`, so the discontinuity of those
functions at `0` is not an obstacle, and the zero matrix is covered by the same lemmas as every
other singular matrix.

The support laws are `Anamnesis.supportProj_mul_self`, `Anamnesis.supportProj_mul`,
`Anamnesis.invSqrt_mul_self_mul_invSqrt`, and `Anamnesis.sqrt_mul_invSqrt`. Uniqueness is
`Anamnesis.eq_supportProj_of` and `Anamnesis.eq_invSqrt_of`, which compute both operators on
diagonal matrices.

Support containment is derived, not assumed: `Anamnesis.posSemidef_eq_conj_of_trace` turns the
trace identity `Tr (Q M) = Tr M` for a Hermitian idempotent `Q` into `Q M Q = M`, using
positivity of `(1 - Q) M (1 - Q)` and `Matrix.PosSemidef.trace_eq_zero_iff`. Composed with the
trace-pairing laws of `Anamnesis/Marginal.lean` this gives
`Anamnesis.sigma_support` and `Anamnesis.tau_support` for every overlap-agreeing datum, with the
square-root versions the recovery proof consumes.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

section Spectral

variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- Continuity on the real spectrum, which is finite for a matrix. -/
private theorem contOn (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) :=
  Matrix.finite_real_spectrum.continuousOn f

/-- The pseudo-inverse square root of a Hermitian matrix: the continuous functional calculus of
`x ↦ (√x)⁻¹` on the positive part of the spectrum and `0` elsewhere. -/
noncomputable def invSqrt {A : Matrix ι ι ℂ} (_hA : A.IsHermitian) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if 0 < x then (Real.sqrt x)⁻¹ else 0) A

/-- The support projection of a Hermitian matrix: the continuous functional calculus of the
indicator of the nonzero reals. -/
noncomputable def supportProj {A : Matrix ι ι ℂ} (_hA : A.IsHermitian) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if x = 0 then 0 else 1) A

theorem invSqrt_def (hA : A.IsHermitian) :
    invSqrt hA = cfc (fun x : ℝ => if 0 < x then (Real.sqrt x)⁻¹ else 0) A :=
  rfl

theorem supportProj_def (hA : A.IsHermitian) :
    supportProj hA = cfc (fun x : ℝ => if x = 0 then 0 else 1) A :=
  rfl

/-! ### Self-adjointness, positivity, idempotence -/

theorem supportProj_isHermitian (hA : A.IsHermitian) : (supportProj hA).IsHermitian :=
  cfc_predicate _ A

theorem invSqrt_isHermitian (hA : A.IsHermitian) : (invSqrt hA).IsHermitian :=
  cfc_predicate _ A

theorem supportProj_posSemidef (hA : A.IsHermitian) : (supportProj hA).PosSemidef :=
  Matrix.LE.le.posSemidef (cfc_nonneg fun x _ => by by_cases hx : x = 0 <;> simp [hx])

theorem invSqrt_posSemidef (hA : A.IsHermitian) : (invSqrt hA).PosSemidef :=
  Matrix.LE.le.posSemidef
    (cfc_nonneg fun x _ => by
      by_cases hx : 0 < x
      · simp only [hx, ite_true]
        exact inv_nonneg.mpr (Real.sqrt_nonneg x)
      · simp [hx])

/-- The support projection is idempotent. -/
theorem supportProj_mul_self (hA : A.IsHermitian) :
    supportProj hA * supportProj hA = supportProj hA := by
  rw [supportProj_def, ← cfc_mul _ _ A (contOn _) (contOn _)]
  exact cfc_congr fun x _ => by by_cases hx : x = 0 <;> simp [hx]

/-! ### The support projection acts as an identity on `A` -/

theorem supportProj_mul (hA : A.IsHermitian) : supportProj hA * A = A := by
  have hid : cfc (fun x : ℝ => x) A = A := cfc_id' ℝ A hA
  have h := cfc_mul (fun x : ℝ => if x = 0 then 0 else 1) (fun x : ℝ => x) A (contOn _) (contOn _)
  rw [hid, cfc_congr (f := fun x : ℝ => (if x = 0 then 0 else 1) * x) (g := fun x : ℝ => x)
    (fun x _ => by by_cases hx : x = 0 <;> simp [hx]), hid] at h
  exact h.symm

theorem mul_supportProj (hA : A.IsHermitian) : A * supportProj hA = A := by
  have hid : cfc (fun x : ℝ => x) A = A := cfc_id' ℝ A hA
  have h := cfc_mul (fun x : ℝ => x) (fun x : ℝ => if x = 0 then 0 else 1) A (contOn _) (contOn _)
  rw [hid, cfc_congr (f := fun x : ℝ => x * if x = 0 then 0 else 1) (g := fun x : ℝ => x)
    (fun x _ => by by_cases hx : x = 0 <;> simp [hx]), hid] at h
  exact h.symm

theorem supportProj_mul_invSqrt (hA : A.IsHermitian) :
    supportProj hA * invSqrt hA = invSqrt hA := by
  rw [supportProj_def, invSqrt_def, ← cfc_mul _ _ A (contOn _) (contOn _)]
  exact cfc_congr fun x _ => by by_cases hx : x = 0 <;> simp [hx]

theorem invSqrt_mul_supportProj (hA : A.IsHermitian) :
    invSqrt hA * supportProj hA = invSqrt hA := by
  rw [supportProj_def, invSqrt_def, ← cfc_mul _ _ A (contOn _) (contOn _)]
  exact cfc_congr fun x _ => by by_cases hx : x = 0 <;> simp [hx]

/-- The support projection is a right multiple of `A`: it is `A` times the spectral
pseudo-inverse. -/
theorem mul_pinv_eq_supportProj (hA : A.IsHermitian) :
    A * cfc (fun x : ℝ => if x = 0 then 0 else x⁻¹) A = supportProj hA := by
  have hid : cfc (fun x : ℝ => x) A = A := cfc_id' ℝ A hA
  have h := cfc_mul (fun x : ℝ => x) (fun x : ℝ => if x = 0 then 0 else x⁻¹) A
    (contOn _) (contOn _)
  rw [hid] at h
  rw [supportProj_def, ← h]
  exact cfc_congr fun x _ => by by_cases hx : x = 0 <;> simp [hx]

/-- Uniqueness of the support projection: a Hermitian `Q` acting as an identity on `A` and
supported inside the range of `A` is the support projection. -/
theorem eq_supportProj_of (hA : A.IsHermitian) {Q R : Matrix ι ι ℂ} (hQ : Q.IsHermitian)
    (hQA : Q * A = A) (hR : Q = A * R) : supportProj hA = Q := by
  have hPQ : supportProj hA * Q = Q := by
    rw [hR, ← Matrix.mul_assoc, supportProj_mul hA]
  have hQP : Q * supportProj hA = supportProj hA := by
    rw [← mul_pinv_eq_supportProj hA, ← Matrix.mul_assoc, hQA]
  have := congrArg Matrix.conjTranspose hPQ
  rw [Matrix.conjTranspose_mul, hQ, supportProj_isHermitian hA, hQP] at this
  exact this

/-! ### The pseudo-inverse square root -/

/-- The pseudo-inverse square root inverts `A` on its support. -/
theorem invSqrt_mul_self_mul_invSqrt (hA : A.PosSemidef) :
    invSqrt hA.isHermitian * A * invSqrt hA.isHermitian = supportProj hA.isHermitian := by
  have hid : cfc (fun x : ℝ => x) A = A := cfc_id' ℝ A hA.isHermitian
  have h1 := cfc_mul (fun x : ℝ => if 0 < x then (Real.sqrt x)⁻¹ else 0) (fun x : ℝ => x) A
    (contOn _) (contOn _)
  rw [hid] at h1
  have h2 := cfc_mul (fun x : ℝ => (if 0 < x then (Real.sqrt x)⁻¹ else 0) * x)
    (fun x : ℝ => if 0 < x then (Real.sqrt x)⁻¹ else 0) A (contOn _) (contOn _)
  rw [invSqrt_def, supportProj_def, ← h1, ← h2]
  refine cfc_congr fun x hx => ?_
  rcases (spectrum_nonneg_of_nonneg hA.nonneg hx).lt_or_eq with hpos | hzero
  · have hs : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    rw [ite_eq_left hpos, ite_eq_right hpos.ne']
    calc (Real.sqrt x)⁻¹ * x * (Real.sqrt x)⁻¹
        = (Real.sqrt x)⁻¹ * (Real.sqrt x * Real.sqrt x) * (Real.sqrt x)⁻¹ := by
          rw [Real.mul_self_sqrt hpos.le]
      _ = 1 := by rw [inv_mul_cancel_left₀ hs, mul_inv_cancel₀ hs]
  · simp [← hzero]

/-- The square root and the pseudo-inverse square root multiply to the support projection. -/
theorem sqrt_mul_invSqrt (hA : A.PosSemidef) :
    sqrt A * invSqrt hA.isHermitian = supportProj hA.isHermitian := by
  rw [sqrt_eq_cfc hA, invSqrt_def, supportProj_def, ← cfc_mul _ _ A (contOn _) (contOn _)]
  refine cfc_congr fun x hx => ?_
  rcases (spectrum_nonneg_of_nonneg hA.nonneg hx).lt_or_eq with hpos | hzero
  · have hs : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    simp [hpos, hpos.ne', mul_inv_cancel₀ hs]
  · simp [← hzero]

theorem invSqrt_mul_sqrt (hA : A.PosSemidef) :
    invSqrt hA.isHermitian * sqrt A = supportProj hA.isHermitian := by
  rw [sqrt_eq_cfc hA, invSqrt_def, supportProj_def, ← cfc_mul _ _ A (contOn _) (contOn _)]
  refine cfc_congr fun x hx => ?_
  rcases (spectrum_nonneg_of_nonneg hA.nonneg hx).lt_or_eq with hpos | hzero
  · have hs : Real.sqrt x ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
    simp [hpos, hpos.ne', inv_mul_cancel₀ hs]
  · simp [← hzero]

/-- The support projection fixes the square root. -/
theorem supportProj_mul_sqrt (hA : A.PosSemidef) :
    supportProj hA.isHermitian * sqrt A = sqrt A := by
  rw [sqrt_eq_cfc hA, supportProj_def, ← cfc_mul _ _ A (contOn _) (contOn _)]
  refine cfc_congr fun x hx => ?_
  rcases (spectrum_nonneg_of_nonneg hA.nonneg hx).lt_or_eq with hpos | hzero
  · simp [hpos.ne']
  · simp [← hzero]

theorem sqrt_mul_supportProj (hA : A.PosSemidef) :
    sqrt A * supportProj hA.isHermitian = sqrt A := by
  rw [sqrt_eq_cfc hA, supportProj_def, ← cfc_mul _ _ A (contOn _) (contOn _)]
  refine cfc_congr fun x hx => ?_
  rcases (spectrum_nonneg_of_nonneg hA.nonneg hx).lt_or_eq with hpos | hzero
  · simp [hpos.ne']
  · simp [← hzero]

/-- Uniqueness of the pseudo-inverse square root among matrices supported on the support of `A`
that invert the square root there. -/
theorem eq_invSqrt_of (hA : A.PosSemidef) {X : Matrix ι ι ℂ}
    (hX : sqrt A * X = supportProj hA.isHermitian)
    (hsupp : supportProj hA.isHermitian * X = X) : X = invSqrt hA.isHermitian := by
  calc X = supportProj hA.isHermitian * X := hsupp.symm
    _ = invSqrt hA.isHermitian * sqrt A * X := by rw [invSqrt_mul_sqrt hA]
    _ = invSqrt hA.isHermitian * supportProj hA.isHermitian := by rw [Matrix.mul_assoc, hX]
    _ = invSqrt hA.isHermitian := invSqrt_mul_supportProj _

/-! ### The extreme cases -/

@[simp]
theorem supportProj_zero :
    supportProj (Matrix.isHermitian_zero (n := ι) (α := ℂ)) = 0 :=
  eq_supportProj_of _ Matrix.isHermitian_zero (by simp) (R := 0) (by simp)

@[simp]
theorem invSqrt_zero :
    invSqrt (Matrix.isHermitian_zero (n := ι) (α := ℂ)) = 0 :=
  (eq_invSqrt_of Matrix.PosSemidef.zero (by simp) (by simp)).symm

@[simp]
theorem supportProj_one :
    supportProj (Matrix.isHermitian_one (n := ι) (α := ℂ)) = 1 :=
  eq_supportProj_of _ Matrix.isHermitian_one (by simp) (R := 1) (by simp)

@[simp]
theorem invSqrt_one :
    invSqrt (Matrix.isHermitian_one (n := ι) (α := ℂ)) = 1 :=
  (eq_invSqrt_of Matrix.PosSemidef.one (by simp [supportProj_one]) (by simp [supportProj_one])).symm

/-! ### Diagonal matrices -/

/-- The support projection of a real diagonal matrix is the diagonal indicator of its nonzero
entries. -/
theorem supportProj_diagonal (v : ι → ℝ) :
    supportProj (isHermitian_diagonal_ofReal v)
      = Matrix.diagonal fun i => ((if v i = 0 then (0 : ℝ) else 1 : ℝ) : ℂ) := by
  refine eq_supportProj_of _ (isHermitian_diagonal_ofReal
      (fun i => if v i = 0 then (0 : ℝ) else 1)) ?_
    (R := Matrix.diagonal fun i => ((if v i = 0 then (0 : ℝ) else (v i)⁻¹ : ℝ) : ℂ)) ?_
  · rw [Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => by by_cases hv : v i = 0 <;> simp [hv])
  · rw [Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    by_cases hv : v i = 0
    · simp [hv]
    · rw [ite_eq_right hv, ite_eq_right hv, ← Complex.ofReal_mul, mul_inv_cancel₀ hv]

/-- The pseudo-inverse square root of a nonnegative real diagonal matrix is diagonal, entrywise. -/
theorem invSqrt_diagonal {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    invSqrt (isHermitian_diagonal_ofReal v)
      = Matrix.diagonal fun i => ((if 0 < v i then (Real.sqrt (v i))⁻¹ else 0 : ℝ) : ℂ) := by
  refine (eq_invSqrt_of (posSemidef_diagonal_ofReal hv) ?_ ?_).symm
  · rw [sqrt_diagonal hv, Matrix.diagonal_mul_diagonal, supportProj_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    rcases (hv i).lt_or_eq with hpos | hzero
    · have hs : Real.sqrt (v i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
      rw [← Complex.ofReal_mul]
      simp [hpos, hpos.ne', mul_inv_cancel₀ hs]
    · simp [← hzero]
  · rw [supportProj_diagonal, Matrix.diagonal_mul_diagonal]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    rcases (hv i).lt_or_eq with hpos | hzero
    · simp [hpos, hpos.ne']
    · simp [← hzero]

end Spectral

/-! ## Support containment from a trace identity -/

section Containment

variable {ι : Type} [Fintype ι] [DecidableEq ι] {M Q : Matrix ι ι ℂ}

/-- The square root of a positive semidefinite `M` is annihilated on the right by the complement
of any Hermitian idempotent `Q` with `Tr (Q M) = Tr M`. This is the engine of every support
containment below. -/
theorem sqrt_mul_one_sub_eq_zero (hM : M.PosSemidef) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (h : (Q * M).trace = M.trace) : sqrt M * (1 - Q) = 0 := by
  have hR : (1 - Q).IsHermitian := (Matrix.isHermitian_one).sub hQ
  have hRR : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hQQ]
    simp
  have hzero : (sqrt M * (1 - Q))ᴴ * (sqrt M * (1 - Q)) = (1 - Q)ᴴ * M * (1 - Q) := by
    rw [Matrix.conjTranspose_mul, sqrt_conjTranspose, hR, Matrix.mul_assoc, ← Matrix.mul_assoc
      (sqrt M) (sqrt M), sqrt_mul_self hM, Matrix.mul_assoc]
  have hpsd : ((1 - Q)ᴴ * M * (1 - Q)).PosSemidef := hM.conjTranspose_mul_mul_same _
  have htr : ((1 - Q)ᴴ * M * (1 - Q)).trace = 0 := by
    rw [hR, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hRR, Matrix.sub_mul, Matrix.one_mul,
      Matrix.trace_sub, h, sub_self]
  exact Matrix.conjTranspose_mul_self_eq_zero.mp (hzero.trans (hpsd.trace_eq_zero_iff.mp htr))

theorem sqrt_mul_eq_of_trace (hM : M.PosSemidef) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (h : (Q * M).trace = M.trace) : sqrt M * Q = sqrt M := by
  have := sqrt_mul_one_sub_eq_zero hM hQ hQQ h
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at this
  exact this.symm

theorem mul_sqrt_eq_of_trace (hM : M.PosSemidef) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (h : (Q * M).trace = M.trace) : Q * sqrt M = sqrt M := by
  have := congrArg Matrix.conjTranspose (sqrt_mul_eq_of_trace hM hQ hQQ h)
  rwa [Matrix.conjTranspose_mul, hQ, sqrt_conjTranspose] at this

/-- A Hermitian idempotent whose trace pairing with `M` returns all of `Tr M` fixes the square
root of `M`. -/
theorem sqrt_eq_conj_of_trace (hM : M.PosSemidef) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (h : (Q * M).trace = M.trace) : Q * sqrt M * Q = sqrt M := by
  rw [mul_sqrt_eq_of_trace hM hQ hQQ h, sqrt_mul_eq_of_trace hM hQ hQQ h]

theorem posSemidef_mul_eq_of_trace (hM : M.PosSemidef) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (h : (Q * M).trace = M.trace) : M * Q = M := by
  conv_lhs => rw [← sqrt_mul_self hM]
  rw [Matrix.mul_assoc, sqrt_mul_eq_of_trace hM hQ hQQ h, sqrt_mul_self hM]

theorem mul_posSemidef_eq_of_trace (hM : M.PosSemidef) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (h : (Q * M).trace = M.trace) : Q * M = M := by
  conv_lhs => rw [← sqrt_mul_self hM]
  rw [← Matrix.mul_assoc, mul_sqrt_eq_of_trace hM hQ hQQ h, sqrt_mul_self hM]

/-- Support containment from a trace identity: a Hermitian idempotent `Q` with
`Tr (Q M) = Tr M` compresses `M` to itself. Positivity of `(1 - Q) M (1 - Q)` and
`Matrix.PosSemidef.trace_eq_zero_iff` are what force it; no invertibility is used. -/
theorem posSemidef_eq_conj_of_trace (hM : M.PosSemidef) (hQ : Q.IsHermitian) (hQQ : Q * Q = Q)
    (h : (Q * M).trace = M.trace) : Q * M * Q = M := by
  rw [mul_posSemidef_eq_of_trace hM hQ hQQ h, posSemidef_mul_eq_of_trace hM hQ hQQ h]

end Containment

/-! ## Identity extensions of a Hermitian idempotent -/

section Idempotent

theorem isHermitian_one_kronecker {m n : Type} [DecidableEq m] {P : Matrix n n ℂ}
    (hP : P.IsHermitian) : ((1 : Matrix m m ℂ) ⊗ₖ P).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hP, Matrix.conjTranspose_one]

theorem isHermitian_kronecker_one {m n : Type} [DecidableEq n] {P : Matrix m m ℂ}
    (hP : P.IsHermitian) : (P ⊗ₖ (1 : Matrix n n ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hP, Matrix.conjTranspose_one]

theorem one_kronecker_mul_self {m n : Type} [Fintype m] [DecidableEq m] [Fintype n]
    {P : Matrix n n ℂ} (hP : P * P = P) :
    ((1 : Matrix m m ℂ) ⊗ₖ P) * ((1 : Matrix m m ℂ) ⊗ₖ P) = (1 : Matrix m m ℂ) ⊗ₖ P := by
  rw [← Matrix.mul_kronecker_mul, hP, Matrix.mul_one]

theorem kronecker_one_mul_self {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]
    {P : Matrix m m ℂ} (hP : P * P = P) :
    (P ⊗ₖ (1 : Matrix n n ℂ)) * (P ⊗ₖ (1 : Matrix n n ℂ)) = P ⊗ₖ (1 : Matrix n n ℂ) := by
  rw [← Matrix.mul_kronecker_mul, hP, Matrix.mul_one]

end Idempotent

/-! ## Containment forced by a marginal equation -/

section Marginal

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

variable {M : Matrix (m × n) (m × n) ℂ}

/-- The trace pairing of `M` with the left identity extension of the support projection of its
left partial trace recovers all of `Tr M`. -/
theorem trace_one_kronecker_supportProj_mul {γ : Matrix n n ℂ} (hγ : γ.IsHermitian)
    (h : traceLeft M = γ) :
    (((1 : Matrix m m ℂ) ⊗ₖ supportProj hγ) * M).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← trace_traceLeft_mul M (supportProj hγ), h, mul_supportProj hγ,
    ← h, trace_traceLeft]

/-- The trace pairing of `M` with the right identity extension of the support projection of its
right partial trace recovers all of `Tr M`. -/
theorem trace_kronecker_one_supportProj_mul {γ : Matrix m m ℂ} (hγ : γ.IsHermitian)
    (h : traceRight M = γ) :
    ((supportProj hγ ⊗ₖ (1 : Matrix n n ℂ)) * M).trace = M.trace := by
  rw [Matrix.trace_mul_comm, ← trace_traceRight_mul M (supportProj hγ), h, mul_supportProj hγ,
    ← h, trace_traceRight]

variable (hM : M.PosSemidef) {γ : Matrix n n ℂ} (hγ : γ.IsHermitian) (h : traceLeft M = γ)
include hM hγ h

/-- A state is supported under the support projection of its left marginal. -/
theorem supportProj_containment_left :
    ((1 : Matrix m m ℂ) ⊗ₖ supportProj hγ) * M * ((1 : Matrix m m ℂ) ⊗ₖ supportProj hγ) = M :=
  posSemidef_eq_conj_of_trace hM (isHermitian_one_kronecker (supportProj_isHermitian hγ))
    (one_kronecker_mul_self (supportProj_mul_self hγ))
    (trace_one_kronecker_supportProj_mul hγ h)

theorem supportProj_mul_left : ((1 : Matrix m m ℂ) ⊗ₖ supportProj hγ) * M = M :=
  mul_posSemidef_eq_of_trace hM (isHermitian_one_kronecker (supportProj_isHermitian hγ))
    (one_kronecker_mul_self (supportProj_mul_self hγ))
    (trace_one_kronecker_supportProj_mul hγ h)

theorem mul_supportProj_left : M * ((1 : Matrix m m ℂ) ⊗ₖ supportProj hγ) = M :=
  posSemidef_mul_eq_of_trace hM (isHermitian_one_kronecker (supportProj_isHermitian hγ))
    (one_kronecker_mul_self (supportProj_mul_self hγ))
    (trace_one_kronecker_supportProj_mul hγ h)

/-- The square root of a state is supported under the support projection of its left marginal. -/
theorem sqrt_containment_left :
    ((1 : Matrix m m ℂ) ⊗ₖ supportProj hγ) * sqrt M * ((1 : Matrix m m ℂ) ⊗ₖ supportProj hγ)
      = sqrt M :=
  sqrt_eq_conj_of_trace hM (isHermitian_one_kronecker (supportProj_isHermitian hγ))
    (one_kronecker_mul_self (supportProj_mul_self hγ))
    (trace_one_kronecker_supportProj_mul hγ h)

theorem supportProj_mul_sqrt_left :
    ((1 : Matrix m m ℂ) ⊗ₖ supportProj hγ) * sqrt M = sqrt M :=
  mul_sqrt_eq_of_trace hM (isHermitian_one_kronecker (supportProj_isHermitian hγ))
    (one_kronecker_mul_self (supportProj_mul_self hγ))
    (trace_one_kronecker_supportProj_mul hγ h)

theorem sqrt_mul_supportProj_left :
    sqrt M * ((1 : Matrix m m ℂ) ⊗ₖ supportProj hγ) = sqrt M :=
  sqrt_mul_eq_of_trace hM (isHermitian_one_kronecker (supportProj_isHermitian hγ))
    (one_kronecker_mul_self (supportProj_mul_self hγ))
    (trace_one_kronecker_supportProj_mul hγ h)

end Marginal

section MarginalRight

variable {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
  {M : Matrix (m × n) (m × n) ℂ}

variable (hM : M.PosSemidef) {γ : Matrix m m ℂ} (hγ : γ.IsHermitian) (h : traceRight M = γ)
include hM hγ h

/-- A state is supported under the support projection of its right marginal. -/
theorem supportProj_containment_right :
    (supportProj hγ ⊗ₖ (1 : Matrix n n ℂ)) * M * (supportProj hγ ⊗ₖ (1 : Matrix n n ℂ)) = M :=
  posSemidef_eq_conj_of_trace hM (isHermitian_kronecker_one (supportProj_isHermitian hγ))
    (kronecker_one_mul_self (supportProj_mul_self hγ))
    (trace_kronecker_one_supportProj_mul hγ h)

theorem supportProj_mul_right : (supportProj hγ ⊗ₖ (1 : Matrix n n ℂ)) * M = M :=
  mul_posSemidef_eq_of_trace hM (isHermitian_kronecker_one (supportProj_isHermitian hγ))
    (kronecker_one_mul_self (supportProj_mul_self hγ))
    (trace_kronecker_one_supportProj_mul hγ h)

theorem mul_supportProj_right : M * (supportProj hγ ⊗ₖ (1 : Matrix n n ℂ)) = M :=
  posSemidef_mul_eq_of_trace hM (isHermitian_kronecker_one (supportProj_isHermitian hγ))
    (kronecker_one_mul_self (supportProj_mul_self hγ))
    (trace_kronecker_one_supportProj_mul hγ h)

/-- The square root of a state is supported under the support projection of its right marginal. -/
theorem sqrt_containment_right :
    (supportProj hγ ⊗ₖ (1 : Matrix n n ℂ)) * sqrt M * (supportProj hγ ⊗ₖ (1 : Matrix n n ℂ))
      = sqrt M :=
  sqrt_eq_conj_of_trace hM (isHermitian_kronecker_one (supportProj_isHermitian hγ))
    (kronecker_one_mul_self (supportProj_mul_self hγ))
    (trace_kronecker_one_supportProj_mul hγ h)

theorem supportProj_mul_sqrt_right :
    (supportProj hγ ⊗ₖ (1 : Matrix n n ℂ)) * sqrt M = sqrt M :=
  mul_sqrt_eq_of_trace hM (isHermitian_kronecker_one (supportProj_isHermitian hγ))
    (kronecker_one_mul_self (supportProj_mul_self hγ))
    (trace_kronecker_one_supportProj_mul hγ h)

theorem sqrt_mul_supportProj_right :
    sqrt M * (supportProj hγ ⊗ₖ (1 : Matrix n n ℂ)) = sqrt M :=
  sqrt_mul_eq_of_trace hM (isHermitian_kronecker_one (supportProj_isHermitian hγ))
    (kronecker_one_mul_self (supportProj_mul_self hγ))
    (trace_kronecker_one_supportProj_mul hγ h)

end MarginalRight

/-! ## The overlap state of a datum and its support -/

section Datum

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-- The common overlap state `γ_B` of a datum, computed through the supplied `BC` observation. -/
noncomputable def gamma (d : Datum ιA ιB ιC) : Matrix ιB ιB ℂ := (traceRightDensity d.tau).val

theorem gamma_eq_traceRight_tau (d : Datum ιA ιB ιC) : gamma d = traceRight d.tau.val := rfl

/-- The overlap state is also the `B` marginal of the supplied `AB` observation; this is the
datum's overlap agreement. -/
theorem gamma_eq_traceLeft_sigma (d : Datum ιA ιB ιC) : gamma d = traceLeft d.sigma.val :=
  (congrArg Density.val d.overlap).symm

theorem gamma_posSemidef (d : Datum ιA ιB ιC) : (gamma d).PosSemidef :=
  (traceRightDensity d.tau).posSemidef

theorem gammaIsHermitian (d : Datum ιA ιB ιC) : (gamma d).IsHermitian :=
  (gamma_posSemidef d).isHermitian

theorem gamma_trace (d : Datum ιA ιB ιC) : (gamma d).trace = 1 :=
  (traceRightDensity d.tau).trace_eq_one

/-- The pseudo-inverse square root inverts the overlap state exactly on its support. -/
theorem invSqrt_gamma_invSqrt (d : Datum ιA ιB ιC) :
    invSqrt (gammaIsHermitian d) * gamma d * invSqrt (gammaIsHermitian d)
      = supportProj (gammaIsHermitian d) :=
  invSqrt_mul_self_mul_invSqrt (gamma_posSemidef d)

/-- The supplied `AB` observation is supported under the overlap support projection. -/
theorem sigma_support (d : Datum ιA ιB ιC) :
    ((1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d)) * d.sigma.val
        * ((1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d)) = d.sigma.val :=
  supportProj_containment_left d.sigma.posSemidef (gammaIsHermitian d)
    (gamma_eq_traceLeft_sigma d).symm

theorem supportProj_mul_sigma (d : Datum ιA ιB ιC) :
    ((1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d)) * d.sigma.val = d.sigma.val :=
  supportProj_mul_left d.sigma.posSemidef (gammaIsHermitian d) (gamma_eq_traceLeft_sigma d).symm

theorem sigma_mul_supportProj (d : Datum ιA ιB ιC) :
    d.sigma.val * ((1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d)) = d.sigma.val :=
  mul_supportProj_left d.sigma.posSemidef (gammaIsHermitian d) (gamma_eq_traceLeft_sigma d).symm

/-- The square root of the supplied `AB` observation is supported under the overlap support
projection. -/
theorem sqrt_sigma_support (d : Datum ιA ιB ιC) :
    ((1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d)) * sqrt d.sigma.val
        * ((1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d)) = sqrt d.sigma.val :=
  sqrt_containment_left d.sigma.posSemidef (gammaIsHermitian d) (gamma_eq_traceLeft_sigma d).symm

theorem supportProj_mul_sqrt_sigma (d : Datum ιA ιB ιC) :
    ((1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d)) * sqrt d.sigma.val
      = sqrt d.sigma.val :=
  supportProj_mul_sqrt_left d.sigma.posSemidef (gammaIsHermitian d)
    (gamma_eq_traceLeft_sigma d).symm

theorem sqrt_sigma_mul_supportProj (d : Datum ιA ιB ιC) :
    sqrt d.sigma.val * ((1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d))
      = sqrt d.sigma.val :=
  sqrt_mul_supportProj_left d.sigma.posSemidef (gammaIsHermitian d)
    (gamma_eq_traceLeft_sigma d).symm

/-- The supplied `BC` observation is supported under the overlap support projection. -/
theorem tau_support (d : Datum ιA ιB ιC) :
    (supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)) * d.tau.val
        * (supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)) = d.tau.val :=
  supportProj_containment_right d.tau.posSemidef (gammaIsHermitian d)
    (gamma_eq_traceRight_tau d).symm

theorem supportProj_mul_tau (d : Datum ιA ιB ιC) :
    (supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)) * d.tau.val = d.tau.val :=
  supportProj_mul_right d.tau.posSemidef (gammaIsHermitian d) (gamma_eq_traceRight_tau d).symm

theorem tau_mul_supportProj (d : Datum ιA ιB ιC) :
    d.tau.val * (supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)) = d.tau.val :=
  mul_supportProj_right d.tau.posSemidef (gammaIsHermitian d) (gamma_eq_traceRight_tau d).symm

/-- The square root of the supplied `BC` observation is supported under the overlap support
projection. -/
theorem sqrt_tau_support (d : Datum ιA ιB ιC) :
    (supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)) * sqrt d.tau.val
        * (supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)) = sqrt d.tau.val :=
  sqrt_containment_right d.tau.posSemidef (gammaIsHermitian d) (gamma_eq_traceRight_tau d).symm

theorem supportProj_mul_sqrt_tau (d : Datum ιA ιB ιC) :
    (supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)) * sqrt d.tau.val
      = sqrt d.tau.val :=
  supportProj_mul_sqrt_right d.tau.posSemidef (gammaIsHermitian d)
    (gamma_eq_traceRight_tau d).symm

theorem sqrt_tau_mul_supportProj (d : Datum ιA ιB ιC) :
    sqrt d.tau.val * (supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ))
      = sqrt d.tau.val :=
  sqrt_mul_supportProj_right d.tau.posSemidef (gammaIsHermitian d)
    (gamma_eq_traceRight_tau d).symm

end Datum

end Anamnesis
