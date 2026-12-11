module

public import Anamnesis.Channel
public import Anamnesis.Comparison
public import Anamnesis.Extension
public import Anamnesis.Marginal
public import Anamnesis.Quantum.Matrix
public import Anamnesis.State
public import Anamnesis.Support
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The specified recovery operation and its unconditional laws

`Anamnesis.Theta` is the operator `τ_BC^{1/2} γ_B^{-1/2} σ_AB^{1/2}` with the identity extensions
of `Anamnesis/Extension.lean` making the tensor placements explicit, and `Anamnesis.recover` is
the state with underlying matrix `Theta d * (Theta d)ᴴ`.

`Anamnesis.petzCandidate` is the support-defined Petz expression
`X ↦ τ^{1/2} ((γ^{-1/2} X γ^{-1/2}) ⊗ I_C) τ^{1/2}`, whose trace is `Tr (P_B X)` rather than
`Tr X`, and `Anamnesis.petzChannel` is its full-channel extension by the trace supplement
`Tr ((1 - P_B) X) • τ_BC`.

Everything here is unconditional: positivity, unit trace, the `BC` marginal
`Anamnesis.marginalBC_recover`, and the mirrored law
`Anamnesis.traceC_conjTranspose_mul_Theta`. The `AB` marginal of `recover d` is conditional and
is not treated here.
-/

@[expose] public section

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

namespace Anamnesis

variable {ιA ιB ιC : Type} [Fintype ιA] [DecidableEq ιA] [Fintype ιB] [DecidableEq ιB]
  [Fintype ιC] [DecidableEq ιC]

/-! ## The complement of a support projection -/

/-- The complement of a support projection is positive semidefinite, being a Hermitian
idempotent. -/
theorem one_sub_supportProj_posSemidef {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    ((1 : Matrix ι ι ℂ) - supportProj hA).PosSemidef := by
  have hH : ((1 : Matrix ι ι ℂ) - supportProj hA)ᴴ = (1 : Matrix ι ι ℂ) - supportProj hA :=
    Matrix.isHermitian_one.sub (supportProj_isHermitian hA)
  have hI : ((1 : Matrix ι ι ℂ) - supportProj hA) * ((1 : Matrix ι ι ℂ) - supportProj hA)
      = (1 : Matrix ι ι ℂ) - supportProj hA := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, supportProj_mul_self]
    simp
  have h := Matrix.posSemidef_conjTranspose_mul_self ((1 : Matrix ι ι ℂ) - supportProj hA)
  rwa [hH, hI] at h

/-! ## The recovery operator -/

/-- `Θ_d = τ_BC^{1/2} γ_B^{-1/2} σ_AB^{1/2}`, with the identity extensions written out. -/
noncomputable def Theta (d : Datum ιA ιB ιC) : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ :=
  extA (sqrt d.tau.val) * extB (invSqrt (gammaIsHermitian d)) * extC (sqrt d.sigma.val)

/-- The three factors of `Θ_d` are Hermitian, so its adjoint is the reversed product. -/
theorem Theta_conjTranspose (d : Datum ιA ιB ιC) :
    (Theta d)ᴴ = extC (sqrt d.sigma.val) * extB (invSqrt (gammaIsHermitian d))
      * extA (sqrt d.tau.val) := by
  rw [Theta, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, ← extA_conjTranspose,
    ← extB_conjTranspose, ← extC_conjTranspose, sqrt_conjTranspose,
    invSqrt_isHermitian, sqrt_conjTranspose, ← Matrix.mul_assoc]

theorem Theta_mul_conjTranspose (d : Datum ιA ιB ιC) :
    Theta d * (Theta d)ᴴ = extA (sqrt d.tau.val) * extB (invSqrt (gammaIsHermitian d))
      * extC d.sigma.val * extB (invSqrt (gammaIsHermitian d)) * extA (sqrt d.tau.val) := by
  have hC : extC (ιC := ιC) (sqrt d.sigma.val) * extC (sqrt d.sigma.val)
      = extC (ιC := ιC) d.sigma.val := by
    rw [← extC_mul, sqrt_mul_self d.sigma.posSemidef]
  rw [Theta_conjTranspose, Theta]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (extC (ιC := ιC) (sqrt d.sigma.val)) (extC (sqrt d.sigma.val)), hC]

theorem conjTranspose_mul_Theta (d : Datum ιA ιB ιC) :
    (Theta d)ᴴ * Theta d = extC (sqrt d.sigma.val) * extB (invSqrt (gammaIsHermitian d))
      * extA d.tau.val * extB (invSqrt (gammaIsHermitian d)) * extC (sqrt d.sigma.val) := by
  have hA : extA (ιA := ιA) (sqrt d.tau.val) * extA (sqrt d.tau.val)
      = extA (ιA := ιA) d.tau.val := by
    rw [← extA_mul, sqrt_mul_self d.tau.posSemidef]
  rw [Theta_conjTranspose, Theta]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (extA (ιA := ιA) (sqrt d.tau.val)) (extA (sqrt d.tau.val)), hA]

/-- The `BC` marginal of `Θ_d Θ_d^*` is the supplied `τ_BC`, with no test and no invertibility.
This replaces the step of DGMM eq. (21) that uses `γ^{-1/2} γ γ^{-1/2} = I`. -/
theorem traceA_Theta_mul_conjTranspose (d : Datum ιA ιB ιC) :
    traceA (Theta d * (Theta d)ᴴ) = d.tau.val := by
  have hEq : Theta d * (Theta d)ᴴ
      = extA (sqrt d.tau.val * (invSqrt (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)))
          * extC d.sigma.val
          * extA ((invSqrt (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)) * sqrt d.tau.val) := by
    rw [Theta_mul_conjTranspose, extB_eq_extA, extA_mul, extA_mul]
    simp only [Matrix.mul_assoc]
  have hmid : (invSqrt (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ))
        * (gamma d ⊗ₖ (1 : Matrix ιC ιC ℂ))
        * (invSqrt (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ))
      = supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.one_mul,
      invSqrt_gamma_invSqrt]
  rw [hEq, traceA_extA_mul_mul_extA, traceA_extC, ← gamma_eq_traceLeft_sigma]
  calc sqrt d.tau.val * (invSqrt (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ))
        * (gamma d ⊗ₖ (1 : Matrix ιC ιC ℂ))
        * ((invSqrt (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)) * sqrt d.tau.val)
      = sqrt d.tau.val * ((invSqrt (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ))
          * (gamma d ⊗ₖ (1 : Matrix ιC ιC ℂ))
          * (invSqrt (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ))) * sqrt d.tau.val := by
        simp only [Matrix.mul_assoc]
    _ = sqrt d.tau.val * (supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ))
          * sqrt d.tau.val := by rw [hmid]
    _ = d.tau.val := by
        rw [Matrix.mul_assoc, supportProj_mul_sqrt_tau, sqrt_mul_self d.tau.posSemidef]

/-- The mirrored unconditional law: the `AB` compression of `Θ_d^* Θ_d` is the supplied
`σ_AB`. -/
theorem traceC_conjTranspose_mul_Theta (d : Datum ιA ιB ιC) :
    traceC ((Theta d)ᴴ * Theta d) = d.sigma.val := by
  have hEq : (Theta d)ᴴ * Theta d
      = extC (sqrt d.sigma.val
            * ((1 : Matrix ιA ιA ℂ) ⊗ₖ invSqrt (gammaIsHermitian d)))
          * extA d.tau.val
          * extC (((1 : Matrix ιA ιA ℂ) ⊗ₖ invSqrt (gammaIsHermitian d))
            * sqrt d.sigma.val) := by
    rw [conjTranspose_mul_Theta, extB_eq_extC, extC_mul, extC_mul]
    simp only [Matrix.mul_assoc]
  have hmid : ((1 : Matrix ιA ιA ℂ) ⊗ₖ invSqrt (gammaIsHermitian d))
        * ((1 : Matrix ιA ιA ℂ) ⊗ₖ gamma d)
        * ((1 : Matrix ιA ιA ℂ) ⊗ₖ invSqrt (gammaIsHermitian d))
      = (1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.mul_one,
      invSqrt_gamma_invSqrt]
  rw [hEq, traceC_extC_mul_mul_extC, traceC_extA, ← gamma_eq_traceRight_tau]
  calc sqrt d.sigma.val * ((1 : Matrix ιA ιA ℂ) ⊗ₖ invSqrt (gammaIsHermitian d))
        * ((1 : Matrix ιA ιA ℂ) ⊗ₖ gamma d)
        * (((1 : Matrix ιA ιA ℂ) ⊗ₖ invSqrt (gammaIsHermitian d)) * sqrt d.sigma.val)
      = sqrt d.sigma.val * (((1 : Matrix ιA ιA ℂ) ⊗ₖ invSqrt (gammaIsHermitian d))
          * ((1 : Matrix ιA ιA ℂ) ⊗ₖ gamma d)
          * ((1 : Matrix ιA ιA ℂ) ⊗ₖ invSqrt (gammaIsHermitian d))) * sqrt d.sigma.val := by
        simp only [Matrix.mul_assoc]
    _ = sqrt d.sigma.val * ((1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d))
          * sqrt d.sigma.val := by rw [hmid]
    _ = d.sigma.val := by
        rw [sqrt_sigma_mul_supportProj, sqrt_mul_self d.sigma.posSemidef]

theorem Theta_mul_conjTranspose_posSemidef (d : Datum ιA ιB ιC) :
    (Theta d * (Theta d)ᴴ).PosSemidef :=
  Matrix.posSemidef_self_mul_conjTranspose _

theorem trace_Theta_mul_conjTranspose (d : Datum ιA ιB ιC) :
    (Theta d * (Theta d)ᴴ).trace = 1 := by
  rw [← trace_traceA, traceA_Theta_mul_conjTranspose, d.tau.trace_eq_one]

/-- `r_d = Θ_d Θ_d^*`, the reconstructed joint state. Its type carries positivity and unit trace
only; the `AB` marginal equation is conditional and is not part of it. -/
noncomputable def recover (d : Datum ιA ιB ιC) : Density (ιA × ιB × ιC) where
  val := Theta d * (Theta d)ᴴ
  posSemidef := Theta_mul_conjTranspose_posSemidef d
  trace_eq_one := trace_Theta_mul_conjTranspose d

@[simp]
theorem recover_val (d : Datum ιA ιB ιC) : (recover d).val = Theta d * (Theta d)ᴴ := rfl

theorem recover_posSemidef (d : Datum ιA ιB ιC) : (recover d).val.PosSemidef :=
  (recover d).posSemidef

theorem recover_trace (d : Datum ιA ιB ιC) : (recover d).val.trace = 1 :=
  (recover d).trace_eq_one

/-- The `BC` observation of the reconstructed state is the supplied one, for every
overlap-agreeing datum. -/
theorem marginalBC_recover (d : Datum ιA ιB ιC) : marginalBC (recover d) = d.tau :=
  Density.val_injective (traceA_Theta_mul_conjTranspose d)

/-! ## The recovery map and its full-channel extension -/

/-- The support-defined Petz expression `R_d^0`, as a composite of a conjugation, an identity
extension, and a conjugation. -/
noncomputable def petzCandidate (d : Datum ιA ιB ιC) :
    Matrix ιB ιB ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ :=
  conjMap (sqrt d.tau.val) ∘ₗ kroneckerOneMap ιC ∘ₗ conjMap (invSqrt (gammaIsHermitian d))

/-- The full-channel extension `R_d X = R_d^0 X + Tr ((1 - P_B) X) • τ_BC`. -/
noncomputable def petzChannel (d : Datum ιA ιB ιC) :
    Matrix ιB ιB ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ :=
  petzCandidate d + traceSupplement ((1 : Matrix ιB ιB ℂ) - supportProj (gammaIsHermitian d))
    d.tau.val

theorem petzCandidate_apply (d : Datum ιA ιB ιC) (X : Matrix ιB ιB ℂ) :
    petzCandidate d X = sqrt d.tau.val
      * ((invSqrt (gammaIsHermitian d) * X * invSqrt (gammaIsHermitian d))
          ⊗ₖ (1 : Matrix ιC ιC ℂ))
      * sqrt d.tau.val := by
  rw [petzCandidate, LinearMap.comp_apply, LinearMap.comp_apply, conjMap_apply, conjMap_apply,
    kroneckerOneMap_apply, invSqrt_isHermitian, sqrt_conjTranspose]

theorem petzChannel_apply (d : Datum ιA ιB ιC) (X : Matrix ιB ιB ℂ) :
    petzChannel d X = petzCandidate d X
      + (((1 : Matrix ιB ιB ℂ) - supportProj (gammaIsHermitian d)) * X).trace • d.tau.val := by
  rw [petzChannel, LinearMap.add_apply, traceSupplement_apply]

theorem petzCandidate_isCompletelyPositive (d : Datum ιA ιB ιC) :
    IsCompletelyPositive (petzCandidate d) :=
  (isCompletelyPositive_conjMap (sqrt d.tau.val)).comp
    ((isCompletelyPositive_kroneckerOneMap (ιB := ιB) (ιC := ιC)).comp
      (isCompletelyPositive_conjMap (invSqrt (gammaIsHermitian d))))

/-- On the whole input algebra the candidate has trace `Tr (P_B X)`, not `Tr X`; it is trace
preserving exactly where the two agree. -/
theorem trace_petzCandidate (d : Datum ιA ιB ιC) (X : Matrix ιB ιB ℂ) :
    (petzCandidate d X).trace = (supportProj (gammaIsHermitian d) * X).trace := by
  rw [petzCandidate_apply, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    sqrt_mul_self d.tau.posSemidef, ← trace_traceRight_mul, ← gamma_eq_traceRight_tau,
    ← Matrix.mul_assoc (gamma d) (invSqrt (gammaIsHermitian d) * X),
    Matrix.trace_mul_cycle, ← Matrix.mul_assoc (invSqrt (gammaIsHermitian d) * gamma d)
      (invSqrt (gammaIsHermitian d)) X, invSqrt_gamma_invSqrt]

theorem petzChannel_isChannel (d : Datum ιA ιB ιC) : IsChannel (petzChannel d) := by
  refine isChannel_of_trace_eq ?_ fun X => ?_
  · exact (petzCandidate_isCompletelyPositive d).add
      (isCompletelyPositive_traceSupplement
        (one_sub_supportProj_posSemidef (gammaIsHermitian d)) d.tau.posSemidef)
  · rw [petzChannel_apply, Matrix.trace_add, trace_petzCandidate, Matrix.trace_smul,
      d.tau.trace_eq_one, smul_eq_mul, mul_one, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
    ring

/-- On inputs supported under `P_B` the supplement vanishes and the extension is the support
formula. -/
theorem petzChannel_eq_candidate_of_support (d : Datum ιA ιB ιC) {X : Matrix ιB ιB ℂ}
    (hX : supportProj (gammaIsHermitian d) * X * supportProj (gammaIsHermitian d) = X) :
    petzChannel d X = petzCandidate d X := by
  have hzero : ((1 : Matrix ιB ιB ℂ) - supportProj (gammaIsHermitian d)) * X = 0 := by
    conv_lhs => rw [← hX]
    rw [Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      supportProj_mul_self, sub_self]
  rw [petzChannel_apply, hzero, Matrix.trace_zero, zero_smul, add_zero]

/-- The map is calibrated from the supplied datum: it sends the overlap state to `τ_BC`. -/
theorem petzCandidate_gamma (d : Datum ιA ιB ιC) : petzCandidate d (gamma d) = d.tau.val := by
  rw [petzCandidate_apply, invSqrt_gamma_invSqrt, Matrix.mul_assoc, supportProj_mul_sqrt_tau,
    sqrt_mul_self d.tau.posSemidef]

theorem petzChannel_gamma (d : Datum ιA ιB ιC) : petzChannel d (gamma d) = d.tau.val := by
  rw [petzChannel_eq_candidate_of_support d
      (by rw [supportProj_mul, mul_supportProj]), petzCandidate_gamma]

/-! ## The reconstruction as a channel output -/

private theorem extC_conj_invSqrt (d : Datum ιA ιB ιC) :
    extC (ιC := ιC) (((1 : Matrix ιA ιA ℂ) ⊗ₖ invSqrt (gammaIsHermitian d)) * d.sigma.val
        * ((1 : Matrix ιA ιA ℂ) ⊗ₖ invSqrt (gammaIsHermitian d)))
      = extB (invSqrt (gammaIsHermitian d)) * extC d.sigma.val
        * extB (invSqrt (gammaIsHermitian d)) := by
  rw [extC_mul, extC_mul, ← extB_eq_extC]

theorem ampliate_petzCandidate_sigma (d : Datum ιA ιB ιC) :
    ampliate ιA (petzCandidate d) d.sigma.val = (recover d).val := by
  have hRHS : (recover d).val
      = extA (sqrt d.tau.val)
        * extC (((1 : Matrix ιA ιA ℂ) ⊗ₖ invSqrt (gammaIsHermitian d)) * d.sigma.val
            * ((1 : Matrix ιA ιA ℂ) ⊗ₖ invSqrt (gammaIsHermitian d)))
        * extA (sqrt d.tau.val) := by
    rw [recover_val, Theta_mul_conjTranspose, extC_conj_invSqrt]
    simp only [Matrix.mul_assoc]
  rw [hRHS, petzCandidate, ampliate_comp, ampliate_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, ampliate_conjMap, ampliate_conjMap, ampliate_kroneckerOneMap,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, invSqrt_isHermitian,
    Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, sqrt_conjTranspose]
  rfl

private theorem one_kronecker_one_sub {m n : Type} [DecidableEq m] [DecidableEq n]
    (P : Matrix n n ℂ) :
    (1 : Matrix m m ℂ) ⊗ₖ ((1 : Matrix n n ℂ) - P)
      = (1 : Matrix (m × n) (m × n) ℂ) - (1 : Matrix m m ℂ) ⊗ₖ P := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  by_cases ha : a = a' <;>
    simp [Matrix.one_apply, Prod.ext_iff, ha, mul_sub]

/-- The supplement contributes nothing on `σ_AB`, since `σ_AB` is supported under `I_A ⊗ P_B`. -/
theorem ampliate_petzChannel_sigma (d : Datum ιA ιB ιC) :
    ampliate ιA (petzChannel d) d.sigma.val = ampliate ιA (petzCandidate d) d.sigma.val := by
  have hz : ((1 : Matrix ιA ιA ℂ)
      ⊗ₖ ((1 : Matrix ιB ιB ℂ) - supportProj (gammaIsHermitian d))) * d.sigma.val = 0 := by
    rw [one_kronecker_one_sub, Matrix.sub_mul, Matrix.one_mul, supportProj_mul_sigma, sub_self]
  rw [petzChannel, ampliate_add, LinearMap.add_apply, ampliate_traceSupplement, hz,
    traceRight_zero, Matrix.zero_kronecker, add_zero]

/-- The reconstruction is the channel applied to the supplied `AB` state, through both the
support formula and the full extension. -/
theorem recover_eq_channel_apply (d : Datum ιA ιB ιC) :
    ampliate ιA (petzChannel d) d.sigma.val = ampliate ιA (petzCandidate d) d.sigma.val ∧
      ampliate ιA (petzChannel d) d.sigma.val = (recover d).val :=
  ⟨ampliate_petzChannel_sigma d,
    (ampliate_petzChannel_sigma d).trans (ampliate_petzCandidate_sigma d)⟩

end Anamnesis
