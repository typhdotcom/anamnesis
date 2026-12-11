module

public import Amalgam.Core.Comparison
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Prod

/-!
# Classical distributions, gluing, and conditional independence

A finite classical distribution is a real-valued function on a finite index type with explicit
nonnegativity and sum-one fields. The marginals of a joint distribution on a binary product are
`Dist.marginLeft`, which sums out the left factor, and `Dist.marginRight`, which sums out the
right one. The tripartite marginals of the right-associated index `ιA × ιB × ιC` are
`Dist.marginAB`, `Dist.marginBC`, and `Dist.marginB`. The two ways of producing the `B` marginal
agree (`Dist.marginB_eq`), so the pair of observations of a joint distribution is a compatible
pair in the sense of `Function.Pullback`, and the classical comparison `classicalCompare` is the
induced `Function.Pullback.lift`.

The main construction is `glue`, the conditionally independent completion of a compatible pair of
observations,
`p (a, b, c) = pAB (a, b) * pBC (b, c) / pB b` where `pB b > 0`, and `0` where `pB b = 0`.
No full-support hypothesis is used anywhere: at a zero-mass overlap value the nonnegativity and
marginal sum of a distribution force the corresponding joint masses to vanish, which is
`Dist.eq_zero_of_marginLeft_eq_zero`, `Dist.eq_zero_of_marginRight_eq_zero`, and
`Dist.eq_zero_of_marginB_eq_zero`.

## Main results

* `glue_marginAB`, `glue_marginBC`: the glued distribution has the supplied observations.
* `classicalCompare_glue`, `classical_compare_surjective`: every compatible pair of observations
  is realized by a joint distribution.
* `glue_condIndep`: the glued distribution is conditionally independent.
* `glue_compare_of_condIndep`, `condIndep_unique`, `eq_of_condIndep`: a conditionally independent
  distribution is the gluing of its own observations, so it is determined by them.
* `existsUnique_condIndep_completion`: unique existence of a conditionally independent completion
  of any compatible pair.
* `ClassicalCompletion`, `classicalCompletionEquiv`, `nonempty_classicalCompletion`,
  `subsingleton_condIndep_classicalCompletion`: the same statements in the fiber vocabulary of
  `Function.Pullback`.

Injectivity of `classicalCompare` is not claimed; it is false, and a counterexample belongs with
the classical controls.

## Conventions

Index types are arbitrary finite types. Neither `DecidableEq` nor `Nonempty` is assumed: a
distribution witnesses nonemptiness of its index type through `Dist.sum_eq_one`. The tripartite
index is right-associated, matching the quantum layer. The common `B` marginal of a datum `d` is
spelled `d.pAB.marginLeft`, equal to `d.pBC.marginRight` by `ClassicalDatum.overlap`.
-/

@[expose] public section

namespace Anamnesis

/-- A probability distribution on a finite type: a real-valued function that is nonnegative and
sums to one. -/
@[ext]
structure Dist (ι : Type*) [Fintype ι] where
  /-- The probability assigned to each point. -/
  val : ι → ℝ
  /-- Probabilities are nonnegative. -/
  nonneg : ∀ i, 0 ≤ val i
  /-- Probabilities sum to one. -/
  sum_eq_one : ∑ i, val i = 1

namespace Dist

section Binary

variable {m n : Type*} [Fintype m] [Fintype n]

/-- The marginal of a joint distribution on `m × n` obtained by summing out the left factor. -/
def marginLeft (p : Dist (m × n)) : Dist n where
  val b := ∑ a, p.val (a, b)
  nonneg _ := Finset.sum_nonneg fun _ _ => p.nonneg _
  sum_eq_one := by
    rw [← Fintype.sum_prod_type_right p.val]
    exact p.sum_eq_one

/-- The marginal of a joint distribution on `m × n` obtained by summing out the right factor. -/
def marginRight (p : Dist (m × n)) : Dist m where
  val a := ∑ b, p.val (a, b)
  nonneg _ := Finset.sum_nonneg fun _ _ => p.nonneg _
  sum_eq_one := by
    rw [← Fintype.sum_prod_type p.val]
    exact p.sum_eq_one

@[simp]
theorem marginLeft_apply (p : Dist (m × n)) (b : n) : p.marginLeft.val b = ∑ a, p.val (a, b) := rfl

@[simp]
theorem marginRight_apply (p : Dist (m × n)) (a : m) : p.marginRight.val a = ∑ b, p.val (a, b) :=
  rfl

/-- A zero-mass value of the left marginal forces every joint mass above it to vanish. This is the
zero-mass branch of the gluing construction, proved from nonnegativity and the marginal sum
alone. -/
theorem eq_zero_of_marginLeft_eq_zero (p : Dist (m × n)) {b : n} (hb : p.marginLeft.val b = 0)
    (a : m) : p.val (a, b) = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => p.nonneg _).mp hb a (Finset.mem_univ a)

/-- A zero-mass value of the right marginal forces every joint mass above it to vanish. -/
theorem eq_zero_of_marginRight_eq_zero (p : Dist (m × n)) {a : m} (ha : p.marginRight.val a = 0)
    (b : n) : p.val (a, b) = 0 :=
  (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => p.nonneg _).mp ha b (Finset.mem_univ b)

end Binary

section Tripartite

variable {ιA ιB ιC : Type*} [Fintype ιA] [Fintype ιB] [Fintype ιC]

/-- A sum over the right-associated triple index, expanded as `A`, then `B`, then `C`. -/
private theorem sum_triple (f : ιA × ιB × ιC → ℝ) : ∑ x, f x = ∑ a, ∑ b, ∑ c, f (a, b, c) := by
  simp [Fintype.sum_prod_type]

/-- A sum over the right-associated triple index, expanded as `B`, then `A`, then `C`. -/
private theorem sum_triple_bac (f : ιA × ιB × ιC → ℝ) :
    ∑ x, f x = ∑ b, ∑ a, ∑ c, f (a, b, c) := by
  rw [sum_triple, Finset.sum_comm]

/-- A sum over the right-associated triple index, expanded as `B`, then `C`, then `A`. -/
private theorem sum_triple_bca (f : ιA × ιB × ιC → ℝ) :
    ∑ x, f x = ∑ b, ∑ c, ∑ a, f (a, b, c) := by
  rw [sum_triple_bac]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The `AB` marginal of a joint distribution, summing out `C`. -/
def marginAB (p : Dist (ιA × ιB × ιC)) : Dist (ιA × ιB) where
  val x := ∑ c, p.val (x.1, x.2, c)
  nonneg _ := Finset.sum_nonneg fun _ _ => p.nonneg _
  sum_eq_one := by
    rw [Fintype.sum_prod_type' fun a b => ∑ c, p.val (a, b, c), ← sum_triple p.val]
    exact p.sum_eq_one

/-- The `BC` marginal of a joint distribution, summing out `A`. -/
def marginBC (p : Dist (ιA × ιB × ιC)) : Dist (ιB × ιC) where
  val x := ∑ a, p.val (a, x.1, x.2)
  nonneg _ := Finset.sum_nonneg fun _ _ => p.nonneg _
  sum_eq_one := by
    rw [Fintype.sum_prod_type' fun b c => ∑ a, p.val (a, b, c), ← sum_triple_bca p.val]
    exact p.sum_eq_one

/-- The `B` marginal of a joint distribution, summing out `A` and `C`. -/
def marginB (p : Dist (ιA × ιB × ιC)) : Dist ιB where
  val b := ∑ a, ∑ c, p.val (a, b, c)
  nonneg _ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => p.nonneg _
  sum_eq_one := by
    rw [← sum_triple_bac p.val]
    exact p.sum_eq_one

@[simp]
theorem marginAB_apply (p : Dist (ιA × ιB × ιC)) (a : ιA) (b : ιB) :
    p.marginAB.val (a, b) = ∑ c, p.val (a, b, c) := rfl

@[simp]
theorem marginBC_apply (p : Dist (ιA × ιB × ιC)) (b : ιB) (c : ιC) :
    p.marginBC.val (b, c) = ∑ a, p.val (a, b, c) := rfl

@[simp]
theorem marginB_apply (p : Dist (ιA × ιB × ιC)) (b : ιB) :
    p.marginB.val b = ∑ a, ∑ c, p.val (a, b, c) := rfl

/-- Reading the `B` marginal off the `AB` marginal gives the `B` marginal. -/
@[simp]
theorem marginLeft_marginAB (p : Dist (ιA × ιB × ιC)) : p.marginAB.marginLeft = p.marginB := rfl

/-- Reading the `B` marginal off the `BC` marginal gives the `B` marginal. -/
@[simp]
theorem marginRight_marginBC (p : Dist (ιA × ιB × ιC)) : p.marginBC.marginRight = p.marginB := by
  ext b
  simp only [marginRight_apply, marginBC_apply, marginB_apply]
  exact Finset.sum_comm

/-- The commuting square: the two ways of obtaining the `B` marginal of a joint distribution
agree. -/
theorem marginB_eq (p : Dist (ιA × ιB × ιC)) : p.marginAB.marginLeft = p.marginBC.marginRight := by
  rw [marginLeft_marginAB, marginRight_marginBC]

/-- A zero-mass value of the `B` marginal forces every joint mass above it to vanish. -/
theorem eq_zero_of_marginB_eq_zero {p : Dist (ιA × ιB × ιC)} {b : ιB} (hb : p.marginB.val b = 0)
    (a : ιA) (c : ιC) : p.val (a, b, c) = 0 := by
  have hab : ∑ c, p.val (a, b, c) = 0 :=
    p.marginAB.eq_zero_of_marginLeft_eq_zero (by rw [marginLeft_marginAB]; exact hb) a
  exact (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => p.nonneg _).mp hab c (Finset.mem_univ c)

end Tripartite

end Dist

section Comparison

variable {ιA ιB ιC : Type*} [Fintype ιA] [Fintype ιB] [Fintype ιC]

/-- The classical observation datum: an `AB` distribution and a `BC` distribution with the same
`B` marginal, as a compatible pair in the sense of `Function.Pullback`. -/
abbrev ClassicalDatum (ιA ιB ιC : Type*) [Fintype ιA] [Fintype ιB] [Fintype ιC] :=
  Function.Pullback (Dist.marginLeft (m := ιA) (n := ιB)) (Dist.marginRight (m := ιB) (n := ιC))

namespace ClassicalDatum

/-- The `AB` observation of a classical datum. -/
abbrev pAB (d : ClassicalDatum ιA ιB ιC) : Dist (ιA × ιB) := Function.Pullback.fst d

/-- The `BC` observation of a classical datum. -/
abbrev pBC (d : ClassicalDatum ιA ιB ιC) : Dist (ιB × ιC) := Function.Pullback.snd d

/-- The two observations of a classical datum agree on the overlap, so `d.pAB.marginLeft` is the
common `B` marginal. -/
theorem overlap (d : ClassicalDatum ιA ιB ιC) : d.pAB.marginLeft = d.pBC.marginRight :=
  Function.Pullback.comm d

/-- At a zero-mass overlap value the `AB` observation vanishes. -/
theorem pAB_eq_zero (d : ClassicalDatum ιA ιB ιC) {b : ιB} (hb : d.pAB.marginLeft.val b = 0)
    (a : ιA) : d.pAB.val (a, b) = 0 :=
  d.pAB.eq_zero_of_marginLeft_eq_zero hb a

/-- At a zero-mass overlap value the `BC` observation vanishes. -/
theorem pBC_eq_zero (d : ClassicalDatum ιA ιB ιC) {b : ιB} (hb : d.pAB.marginLeft.val b = 0)
    (c : ιC) : d.pBC.val (b, c) = 0 :=
  d.pBC.eq_zero_of_marginRight_eq_zero (by rw [← d.overlap]; exact hb) c

end ClassicalDatum

/-- The classical comparison: a joint distribution is compared with the pair of its `AB` and `BC`
marginals, which is compatible by `Dist.marginB_eq`. -/
def classicalCompare : Dist (ιA × ιB × ιC) → ClassicalDatum ιA ιB ιC :=
  Function.Pullback.lift Dist.marginAB Dist.marginBC Dist.marginB_eq

@[simp]
theorem classicalCompare_pAB (p : Dist (ιA × ιB × ιC)) :
    (classicalCompare p).pAB = p.marginAB := rfl

@[simp]
theorem classicalCompare_pBC (p : Dist (ιA × ιB × ιC)) :
    (classicalCompare p).pBC = p.marginBC := rfl

@[simp]
theorem classicalCompare_marginB (p : Dist (ιA × ιB × ιC)) :
    (classicalCompare p).pAB.marginLeft = p.marginB := rfl

/-- Two joint distributions have the same observations exactly when both marginals agree. -/
theorem classicalCompare_eq_iff {p : Dist (ιA × ιB × ιC)} {d : ClassicalDatum ιA ιB ιC} :
    classicalCompare p = d ↔ p.marginAB = d.pAB ∧ p.marginBC = d.pBC :=
  Function.Pullback.lift_eq_iff

end Comparison

section Glue

variable {ιA ιB ιC : Type*} [Fintype ιA] [Fintype ιB] [Fintype ιC]

/-- The value of the conditionally independent completion at `(a, b, c)`, with the zero-mass
branch explicit. -/
noncomputable def glueVal (d : ClassicalDatum ιA ιB ιC) (a : ιA) (b : ιB) (c : ιC) : ℝ :=
  if 0 < d.pAB.marginLeft.val b then
    d.pAB.val (a, b) * d.pBC.val (b, c) / d.pAB.marginLeft.val b
  else 0

theorem glueVal_nonneg (d : ClassicalDatum ιA ιB ιC) (a : ιA) (b : ιB) (c : ιC) :
    0 ≤ glueVal d a b c := by
  simp only [glueVal]
  split_ifs with hb
  · exact div_nonneg (mul_nonneg (d.pAB.nonneg _) (d.pBC.nonneg _)) hb.le
  · exact le_rfl

/-- Summing the completion over `C` recovers the `AB` observation, at every overlap value. -/
private theorem sum_glueVal_c (d : ClassicalDatum ιA ιB ιC) (a : ιA) (b : ιB) :
    ∑ c, glueVal d a b c = d.pAB.val (a, b) := by
  simp only [glueVal]
  split_ifs with hb
  · rw [← Finset.sum_div, ← Finset.mul_sum]
    have hsum : ∑ c, d.pBC.val (b, c) = d.pAB.marginLeft.val b := by
      rw [d.overlap, Dist.marginRight_apply]
    rw [hsum, mul_div_assoc, div_self hb.ne', mul_one]
  · rw [Finset.sum_const_zero]
    exact (d.pAB_eq_zero (le_antisymm (not_lt.mp hb) (d.pAB.marginLeft.nonneg b)) a).symm

/-- Summing the completion over `A` recovers the `BC` observation, at every overlap value. -/
private theorem sum_glueVal_a (d : ClassicalDatum ιA ιB ιC) (b : ιB) (c : ιC) :
    ∑ a, glueVal d a b c = d.pBC.val (b, c) := by
  simp only [glueVal]
  split_ifs with hb
  · rw [← Finset.sum_div, ← Finset.sum_mul]
    have hsum : ∑ a, d.pAB.val (a, b) = d.pAB.marginLeft.val b := rfl
    rw [hsum, mul_comm, mul_div_assoc, div_self hb.ne', mul_one]
  · rw [Finset.sum_const_zero]
    exact (d.pBC_eq_zero (le_antisymm (not_lt.mp hb) (d.pAB.marginLeft.nonneg b)) c).symm

/-- The conditionally independent completion of a classical datum: the gluing formula, with the
zero-mass branch of the overlap sent to zero. -/
noncomputable def glue (d : ClassicalDatum ιA ιB ιC) : Dist (ιA × ιB × ιC) where
  val x := glueVal d x.1 x.2.1 x.2.2
  nonneg _ := glueVal_nonneg d _ _ _
  sum_eq_one := by
    rw [Dist.sum_triple fun x => glueVal d x.1 x.2.1 x.2.2]
    simp only [sum_glueVal_c]
    rw [← Fintype.sum_prod_type' fun a b => d.pAB.val (a, b)]
    exact d.pAB.sum_eq_one

/-- The gluing formula. -/
theorem glue_apply (d : ClassicalDatum ιA ιB ιC) (a : ιA) (b : ιB) (c : ιC) :
    (glue d).val (a, b, c) =
      if 0 < d.pAB.marginLeft.val b then
        d.pAB.val (a, b) * d.pBC.val (b, c) / d.pAB.marginLeft.val b
      else 0 := rfl

/-- The gluing formula with the branch taken on vanishing rather than positive overlap mass. -/
theorem glue_apply' (d : ClassicalDatum ιA ιB ιC) (a : ιA) (b : ιB) (c : ιC) :
    (glue d).val (a, b, c) =
      if d.pAB.marginLeft.val b = 0 then 0
      else d.pAB.val (a, b) * d.pBC.val (b, c) / d.pAB.marginLeft.val b := by
  rw [glue_apply]
  by_cases hb : d.pAB.marginLeft.val b = 0
  · rw [ite_eq_left hb, ite_eq_right (by rw [hb]; exact lt_irrefl 0)]
  · rw [ite_eq_right hb, ite_eq_left (lt_of_le_of_ne (d.pAB.marginLeft.nonneg b) (Ne.symm hb))]

/-- The gluing formula where the overlap has positive mass. -/
theorem glue_apply_of_pos {d : ClassicalDatum ιA ιB ιC} {b : ιB}
    (hb : 0 < d.pAB.marginLeft.val b) (a : ιA) (c : ιC) :
    (glue d).val (a, b, c) = d.pAB.val (a, b) * d.pBC.val (b, c) / d.pAB.marginLeft.val b := by
  rw [glue_apply, ite_eq_left hb]

/-- The gluing formula where the overlap has zero mass. -/
theorem glue_apply_of_eq_zero {d : ClassicalDatum ιA ιB ιC} {b : ιB}
    (hb : d.pAB.marginLeft.val b = 0) (a : ιA) (c : ιC) : (glue d).val (a, b, c) = 0 := by
  rw [glue_apply', ite_eq_left hb]

/-- The glued distribution has the supplied `AB` observation. -/
@[simp]
theorem glue_marginAB (d : ClassicalDatum ιA ιB ιC) : (glue d).marginAB = d.pAB := by
  ext x
  obtain ⟨a, b⟩ := x
  exact sum_glueVal_c d a b

/-- The glued distribution has the supplied `BC` observation. -/
@[simp]
theorem glue_marginBC (d : ClassicalDatum ιA ιB ιC) : (glue d).marginBC = d.pBC := by
  ext x
  obtain ⟨b, c⟩ := x
  exact sum_glueVal_a d b c

/-- The glued distribution has the supplied `B` marginal. -/
@[simp]
theorem glue_marginB (d : ClassicalDatum ιA ιB ιC) : (glue d).marginB = d.pAB.marginLeft := by
  rw [← Dist.marginLeft_marginAB, glue_marginAB]

/-- Gluing is a section of the classical comparison: it realizes the supplied observations. -/
@[simp]
theorem classicalCompare_glue (d : ClassicalDatum ιA ιB ιC) : classicalCompare (glue d) = d :=
  Function.Pullback.ext (glue_marginAB d) (glue_marginBC d)

/-- The classical comparison is surjective: compatible observations are always realized by some
joint distribution. Injectivity is a separate question and is not claimed. -/
theorem classical_compare_surjective :
    Function.Surjective (classicalCompare (ιA := ιA) (ιB := ιB) (ιC := ιC)) :=
  fun d => ⟨glue d, classicalCompare_glue d⟩

end Glue

section CondIndep

variable {ιA ιB ιC : Type*} [Fintype ιA] [Fintype ιB] [Fintype ιC]

/-- Conditional independence of `A` and `C` given `B`, stated through the actual marginals of the
joint distribution and in the product form that needs no division. -/
def CondIndep (p : Dist (ιA × ιB × ιC)) : Prop :=
  ∀ a b c, p.val (a, b, c) * p.marginB.val b = p.marginAB.val (a, b) * p.marginBC.val (b, c)

/-- The glued distribution is conditionally independent. -/
theorem glue_condIndep (d : ClassicalDatum ιA ιB ιC) : CondIndep (glue d) := by
  intro a b c
  rw [glue_marginAB, glue_marginBC, glue_marginB, glue_apply]
  split_ifs with hb
  · exact div_mul_cancel₀ _ hb.ne'
  · have hb0 : d.pAB.marginLeft.val b = 0 :=
      le_antisymm (not_lt.mp hb) (d.pAB.marginLeft.nonneg b)
    rw [zero_mul, d.pAB_eq_zero hb0 a, zero_mul]

/-- A conditionally independent distribution is the gluing of its own observations. This is the
uniqueness statement; the zero-mass case is forced by nonnegativity and the marginal sum. -/
theorem glue_compare_of_condIndep {p : Dist (ιA × ιB × ιC)} (hp : CondIndep p) :
    p = glue (classicalCompare p) := by
  ext x
  obtain ⟨a, b, c⟩ := x
  rw [glue_apply]
  split_ifs with hb
  · rw [eq_div_iff hb.ne']
    exact hp a b c
  · exact Dist.eq_zero_of_marginB_eq_zero
      (le_antisymm (not_lt.mp hb) ((classicalCompare p).pAB.marginLeft.nonneg b)) a c

/-- Uniqueness among conditionally independent completions, including zero mass: a conditionally
independent distribution with the observations of `d` is the gluing of `d`. -/
theorem condIndep_unique {p : Dist (ιA × ιB × ιC)} (hp : CondIndep p)
    (d : ClassicalDatum ιA ιB ιC) (h₁ : p.marginAB = d.pAB) (h₂ : p.marginBC = d.pBC) :
    p = glue d := by
  have hd : classicalCompare p = d := classicalCompare_eq_iff.mpr ⟨h₁, h₂⟩
  rw [glue_compare_of_condIndep hp, hd]

/-- Two conditionally independent distributions with the same observations are equal. -/
theorem eq_of_condIndep {p q : Dist (ιA × ιB × ιC)} (hp : CondIndep p) (hq : CondIndep q)
    (h : classicalCompare p = classicalCompare q) : p = q := by
  rw [glue_compare_of_condIndep hp, glue_compare_of_condIndep hq, h]

/-- Every classical datum has exactly one conditionally independent completion. -/
theorem existsUnique_condIndep_completion (d : ClassicalDatum ιA ιB ιC) :
    ∃! p : Dist (ιA × ιB × ιC), classicalCompare p = d ∧ CondIndep p := by
  refine ⟨glue d, ⟨classicalCompare_glue d, glue_condIndep d⟩, ?_⟩
  rintro p ⟨hcomp, hci⟩
  rw [glue_compare_of_condIndep hci, hcomp]

end CondIndep

section Completion

variable {ιA ιB ιC : Type*} [Fintype ιA] [Fintype ιB] [Fintype ιC]

/-- The completion fiber of a classical datum: the joint distributions with the supplied
observations. -/
abbrev ClassicalCompletion (d : ClassicalDatum ιA ιB ιC) : Type _ :=
  {p : Dist (ιA × ιB × ιC) // classicalCompare p = d}

/-- A completion of `d` is exactly a joint distribution satisfying both marginal equations. -/
def classicalCompletionEquiv (d : ClassicalDatum ιA ιB ιC) :
    ClassicalCompletion d ≃ {p : Dist (ιA × ιB × ιC) // p.marginAB = d.pAB ∧ p.marginBC = d.pBC} :=
  Function.Pullback.fiberLiftEquiv (f := Dist.marginAB) (g := Dist.marginBC)
    (h := Dist.marginB_eq) d

/-- Every classical datum has a completion. -/
theorem nonempty_classicalCompletion (d : ClassicalDatum ιA ιB ιC) :
    Nonempty (ClassicalCompletion d) :=
  ⟨⟨glue d, classicalCompare_glue d⟩⟩

/-- Every classical datum has a conditionally independent completion. -/
theorem nonempty_condIndep_classicalCompletion (d : ClassicalDatum ιA ιB ιC) :
    Nonempty {p : ClassicalCompletion d // CondIndep p.1} :=
  ⟨⟨⟨glue d, classicalCompare_glue d⟩, glue_condIndep d⟩⟩

/-- The conditionally independent completions of a classical datum are unique when they exist. -/
theorem subsingleton_condIndep_classicalCompletion (d : ClassicalDatum ιA ιB ιC) :
    Subsingleton {p : ClassicalCompletion d // CondIndep p.1} :=
  ⟨fun x y => Subtype.ext (Subtype.ext (eq_of_condIndep x.2 y.2 (by rw [x.1.2, y.1.2])))⟩

end Completion

end Anamnesis
