# Anamnesis proof plan

This is the proposed N0 design record for [PROPOSAL.md](PROPOSAL.md) section 9:
the source-to-obligation map, mathlib/Amalgam API inventory, state/channel/support
conventions, planned theorem signatures, candidate entropy proof routes, and
witness calculations. The canonical recovery dependency chain is incomplete;
`REVIEW.md` records the corrections required for N0 acceptance. This document
is maintained as the plan changes.

PROPOSAL.md owns the enduring contract, README.md describes what is built, and
`REVIEW.md` carries the current coordination state. Nothing here is a claim that
a theorem is proved.

## Pinned revisions

| Component | Revision |
| --- | --- |
| Lean toolchain | `leanprover/lean4:v4.33.1` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474` (v4.33.1) |
| Amalgam | `3c4d560721018ede2f9af7e01e91e95cfb076a1e`, Apache-2.0 |

Amalgam is required by git in `lakefile.toml` and mathlib is inherited from it,
so both projects elaborate against one mathlib. Every mathlib path below is
relative to the mathlib checkout root and every Amalgam path to the Amalgam
root; line numbers are those of the pinned revisions. Every declaration named
here was read from that checkout or confirmed by `#check`/`#print` against it.

## Status legend

- **AVAILABLE** — a mathlib or Amalgam declaration discharges the obligation
  directly.
- **LOCAL** — routine, absent from every dependency, so Anamnesis states and
  proves it.
- **LOCAL-HEAVY** — substantive theorem work with no formal source in any
  library.

## Sources and notation

- **HJPW** — Hayden, Jozsa, Petz, Winter, arXiv:quant-ph/0304007v2. Base-2
  logarithms.
- **DGMM** — Di Giorgio, Mateus, Mera, arXiv:1902.10087.
- **DGM** — Di Giorgio, Mateus, arXiv:2005.13371.
- **Petz 2003** — [*Monotonicity of quantum relative entropy revisited*](https://arxiv.org/abs/quant-ph/0209053),
  sections 2–3. This primary source proves monotonicity and analyzes equality
  using operators on finite-dimensional Hilbert–Schmidt spaces. Its faithful
  hypotheses must be tracked explicitly when adapting the proof.

`cmi rho` abbreviates the conditional mutual information written
`I_rho(A:C | B)` in PROPOSAL section 5; it is also the planned Lean name, and
tables use it so that no cell carries a bare vertical bar. `S(rho‖sigma)` is
Umegaki relative entropy, `P_B` the support projection of `gamma_B`, and
`Theta_d`, `r_d`, `R_d^0`, `R_d` are as displayed in PROPOSAL sections 5 and 6.

## Conventions

C11, the naming and module layout convention, is stated under
[Module layout and milestone mapping](#module-layout-and-milestone-mapping).

### C1 — Index types

Three universe-`0` index types `ιA ιB ιC : Type`, each with `[Fintype]`,
`[DecidableEq]`, and `[Nonempty]`.

- `Fintype` is needed by `Matrix.trace` and by every sum.
- `DecidableEq` is needed by `Matrix.diagonal`, by
  `Matrix.IsHermitian.eigenvalues`, and by every scoped C\*-instance on matrices.
- `Nonempty` realizes PROPOSAL section 4's "positive dimension"; it is what makes
  a trace-one operator possible at all.

`Type` rather than `Type*`, because the local complete-positivity predicate
quantifies over ancilla index types and a universe-polymorphic quantification
there would force an awkward universe bump. Ancillas are `Fin k`, so nothing is
lost.

Orthonormal coordinates cover the stated Hilbert-space generality because a
finite-dimensional complex inner product space of dimension `n` has an
orthonormal basis, and `Matrix.IsHermitian.eigenvectorBasis` shows mathlib's own
spectral theory is stated in exactly this coordinate form. Invariance under the
choice of coordinates is C10.

### C2 — Product association

The tripartite index is right-associated: `ιA × ιB × ιC`, that is
`ιA × (ιB × ιC)`.

`Matrix.kroneckerMap` produces the index shape `(l × n)`, so `A ⊗ₖ (B ⊗ₖ C)` is
already right-associated and needs no reindex, while `(A ⊗ₖ B) ⊗ₖ C` needs
`Matrix.reindex (Equiv.prodAssoc ..) (Equiv.prodAssoc ..)`; `kronecker_assoc`
states precisely this. Right association is also Lean's own parse of
`ιA × ιB × ιC`.

The decision is forced by the central theorem rather than by aesthetics. Under
right association the two operations appearing in the closing equivalence are
reindex-free:

- `Tr_A ρ : Matrix (ιB × ιC) (ιB × ιC) ℂ` is the left partial trace of the binary
  product `ιA × (ιB × ιC)`;
- `(id_A ⊗ R_d) σ_AB` is the ampliation of a map
  `Matrix ιB ιB ℂ → Matrix (ιB × ιC) (ιB × ιC) ℂ` by the ancilla `ιA`.

The associator is confined to `Tr_C` and to the `C`-identity extension, which
appear only inside the support layer. The associator equivalences are
`Equiv.prodAssoc ιA ιB ιC : (ιA × ιB) × ιC ≃ ιA × ιB × ιC` and `Equiv.prodComm`;
both are in mathlib and neither needs a wrapper.

### C3 — Partial traces

Prove all laws once on a binary product, then instantiate. Both definitions and
two of the laws below were compiled against the pinned revision.

```lean
def traceRight (M : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ :=
  Matrix.of fun a a' => ∑ b : n, M (a, b) (a', b)

def traceLeft (M : Matrix (m × n) (m × n) ℂ) : Matrix n n ℂ :=
  Matrix.of fun b b' => ∑ a : m, M (a, b) (a, b')
```

Tripartite instances:

- `traceA M := traceLeft M` at `m := ιA`, `n := ιB × ιC`. Definitionally equal,
  no reindex.
- `traceC M := traceRight (M.submatrix ⇑(Equiv.prodAssoc ιA ιB ιC) ⇑(Equiv.prodAssoc ιA ιB ιC))`,
  with the pointwise computation lemma
  `traceC M (a, b) (a', b') = ∑ c, M (a, b, c) (a', b', c)` proved immediately.

Laws to prove for `traceRight`, mirrored for `traceLeft`:

1. Additivity and `ℂ`-linearity, plus a bundled `→ₗ[ℂ]` version.
2. Trace preservation, `(traceRight M).trace = M.trace`. Compiled by
   `simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]`.
3. Hermitian preservation, `M.IsHermitian → (traceRight M).IsHermitian`.
4. Positive-semidefiniteness preservation,
   `M.PosSemidef → (traceRight M).PosSemidef`, through
   `Matrix.posSemidef_iff_dotProduct_mulVec` in both directions, testing `M`
   against vectors `(a, b) ↦ x a * δ` summed over `b`.
5. Product law, `traceRight (X ⊗ₖ Y) = Y.trace • X`, compiled; symmetrically
   `traceLeft (X ⊗ₖ Y) = X.trace • Y`.
6. Identity-extension compatibility,
   `traceRight (X ⊗ₖ 1) = (Fintype.card n : ℂ) • X`, an instance of law 5 by
   `Matrix.trace_one`.
7. Adjointness, `(traceRight M * X).trace = (M * (X ⊗ₖ 1)).trace` and dually
   `(traceLeft M * Y).trace = (M * (1 ⊗ₖ Y)).trace`. This converts every marginal
   statement into a trace pairing and is the main tool for the marginal laws.
8. Reindex compatibility under `Matrix.reindex e f` for a product equivalence,
   needed once for the associator and once for local unitaries.

### C4 — Density operators

```lean
structure Density (ι : Type) [Fintype ι] [DecidableEq ι] where
  val : Matrix ι ι ℂ
  posSemidef : val.PosSemidef
  trace_eq_one : val.trace = 1
```

with a generated `@[ext] Density.ext` reducing equality to equality of `val`. A
structure rather than a subtype, because the two laws are then named projections
usable by dot notation downstream, and because PROPOSAL section 6 warns against a
return type that silently carries the theorem: naming the fields keeps visible
which properties are assumed and which are proved. Equality of states is equality
of matrices, per PROPOSAL section 4; no quotient by spectra or unitary orbits.

Derived: `Density.isHermitian := ρ.posSemidef.isHermitian`,
`Density.eigenvalues := ρ.isHermitian.eigenvalues`, and
`Density.eigenvalues_mem_Icc : ρ.eigenvalues i ∈ Set.Icc 0 1`, needed to apply
`Real.negMulLog_nonneg`.

### C5 — Square root, pseudo-inverse square root, support projection

```lean
noncomputable def sqrt (A : Matrix ι ι ℂ) : Matrix ι ι ℂ := CFC.sqrt A

noncomputable def invSqrt {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if 0 < x then (Real.sqrt x)⁻¹ else 0) A

noncomputable def supportProj {A : Matrix ι ι ℂ} (hA : A.IsHermitian) : Matrix ι ι ℂ :=
  cfc (fun x : ℝ => if x = 0 then 0 else 1) A
```

`invSqrt` and `supportProj` use the generic `cfc`, not `Matrix.IsHermitian.cfc`,
so that the whole generic rewriting API (`cfc_mul`, `cfc_comp`, `cfc_congr`,
`cfc_predicate`) applies. The discontinuity of the two functions at `0` is not an
obstacle: every continuity obligation is discharged uniformly by
`Matrix.finite_real_spectrum.continuousOn _`, since the real spectrum of a matrix
is finite. The mechanism was compiled:

```lean
example (A : Matrix ι ι ℂ) (f g : ℝ → ℝ) :
    cfc (fun x => f x * g x) A = cfc f A * cfc g A :=
  cfc_mul f g A (Matrix.finite_real_spectrum.continuousOn f)
    (Matrix.finite_real_spectrum.continuousOn g)
```

The autoParam's default tactic fails on a discontinuous `f`, so the proof is
supplied positionally; no eigen-decomposition bookkeeping is needed.
`Matrix.IsHermitian.cfc_eq` converts to the explicit
`eigenvectorUnitary * diagonal * star` form whenever a concrete witness needs
entries. The alternative of defining both operators directly by
`Matrix.IsHermitian.cfc`, which accepts a bare `ℝ → ℝ` with no continuity side
condition, is available and gives the same matrices, but it forfeits the generic
`cfc` lemmas and is therefore not the primary definition. On the spectrum of a
positive semidefinite matrix `supportProj` agrees with `cfc` of
`λ ↦ if 0 < λ then 1 else 0`, by `cfc_congr`.

`cfc_comp` additionally needs `ContinuousOn g (f '' spectrum ℝ a)`; that image is
finite too, so `(Matrix.finite_real_spectrum.image f).continuousOn g` discharges
it.

Lemmas required by PROPOSAL section 6, all local:

- `sqrt_posSemidef`, and `sqrt_mul_self : sqrt A * sqrt A = A` from
  `CFC.sqrt_mul_sqrt_self` with `hA.nonneg`;
- uniqueness `sqrt_eq_iff` from `CFC.sqrt_eq_iff`, which is PROPOSAL section 5's
  "unique positive semidefinite square root";
- `supportProj_isIdempotent`, `supportProj_posSemidef`, `supportProj_isHermitian`;
- `invSqrt_mul_self_mul_invSqrt : invSqrt hA * A * invSqrt hA = supportProj hA`,
  by `cfc_mul` twice and `cfc_congr` on the pointwise identity
  `(if 0 < x then (√x)⁻¹ else 0) * (x * (if 0 < x then (√x)⁻¹ else 0)) = if x = 0 then 0 else 1`
  restricted to the nonnegative spectrum;
- `supportProj_mul_self_eq : supportProj hA * A = A` and `A * supportProj hA = A`;
- `sqrt_mul_invSqrt : sqrt A * invSqrt hA = supportProj hA`;
- support containment from a marginal equation: if `traceLeft σ = γ` with support
  projection `P_B`, then `σ = (1 ⊗ₖ P_B) * σ * (1 ⊗ₖ P_B)`. Route: the
  trace-pairing adjointness C3.7 plus `Matrix.PosSemidef.trace_eq_zero_iff`
  applied to the positive semidefinite matrix
  `(1 ⊗ₖ (1 - P_B)) * σ * (1 ⊗ₖ (1 - P_B))`, whose trace is `((1 - P_B) * γ).trace = 0`.

The full list of support statements, including the ones that replace the sources'
invertibility steps, is in [Singular supports](#singular-supports).

### C6 — Identity extensions

```lean
def extA (Y : Matrix (ιB × ιC) (ιB × ιC) ℂ) : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ :=
  (1 : Matrix ιA ιA ℂ) ⊗ₖ Y

def extB (X : Matrix ιB ιB ℂ) : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ :=
  (1 : Matrix ιA ιA ℂ) ⊗ₖ (X ⊗ₖ (1 : Matrix ιC ιC ℂ))

def extC (X : Matrix (ιA × ιB) (ιA × ιB) ℂ) : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ :=
  Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
    (X ⊗ₖ (1 : Matrix ιC ιC ℂ))
```

`extA` and `extB` are reindex-free; only `extC` carries the associator, as
designed in C2. All three are unital `ℂ`-algebra homomorphisms; prove `map_one`,
`map_mul`, `map_add`, and `map_star` for each from `Matrix.mul_kronecker_mul`,
`Matrix.one_kronecker_one`, `Matrix.conjTranspose_kronecker`, and
`Matrix.kroneckerMap_reindex`. Operator products in PROPOSAL section 5 are then
literal products in `Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ`, never products of
incompatibly sized matrices.

### C7 — Channels

Decision: a local finite representation, with the complete-positivity meaning
proved, and mathlib's `CompletelyPositiveMap` supplied as a one-directional
bridge in a leaf module that nothing in the main chain imports.

Ampliation, built on `Matrix.comp` so that the later bridge to `CStarMatrix.map`
is entrywise on both sides:

```lean
def ampliate (ιE : Type) [Fintype ιE] [DecidableEq ιE]
    (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) :
    Matrix (ιE × ιB) (ιE × ιB) ℂ →ₗ[ℂ] Matrix (ιE × ιD) (ιE × ιD) ℂ
```

acting as `M ↦ Matrix.comp _ _ _ _ _ (((Matrix.comp _ _ _ _ _).symm M).map Φ)`,
that is
`(ampliate ιE Φ M) (e, d) (e', d') = Φ (Matrix.of fun b b' => M (e, b) (e', b')) d d'`.

The meaning is exactly PROPOSAL section 4's "positivity after tensoring with the
identity on every finite ancilla":

```lean
def IsCompletelyPositive (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k × ιB) (Fin k × ιB) ℂ),
    M.PosSemidef → (ampliate (Fin k) Φ M).PosSemidef

structure IsChannel (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ) : Prop where
  cp : IsCompletelyPositive Φ
  tp : ∀ M, (Φ M).trace = M.trace
```

`Fin k` rather than an arbitrary index type, exactly as mathlib's
`CompletelyPositiveMap` does, to avoid a universe parameter; the
arbitrary-`Fintype` version is a lemma proved by `Fintype.equivFinOfCardEq` and
`Matrix.posSemidef_submatrix_equiv`, mirroring
`CompletelyPositiveMap.map_cstarMatrix_nonneg`.

The Petz map is constructed in Kraus form, so the working sufficient condition is

```lean
theorem isCompletelyPositive_of_kraus {κ : Type} [Fintype κ]
    (K : κ → Matrix ιD ιB ℂ) (Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ)
    (h : ∀ X, Φ X = ∑ i, K i * X * (K i)ᴴ) : IsCompletelyPositive Φ
```

proved from `Matrix.PosSemidef.mul_mul_conjTranspose_same` and
`Matrix.posSemidef_sum` after observing
`ampliate ιE Φ M = ∑ i, (1 ⊗ₖ K i) * M * (1 ⊗ₖ K i)ᴴ`.

Reasons for not making mathlib's interface the primary definition:

- `Matrix ιB ιB ℂ` is not a `NonUnitalCStarAlgebra` by default; a probe reports
  `failed to synthesize NonUnitalCStarAlgebra (Matrix n n ℂ)`. Two scoped
  namespaces, `MatrixOrder` and `Matrix.Norms.L2Operator`, must be opened before
  the `→CP` type even elaborates, and opening `Matrix.Norms.L2Operator` fixes a
  global norm on every matrix type in the project.
- Discharging `map_cstarMatrix_nonneg'` means proving `0 ≤ M.map φ` in
  `CStarMatrix (Fin k) (Fin k) (Matrix ιB ιB ℂ)`, whose order is the abstract
  `StarOrderedRing` order. No mathlib lemma relates that to `Matrix.PosSemidef`
  of the flattened `Matrix (Fin k × ιB) (Fin k × ιB) ℂ`; searched for and not
  found. Supplying it means proving a local star-algebra equivalence
  `Matrix I I (Matrix J J ℂ) ≃⋆ₐ Matrix (I × J) (I × J) ℂ` (mathlib has the plain
  algebra version `Matrix.compAlgEquiv` and the star law
  `Matrix.conjTranspose_comp'`, but no packaged `compStarAlgEquiv`) and then
  transporting `CStarAlgebra.nonneg_iff_eq_star_mul_self` across it.
- That bridge is worth having, and PROPOSAL section 8 asks that a local
  representation "prove its complete-positivity meaning". Making it a
  prerequisite of the Petz construction would put an abstract C\*-order argument
  on the critical path of a finite-matrix theorem, so it is a leaf module,
  `Channel/CStarBridge`, built in N2 and imported only by `Status`.

`id_A ⊗ R` on matrices means `ampliate ιA R`: the input is `Matrix (ιA × ιB)`,
the output `Matrix (ιA × (ιB × ιC))`, which is the canonical tripartite index by
C2. No reindex.

### C8 — Classical distributions

Decision: `ι → ℝ` with explicit nonnegativity and sum-one hypotheses, not `PMF`.

```lean
structure Dist (ι : Type) [Fintype ι] where
  val : ι → ℝ
  nonneg : ∀ i, 0 ≤ val i
  sum_eq_one : ∑ i, val i = 1
```

`PMF ι` is `{f : ι → ℝ≥0∞ // HasSum f 1}`, verified by `#print`. Three reasons
against it:

1. The diagonal embedding needs `(p i : ℂ)`. From `ℝ≥0∞` that is
   `((p i).toReal : ℂ)`, and every algebraic step would carry a `≠ ⊤` side
   condition.
2. The classical glue divides by `p_B b` and branches on `p_B b = 0`. In `ℝ` with
   an explicit branch that is a two-case computation; in `ℝ≥0∞` the truncated
   arithmetic makes the branch invisible in the syntax and easy to get subtly
   wrong, which is the failure mode PROPOSAL section 6 warns about.
3. The entropy layer is `Real.negMulLog`-valued and the quantum eigenvalues are
   already real, so `ℝ` is where the classical and quantum sides meet.

`Dist` is `Fintype`-only; `DecidableEq` is required additionally by
`diagonalEmbed`.

### C9 — Entropy

```lean
noncomputable def vonNeumannEntropy (ρ : Density ι) : ℝ :=
  ∑ i, Real.negMulLog (ρ.eigenvalues i)

noncomputable def cmi (ρ : Density (ιA × ιB × ιC)) : ℝ :=
  vonNeumannEntropy (marginalAB ρ) + vonNeumannEntropy (marginalBC ρ)
    - vonNeumannEntropy (marginalB ρ) - vonNeumannEntropy ρ
```

Eigenvalues come from `Matrix.IsHermitian.eigenvalues`, counted with
multiplicity because that function is indexed by `ι` itself.
`Real.negMulLog_zero` is the `0 log 0 = 0` convention and `Real.log` is the
natural logarithm, so PROPOSAL section 5's definition is met without a side
convention. Conditional mutual information uses the actual marginals of `ρ`, not
supplied data.

### C10 — Transport

Local unitary conjugation by `U ⊗ₖ (V ⊗ₖ W)` for `U ∈ unitaryGroup ιA ℂ` and so
on, with the corresponding binary conjugations on `ιA × ιB` and `ιB × ιC`. The
invariance statements to prove: conjugation sends `Density` to `Density`; it
commutes with each partial trace up to the corresponding smaller conjugation; it
commutes with `compare`; it preserves `IsStarNormal (Theta d)`; it intertwines
`recover` on both sides; and it preserves `vonNeumannEntropy` and `cmi`. The
comparison-level statement is an instance of
`Function.Pullback.fiberLiftCongr`, so the fiber transport is Amalgam's, not new.
Reindexing along an `Equiv` of index types is treated the same way and is what
shows the matrix representation covers the stated Hilbert-space generality.

## API inventory

Every entry was confirmed by `#check`/`#print` against the pinned checkout or by
a quoted `rg` hit at the stated line.

### Matrices, trace, Hermitian, conjugate transpose

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `Matrix` | `Data/Matrix/Defs.lean` | `Matrix m n α`; `Matrix.of` is the defeq constructor equiv |
| `Matrix.trace` | `LinearAlgebra/Matrix/Trace.lean` | `[Fintype n] [AddCommMonoid R] → Matrix n n R → R`; unnormalized |
| `Matrix.trace_one` | `LinearAlgebra/Matrix/Trace.lean:146` | `trace (1 : Matrix n n ℂ) = Fintype.card n`, matching PROPOSAL section 4 |
| `Matrix.trace_mul_comm` | `LinearAlgebra/Matrix/Trace.lean:158` | Rectangular `(A * B).trace = (B * A).trace`, which the Petz cyclicity arguments need |
| `Matrix.trace_conjTranspose` | `LinearAlgebra/Matrix/Trace.lean:77` | |
| `Matrix.trace_smul`, `trace_sub`, `trace_diagonal` | `LinearAlgebra/Matrix/Trace.lean` | Linearity and the diagonal computation |
| `Matrix.conjTranspose` | `LinearAlgebra/Matrix/ConjTranspose.lean` | Notation `ᴴ` under `open Matrix` |
| `Matrix.star_eq_conjTranspose` | `LinearAlgebra/Matrix/ConjTranspose.lean` | `star M = Mᴴ`; how the `star`-based C\*-API meets `ᴴ` |
| `Matrix.IsHermitian` | `LinearAlgebra/Matrix/Hermitian.lean` | Definitionally `Aᴴ = A` |
| `Matrix.isHermitian_comp_iff` | `LinearAlgebra/Matrix/Hermitian.lean:125` | The matrix-of-matrices bridge for Hermitianness |
| `Matrix.conjTranspose_comp'` | `LinearAlgebra/Matrix/Hermitian.lean:121` | Conjugate transpose commutes with `Matrix.comp` on square blocks |
| `Matrix.diagonal` | `LinearAlgebra/Matrix/Diagonal.lean` | Carrier of the classical embedding |
| `Matrix.reindex`, `Matrix.submatrix` | `LinearAlgebra/Matrix/Reindex.lean`, `Data/Matrix/Defs.lean` | `reindex e f M = M.submatrix e.symm f.symm` |

### Positive semidefiniteness

At this revision `Matrix.PosSemidef` is not the dot-product form. `#print` gives

```lean
def Matrix.PosSemidef {n R} [Ring R] [PartialOrder R] [StarRing R] (M : Matrix n n R) : Prop :=
  M.IsHermitian ∧ ∀ (x : n →₀ R), 0 ≤ x.sum fun i xi => x.sum fun j xj => star xi * M i j * xj
```

a `Finsupp`-quantified quadratic-form condition with no `Fintype n` hypothesis.
The familiar dot-product characterization is a separate lemma.

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `Matrix.PosSemidef` | `LinearAlgebra/Matrix/PosDef.lean:59` | As printed above |
| `Matrix.PosDef` | `LinearAlgebra/Matrix/PosDef.lean:161` | |
| `Matrix.posSemidef_iff_dotProduct_mulVec` | `LinearAlgebra/Matrix/PosDef.lean:297` | The `[Fintype n]` bridge to `A.IsHermitian ∧ ∀ x, 0 ≤ star x ⬝ᵥ A *ᵥ x` |
| `Matrix.PosSemidef.isHermitian` | `LinearAlgebra/Matrix/PosDef.lean:77` | Projection to `IsHermitian` |
| `Matrix.PosSemidef.add` | `LinearAlgebra/Matrix/PosDef.lean:102` | Needs `[AddLeftMono R]` |
| `Matrix.PosSemidef.smul` | `LinearAlgebra/Matrix/PosDef.lean:107` | Scalar `0 ≤ r` |
| `Matrix.PosSemidef.zero`, `.one` | `LinearAlgebra/Matrix/PosDef.lean:113,115` | `.one` needs `[StarOrderedRing R] [DecidableEq n]` |
| `Matrix.PosSemidef.diagonal` | `LinearAlgebra/Matrix/PosDef.lean:62` | `0 ≤ d → (diagonal d).PosSemidef`; the classical embedding's positivity |
| `Matrix.posSemidef_diagonal_iff` | `LinearAlgebra/Matrix/PosDef.lean:71` | `@[simp]`, the iff form |
| `Matrix.PosSemidef.conjTranspose_mul_mul_same` | `LinearAlgebra/Matrix/PosDef.lean:313` | `(Bᴴ * A * B).PosSemidef`, `[Fintype n] [Finite m]` |
| `Matrix.PosSemidef.mul_mul_conjTranspose_same` | `LinearAlgebra/Matrix/PosDef.lean:321` | `(B * A * Bᴴ).PosSemidef`; the shape the Petz candidate needs |
| `Matrix.posSemidef_conjTranspose_mul_self` | `LinearAlgebra/Matrix/PosDef.lean:356` | `(Aᴴ * A).PosSemidef` |
| `Matrix.posSemidef_self_mul_conjTranspose` | `LinearAlgebra/Matrix/PosDef.lean:365` | `(A * Aᴴ).PosSemidef`; gives `recover_posSemidef` for `Θ Θᴴ` directly |
| `Matrix.PosSemidef.trace_nonneg` | `LinearAlgebra/Matrix/PosDef.lean:349` | `[Fintype n] [AddLeftMono R]` |
| `Matrix.posSemidef_submatrix_equiv` | `LinearAlgebra/Matrix/PosDef.lean:144` | Transport of positivity under reindexing |
| `Matrix.posSemidef_sum` | `LinearAlgebra/Matrix/PosDef.lean:148` | Finite sums; needed for the Kraus form |
| `Matrix.PosSemidef.diag_nonneg` | `LinearAlgebra/Matrix/PosDef.lean:138` | `0 ≤ A i i` |
| `Matrix.trace_conjTranspose_mul_self_eq_zero_iff` | `LinearAlgebra/Matrix/PosDef.lean:375` | `(Aᴴ * A).trace = 0 ↔ A = 0` |
| `Matrix.PosDef.fromBlocks₁₁` | `LinearAlgebra/Matrix/PosDef.lean:563` | Schur complement; requires a `PosDef` and `Invertible` corner |
| `Matrix.PosDef.fromBlocks₂₂` | `LinearAlgebra/Matrix/PosDef.lean:582` | Same, other corner |
| `Matrix.PosSemidef.trace_eq_zero_iff` | `Analysis/Matrix/PosDef.lean:52` | `A.trace = 0 ↔ A = 0` for positive semidefinite `A`; the workhorse for support containments |
| `Matrix.PosSemidef.eigenvalues_nonneg` | `Analysis/Matrix/PosDef.lean:42` | |
| `Matrix.IsHermitian.posSemidef_iff_eigenvalues_nonneg` | `Analysis/Matrix/PosDef.lean:34` | |
| `Matrix.PosSemidef.dotProduct_mulVec_zero_iff` | `Analysis/Matrix/Order.lean:138` | `star x ⬝ᵥ A *ᵥ x = 0 ↔ A *ᵥ x = 0`; the kernel/support characterization |
| `Matrix.posSemidef_iff_isHermitian_and_spectrum_nonneg` | `Analysis/Matrix/Order.lean:168` | |

### The Loewner order and the C\*-algebra view of matrices

`Analysis/Matrix/Order.lean` is central and is not named in PROPOSAL section 8.
Its order instances are scoped: `open scoped MatrixOrder` is required.

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `Matrix.instPreOrder`, `Matrix.instPartialOrder` | `Analysis/Matrix/Order.lean:50,78` | `A ≤ B := (B - A).PosSemidef`, scoped instances |
| `Matrix.le_iff` | `Analysis/Matrix/Order.lean:58` | `A ≤ B ↔ (B - A).PosSemidef`, by `Iff.rfl` |
| `Matrix.nonneg_iff_posSemidef` | `Analysis/Matrix/Order.lean:60` | `0 ≤ A ↔ A.PosSemidef` |
| `Matrix.PosSemidef.nonneg`, `Matrix.LE.le.posSemidef` | `Analysis/Matrix/Order.lean:62` | The two directions |
| `Matrix.instIsOrderedAddMonoid` | `Analysis/Matrix/Order.lean:86` | scoped |
| `Matrix.instNonnegSpectrumClass` | `Analysis/Matrix/Order.lean:93` | scoped, `[Fintype n]` |
| `Matrix.instStarOrderedRing` | `Analysis/Matrix/Order.lean:105` | scoped, `[Fintype n]`; gives `0 ≤ A ↔ ∃ B, A = star B * B` |
| `Matrix.instCStarAlgebra` | `Analysis/CStarAlgebra/Matrix.lean:294` | `noncomputable`, `scoped[Matrix.Norms.L2Operator]`; with `MatrixOrder` also open, `CStarAlgebra (Matrix n n ℂ)` and `NonUnitalCStarAlgebra (Matrix n n ℂ)` synthesize, and without those scopes they do not |
| `Matrix.instIsometricContinuousFunctionalCalculus` | `Analysis/Matrix/Order.lean:345` | Declared under `open scoped Norms.L2Operator` |
| `CStarAlgebra.nonneg_iff_eq_star_mul_self` | `Analysis/CStarAlgebra/…` | `0 ≤ a ↔ ∃ b, a = star b * b` |
| `Matrix.PosSemidef.kronecker` | `Analysis/Matrix/Order.lean:213` | `[Finite n] [Finite m]`; already present, do not reprove |
| `Matrix.PosDef.kronecker` | `Analysis/Matrix/Order.lean:224` | |
| `Matrix.PosSemidef.posDef_iff_isUnit` | `Analysis/Matrix/Order.lean:181` | Faithfulness test |
| `Matrix.PosSemidef.posDef_iff_det_ne_zero` | `Analysis/Matrix/Order.lean:200` | |
| `Matrix.isStrictlyPositive_iff_posDef` | `Analysis/Matrix/Order.lean:191` | |

### Spectral theorem, eigenvalues, continuous functional calculus

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `Matrix.IsHermitian.eigenvalues` | `Analysis/Matrix/Spectrum.lean:65` | `A.IsHermitian → n → ℝ`, indexed by `n`, multiplicity included |
| `Matrix.IsHermitian.eigenvalues₀` | `Analysis/Matrix/Spectrum.lean:58` | `Fin (Fintype.card n) → ℝ`, antitone |
| `Matrix.IsHermitian.eigenvectorBasis` | `Analysis/Matrix/Spectrum.lean:69` | `OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n)` |
| `Matrix.IsHermitian.eigenvectorUnitary` | `Analysis/Matrix/Spectrum.lean:87` | Valued in `↥(Matrix.unitaryGroup n 𝕜)`, not a bare matrix |
| `Matrix.IsHermitian.spectral_theorem` | `Analysis/Matrix/Spectrum.lean:141` | Stated through `Unitary.conjStarAlgAut`, that is `U * · * star U` |
| `Matrix.IsHermitian.trace_eq_sum_eigenvalues` | `Analysis/Matrix/Spectrum.lean:238` | Ties `trace = 1` to the eigenvalue list for entropy |
| `Matrix.IsHermitian.det_eq_prod_eigenvalues` | `Analysis/Matrix/Spectrum.lean:191` | |
| `Matrix.IsHermitian.spectrum_real_eq_range_eigenvalues` | `Analysis/Matrix/Spectrum.lean:211` | |
| `Matrix.IsHermitian.eigenvalues_mem_spectrum_real` | `Analysis/Matrix/Spectrum.lean:81` | |
| `Matrix.IsHermitian.eigenvalues_eq_zero_iff` | `Analysis/Matrix/Spectrum.lean:217` | `hA.eigenvalues = 0 ↔ A = 0` |
| `Matrix.IsHermitian.rank_eq_card_non_zero_eigs` | `Analysis/Matrix/Spectrum.lean:200` | Rank of a support projection |
| `Matrix.finite_real_spectrum` | `Analysis/Matrix/Spectrum.lean:33` | No Hermitian hypothesis; `(spectrum ℝ A).Finite`, with an anonymous `Finite (spectrum ℝ A)` instance just below |
| `Matrix.IsHermitian.cfc` | `Analysis/Matrix/HermitianFunctionalCalculus.lean:132` | `A.IsHermitian → (ℝ → ℝ) → Matrix n n 𝕜`, a bare `f` with no continuity side condition |
| `Matrix.IsHermitian.cfc_eq` | `Analysis/Matrix/HermitianFunctionalCalculus.lean:143` | `cfc f A = hA.cfc f`; the bridge from the generic API to the explicit triple product |
| `Matrix.IsHermitian.charpoly_cfc_eq` | `Analysis/Matrix/HermitianFunctionalCalculus.lean:152` | |
| `Matrix.IsHermitian.instContinuousFunctionalCalculus` | `Analysis/Matrix/HermitianFunctionalCalculus.lean:97` | A genuine `instance` |
| `cfc` | `Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Unital.lean:307` | `noncomputable irreducible_def cfc (f : R → R) (a : A) : A` |
| `cfc_apply`, `cfc_mul`, `cfc_comp`, `cfc_id`, `cfc_const`, `cfc_zero`, `cfc_one`, `cfc_congr`, `cfc_predicate` | same file | Continuity requirements are `autoParam (ContinuousOn f (spectrum R a))`; `cfc_congr` needs only `Set.EqOn f g (spectrum R a)`; `cfc_predicate f a` needs nothing, so `cfc f A` is always self-adjoint |
| `Set.Finite.continuousOn` | `Topology/Separation/Basic.lean:810` | `[T1Space X] (hs : s.Finite) (f : X → Y) : ContinuousOn f s` |
| `CFC.sqrt` | `Analysis/SpecialFunctions/ContinuousFunctionalCalculus/Rpow/Basic.lean:236` | `cfcₙ NNReal.sqrt a`; needs `PartialOrder`, `StarOrderedRing`, `NonnegSpectrumClass ℝ A`, non-unital CFC, all available under `open scoped MatrixOrder` |
| `CFC.sqrt_eq_iff` | `…/Rpow/Basic.lean:287` | `CFC.sqrt a = b ↔ b * b = a` for `0 ≤ a`, `0 ≤ b`; uniqueness of the positive square root |
| `CFC.sqrt_mul_sqrt_self` | `…/Rpow/Basic.lean:265` | |
| `CFC.sqrt_unique` | `…/Rpow/Basic.lean:283` | |
| `CFC.sqrt_nonneg`, `sq_sqrt`, `sqrt_sq`, `sqrt_eq_cfc` | same file | `sqrt_eq_cfc : CFC.sqrt a = cfc (⇑NNReal.sqrt) a` |
| `CFC.rpow` | `…/Rpow/Basic.lean` | Present; not needed if `CFC.sqrt` and a bare `cfc` are used |
| `CFC.monotone_sqrt`, `CFC.concaveOn_sqrt` | `…/Rpow/Order.lean:78,119` | |
| `CFC.monotone_nnrpow`, `CFC.concaveOn_rpow` | `…/Rpow/Order.lean:63,150` | |
| `CFC.log` | `…/ExpLog/Basic.lean:121` | |
| `CFC.exp_log`, `CFC.log_exp` | `…/ExpLog/Basic.lean:171,164` | |
| `CFC.log_monotoneOn` | `…/ExpLog/Order.lean:76` | Operator monotonicity of `log` on strictly positive elements |
| `CFC.concaveOn_log` | `…/ExpLog/Order.lean:102` | Operator concavity of `log`; gives the `sigma`-convexity half of route (a) step 5 |
| `Matrix.PosSemidef.inv_sqrt` | `Analysis/Matrix/Order.lean:131` | `(CFC.sqrt A)⁻¹ = CFC.sqrt A⁻¹` |
| `Matrix.PosSemidef.det_sqrt` | `Analysis/Matrix/Order.lean:153` | |

`Matrix.PosSemidef.sqrt` does not exist at this revision: a probe reports
`Unknown constant Matrix.PosSemidef.sqrt`, and `Analysis/Matrix/Order.lean`
labels its remaining wrapper section `sqrtDeprecated`. `CFC.sqrt` is the
replacement, and `Matrix.PosSemidef.posSemidef_sqrt` and
`Matrix.PosSemidef.sqrt_mul_self` are likewise absent.

### Kronecker product and reindexing

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `Matrix.kroneckerMap` | `LinearAlgebra/Matrix/Kronecker.lean:55` | `Matrix l m α → Matrix n p β → Matrix (l × n) (m × p) γ`; left factor first, single product |
| `Matrix.kronecker`, `⊗ₖ` | `LinearAlgebra/Matrix/Kronecker.lean:274,278` | `scoped[Kronecker] infixl:100 " ⊗ₖ " => Matrix.kroneckerMap (· * ·)` |
| `Matrix.kronecker_apply` | `LinearAlgebra/Matrix/Kronecker.lean:283` | `(A ⊗ₖ B) (i₁, i₂) (j₁, j₂) = A i₁ j₁ * B i₂ j₂`, `@[simp]` |
| `Matrix.mul_kronecker_mul` | `LinearAlgebra/Matrix/Kronecker.lean:382` | `(A * B) ⊗ₖ (A' * B') = (A ⊗ₖ A') * (B ⊗ₖ B')`, the mixed-product law |
| `Matrix.kronecker_assoc` | `LinearAlgebra/Matrix/Kronecker.lean:388` | `reindex (prodAssoc ..) (prodAssoc ..) ((A ⊗ₖ B) ⊗ₖ C) = A ⊗ₖ (B ⊗ₖ C)` |
| `Matrix.kronecker_assoc'` | `LinearAlgebra/Matrix/Kronecker.lean:393` | The `submatrix ⇑(prodAssoc _ _ _).symm` form; simp-normal |
| `Matrix.kroneckerMap_assoc₁` | `LinearAlgebra/Matrix/Kronecker.lean:191` | The general `f/g/f'/g'` version |
| `Matrix.trace_kronecker` | `LinearAlgebra/Matrix/Kronecker.lean:398` | `(A ⊗ₖ B).trace = A.trace * B.trace` |
| `Matrix.conjTranspose_kronecker` | `LinearAlgebra/Matrix/Kronecker.lean:408` | `(x ⊗ₖ y)ᴴ = xᴴ ⊗ₖ yᴴ`; the name `Matrix.kroneckerMap_conjTranspose` does not exist |
| `Matrix.one_kronecker_one` | `LinearAlgebra/Matrix/Kronecker.lean:368` | `(1 ⊗ₖ 1) = 1`, `@[simp]` |
| `Matrix.diagonal_kronecker_diagonal` | `LinearAlgebra/Matrix/Kronecker.lean:324` | Central to the classical specialization |
| `Matrix.kronecker_diagonal`, `Matrix.diagonal_kronecker` | `LinearAlgebra/Matrix/Kronecker.lean:328,332` | One-sided versions |
| `Matrix.zero_kronecker`, `kronecker_zero`, `add_kronecker`, `kronecker_add`, `smul_kronecker`, `kronecker_smul` | `LinearAlgebra/Matrix/Kronecker.lean:296–314` | Bilinearity |
| `Matrix.kroneckerMap_reindex` | `LinearAlgebra/Matrix/Kronecker.lean:164` | Kronecker commutes with reindexing on all four indices |
| `Matrix.kroneckerBilinear` | `LinearAlgebra/Matrix/Kronecker.lean:288` | The bundled bilinear map |
| `Equiv.prodAssoc`, `Equiv.prodComm` | `Logic/Equiv/Basic.lean` | `(α × β) × γ ≃ α × β × γ` and `α × β ≃ β × α` |

### Matrices of matrices, the ampliation carrier

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `Matrix.comp` | `Data/Matrix/Composition.lean:37` | `Matrix I J (Matrix K L R) ≃ Matrix (I × K) (J × L) R`, explicit type arguments |
| `Matrix.compAddEquiv` | `Data/Matrix/Composition.lean:121` | `≃+` version |
| `Matrix.compLinearEquiv` | `Data/Matrix/Composition.lean:165` | `≃ₗ[R₀]` version |
| `Matrix.compRingEquiv` | `Data/Matrix/Composition.lean:140` | `Matrix I I (Matrix J J R) ≃+* Matrix (I × J) (I × J) R` |
| `Matrix.compAlgEquiv` | `Data/Matrix/Composition.lean:178` | `≃ₐ[K]` version, square case |
| `Matrix.comp_diagonal_diagonal`, `comp_symm_diagonal`, `comp_single_single`, `comp_symm_single`, `comp_one`, `comp_transpose`, `isUnit_comp_iff` | `Data/Matrix/Composition.lean:45–195` | Computation lemmas |

### Complete positivity

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `CompletelyPositiveMap` | `Analysis/CStarAlgebra/CompletelyPositiveMap.lean:50` | Extends `A₁ →ₗ[ℂ] A₂` with `map_cstarMatrix_nonneg'` over `CStarMatrix (Fin k) (Fin k) A₁`; notation `→CP`, scoped to `CStarAlgebra` |
| `CompletelyPositiveMapClass` | same file | The order-only morphism class; linearity deliberately excluded |
| `CompletelyPositiveMap.map_cstarMatrix_nonneg` | same file | Upgrades `Fin k` to any `[Fintype n]` ancilla by reindexing |
| `NonUnitalStarAlgHomClass.instCompletelyPositiveMapClass` | `Analysis/CStarAlgebra/CompletelyPositiveMap.lean:151` | Non-unital star algebra homs are completely positive; gives complete positivity of `X ↦ X ⊗ I_C` once that map is exhibited as a star algebra hom |
| `CStarMatrix` | `Analysis/CStarAlgebra/CStarMatrix.lean:44` | `def CStarMatrix m n A := Matrix m n A`, a type synonym carrying the C\*-norm |
| `CStarMatrix.ofMatrix`, `ofMatrixₗ`, `ofMatrixRingEquiv`, `ofMatrixStarAlgEquiv` | `Analysis/CStarAlgebra/CStarMatrix.lean:54,249,369,382` | The identity equivalences in bundled form |
| `CStarMatrix.instNonUnitalCStarAlgebra`, `instCStarAlgebra` | `Analysis/CStarAlgebra/CStarMatrix.lean:800,…` | |

A probe confirms that with `open scoped MatrixOrder Matrix.Norms.L2Operator` the
type `(Matrix n n ℂ) →CP (Matrix m m ℂ)` elaborates for `[Fintype] [DecidableEq]`
index types. Only the type elaborates cheaply; see C7 for the decision.

### Normality, entropy scalars, finite probability

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `IsStarNormal` | `Algebra/Star/SelfAdjoint.lean:55` | Single field `star_comm_self : Commute (star x) x` over `[Mul R] [Star R]`; for a matrix this is `Θᴴ * Θ = Θ * Θᴴ`, the proposal's test verbatim |
| `isStarNormal_iff` | same file | `IsStarNormal x ↔ Commute (star x) x` |
| `Real.negMulLog` | `Analysis/SpecialFunctions/Log/NegMulLog.lean:164` | `negMulLog = fun x ↦ -x * log x` |
| `Real.negMulLog_zero` | `…/NegMulLog.lean:170` | `@[simp]`; the `0 log 0 = 0` convention PROPOSAL section 5 requires, holding because `Real.log 0 = 0` |
| `Real.negMulLog_one` | `…/NegMulLog.lean:172` | `@[simp]` |
| `Real.negMulLog_nonneg` | `…/NegMulLog.lean:174` | Needs `0 ≤ x` and `x ≤ 1`; the upper bound on density eigenvalues is a local lemma from `trace = 1` and nonnegativity |
| `Real.negMulLog_mul` | `…/NegMulLog.lean:177` | `negMulLog (x*y) = y * negMulLog x + x * negMulLog y`, the chain rule behind classical conditional entropy |
| `Real.strictConcaveOn_negMulLog`, `Real.concaveOn_negMulLog` | `…/NegMulLog.lean:224,227` | Concavity on `Set.Ici 0`; the route to subadditivity and to the equality case |
| `Real.negMulLog_le_one_sub_self` | `…/NegMulLog.lean:234` | Gives Klein's inequality in route (a) step 2 |
| `Real.mul_log_nonneg`, `Real.mul_log_nonpos` | `…/NegMulLog.lean:147,153` | |
| `Real.sqrt`, `Real.rpow` | `Analysis/Real/Sqrt.lean`, `Analysis/SpecialFunctions/Pow/Real.lean` | |
| `PMF` | `Probability/ProbabilityMassFunction/Basic.lean:46` | `{f : α → ℝ≥0∞ // HasSum f 1}`; not used, see C8 |
| `Finset.sum`, `Fintype.sum_prod_type` | `Algebra/BigOperators/…` | `Fintype.sum_prod_type` turns a sum over `ιA × ιB` into an iterated sum; used in the compiled partial-trace probes |
| `InformationTheory.klDiv_map_le`, `klDiv_comp_right_le` | `InformationTheory/KullbackLeibler/DataProcessing.lean:159,185` | Measure-theoretic and `ℝ≥0∞`-valued; optional, not on the route |
| `InformationTheory.klDiv_eq_zero_iff` | `InformationTheory/KullbackLeibler/Basic.lean:377` | Same |
| `InformationTheory.klDiv_compProd_eq_add` | `InformationTheory/KullbackLeibler/ChainRule.lean:204` | Same |

### Amalgam

| Declaration | File | Exact form / hypotheses |
| --- | --- | --- |
| `Function.Pullback` | mathlib `Data/Set/Prod.lean:477` | `abbrev Function.Pullback (f : X → Y) (g : Z → Y) := {p : X × Z // f p.1 = g p.2}`; `Y : Sort*`, `X Z : Type*` |
| `Function.Pullback.fst`, `.snd` | mathlib `Data/Set/Prod.lean:483,486` | The two projections |
| `Function.mapPullback` | mathlib `Data/Set/Prod.lean:501` | Functoriality along a map of spans |
| `Function.Pullback.mk` | `Amalgam/Core/Comparison.lean:50` | `abbrev mk (l : L) (r : R) (h : p l = q r) : p.Pullback q` |
| `Function.Pullback.comm` | `Amalgam/Core/Comparison.lean:59` | `p c.fst = q c.snd` |
| `Function.Pullback.ext`, `mk_eq_mk` | `Amalgam/Core/Comparison.lean:62,69` | A compatible pair is determined by its projections |
| `Function.Pullback.lift` | `Amalgam/Core/Comparison.lean:79` | `(f : G → L) (g : G → R) (h : ∀ x, p (f x) = q (g x)) : G → p.Pullback q`; pointwise commutation is the primitive form |
| `Function.Pullback.fst_lift`, `snd_lift`, `fst_comp_lift`, `snd_comp_lift` | `Amalgam/Core/Comparison.lean:85–94` | Projection laws, all `rfl` |
| `Function.Pullback.lift_eq_iff` | `Amalgam/Core/Comparison.lean:97` | `lift f g h x = c ↔ f x = c.fst ∧ g x = c.snd`; turns a fiber membership into the two marginal equations |
| `Function.Pullback.lift_unique` | `Amalgam/Core/Comparison.lean:111` | Universal property |
| `Function.Pullback.fiberLiftEquiv` | `Amalgam/Core/Comparison.lean:127` | `{x // lift f g h x = c} ≃ {x // f x = c.fst ∧ g x = c.snd}`; the closing fiber identification of PROPOSAL section 4 |
| `Function.Pullback.isEmpty_fiber_lift_iff` | `Amalgam/Core/Comparison.lean:146` | Empty-fiber criterion; the Bell control |
| `Function.Pullback.nonempty_fiber_lift_iff` | `Amalgam/Core/Comparison.lean:151` | |
| `Function.Pullback.subsingleton_fiber_lift_iff` | `Amalgam/Core/Comparison.lean:157` | |
| `Function.Pullback.nonempty_unique_fiber_lift_iff` | `Amalgam/Core/Comparison.lean:164` | |
| `Function.Pullback.existsUnique_lift_eq_iff` | `Amalgam/Core/Comparison.lean:169` | |
| `Function.Pullback.injective_lift_iff`, `surjective_lift_iff`, `bijective_lift_iff` and the `_forall_` variants | `Amalgam/Core/Comparison.lean:181–224` | `surjective_lift_iff` is the classical-surjectivity control of PROPOSAL section 7 |
| `Function.Pullback.fiberFstEquiv`, `fiberSndEquiv` | `Amalgam/Core/Comparison.lean:225,242` | |
| `Function.Pullback.swap`, `congr`, `fiberLiftCongr` | `Amalgam/Core/Comparison.lean:261,297,338` | `fiberLiftCongr` is the transport law behind local-unitary invariance |
| `Function.nonempty_fiber_iff_mem_range` | `Amalgam/Core/Fiber.lean:62` | |
| `Function.isEmpty_fiber_iff_notMem_range` | `Amalgam/Core/Fiber.lean:67` | |
| `Function.subsingleton_fiber_iff` | `Amalgam/Core/Fiber.lean:74` | |
| `Function.injective_iff_subsingleton_fiber` | `Amalgam/Core/Fiber.lean:80` | |
| `Function.surjective_iff_nonempty_fiber` | `Amalgam/Core/Fiber.lean:86` | |
| `Function.bijective_iff_nonempty_unique_fiber` | `Amalgam/Core/Fiber.lean:91` | |
| `Equiv.fiberCongr` | `Amalgam/Core/Fiber.lean:113` | Transport of a fiber along equivalences intertwining two maps |
| `Equiv.fiberEquivPreimage` | `Amalgam/Core/Fiber.lean:160` | `{x // f x = y} ≃ f ⁻¹' {y}` |

`Amalgam/Core/Reduction.lean` (`Function.Pullback.map`, `Observed`,
`observedMap`, `observedEquivRange`, `mem_range_map_iff`) and
`Amalgam/System/Restriction.lean` (`RestrictionSystem`, `FamilyMap`,
`Compatible`, `CompatibleFamily`, `Hom`, `mapFamily`) were read and nothing in
either is consumed by this proof route: Anamnesis varies the joint density
operator over a single fixed span, does not vary the restriction system, and
observes no coarser overlap. `Amalgam/System/Zigzag*` is context only.
`Amalgam/Status.lean` is a model to imitate, not to import.

Import only `Amalgam.Core.Fiber` and `Amalgam.Core.Comparison`. Importing the
root `Amalgam` module would pull in the Models and the Status manifest.

### Confirmed absent from the pinned mathlib

`rg` over `Mathlib/` returns no hits for `partialTrace`, `PartialTrace`,
`traceLeft`, `traceRight`, `partial trace`, `Stinespring`, `ChoiMatrix`,
`StrongSubadditivity`, `TracePreserving`, `trace-preserving`, and no
matrix-theoretic hits for `Kraus`, `Choi`, `ptrace`, `vonNeumann`. The three
`Kraus` hits are the author name Christian Krause. `Matrix.blockDiag` exists in
`Data/Matrix/Block.lean` but is a block selector, not a partial trace.

There is no von Neumann entropy, no quantum relative entropy, no density
operator, no Lieb concavity, no Loewner theorem, no operator convexity of
`x ↦ x log x` (`Analysis/SpecialFunctions/ContinuousFunctionalCalculus/ExpLog/Order.lean`
lists it as future work in its own header), and no joint convexity of any
divergence on operators.

| Missing | Consequence |
| --- | --- |
| `Matrix.trace_submatrix_equiv`, trace invariance under an `Equiv` | `exact?` fails on `(A.submatrix e e).trace = A.trace`; a one-line local lemma by `Finset.sum_equiv`, needed constantly by the associator |
| `Matrix.PosSemidef.sqrt` and its API | Replaced by `CFC.sqrt`; any source written against the old name must be re-derived |
| Any partial trace | The whole of C3 |
| Kraus, Choi, Stinespring | The complete-positivity criterion C7 |
| von Neumann entropy, subadditivity, strong subadditivity | The whole of `Anamnesis/Entropy.lean` |
| Petz recovery map, HJPW structure theorem | The core of N3 |
| A positivity bridge between `CStarMatrix k k (Matrix n n ℂ)` and `Matrix (k × n) (k × n) ℂ` | Blocks direct use of `CompletelyPositiveMap`; see C7 |
| `Matrix.compStarAlgEquiv`, the star version of `Matrix.compAlgEquiv` | Needed by the same bridge; `Matrix.compAlgEquiv` and `Matrix.conjTranspose_comp'` together make it short |
| A `PosSemidef`/`Matrix.comp` compatibility lemma | The same bridge |

## Source-to-obligation map

Section numbers in the first column are PROPOSAL sections.

| Obligation | Source result and its hypotheses | Status | Milestone |
| --- | --- | --- | --- |
| Density operator type `D(H)`: `PosSemidef` and `trace = 1`, unnormalized trace with `Tr(I) = dim H` (4) | No source states this; `Matrix.PosSemidef` and `Matrix.trace_one` give `trace 1 = Fintype.card n`, matching the convention | LOCAL | N1 |
| Partial traces `Tr_A`, `Tr_B`, `Tr_C` on `Matrix (a × b × c)`, their computation laws, trace preservation (4, 5) | HJPW section III writes `T = id_AB ⊗ Tr`; no formal source, and mathlib has no partial trace | LOCAL | N1 |
| Channel naturality `Tr_A ∘ (id_A ⊗ R) = R ∘ Tr_A` (4, 5) | Same: used silently by HJPW section III and by route (b) step 1, stated nowhere. It is a statement about `ampliate`, which C11 places in `Channel.lean`, so it lands with the channel layer rather than with the partial traces | LOCAL | N2 |
| Overlap agreement set `P` as a pullback of the two maps into `D(H_B)` (4) | Amalgam `Function.Pullback`, `mk`, `comm` | AVAILABLE (Amalgam) | N1 |
| `Completion(d)` identified with the generic comparison fiber, both marginal equations visible (4) | Amalgam `Function.Pullback.lift`, `fiberLiftEquiv`, `nonempty_fiber_lift_iff`, `subsingleton_fiber_lift_iff` | AVAILABLE (Amalgam) plus LOCAL glue | N1 |
| Tensor associators, swaps, identity extension, fixed order `A,B,C` (4, 8) | `Matrix.kronecker`, `mul_kronecker_mul`, `kronecker_assoc`, `trace_kronecker`, `kroneckerMap_reindex` | AVAILABLE in part, plus LOCAL | N1, N2 |
| `Markov rho` defined operationally by an existential CPTP `R : B(H_B) → B(H_BC)` with `rho = (id_A ⊗ R)(rho_AB)` (5) | HJPW eq (11); DGMM Definition 2; DGM Definition 4.1. All three use the same operational definition with no hypotheses | LOCAL (definition) | N3 |
| The `R(rho_B) = rho_BC` law (5) | DGM section 4, the sentence after Definition 4.1, stated without proof | LOCAL | N3 |
| von Neumann entropy `S(rho) = -∑ λ_i log λ_i`, natural logs, `0 log 0 = 0` (5) | HJPW section I. mathlib has no von Neumann entropy; ingredients are `Matrix.IsHermitian.eigenvalues`, `Real.negMulLog`, `trace_eq_sum_eigenvalues` | LOCAL | N3 |
| Umegaki relative entropy on pairs with support inclusion, `+∞` otherwise (3, 5) | HJPW section III; DGM Definition B.1, identical. mathlib has only the classical measure-theoretic `klDiv` | LOCAL | N3 |
| `0 ≤ cmi rho`, strong subadditivity (5) | Lieb–Ruskai 1973, HJPW eq (1); derived in HJPW section III from Uhlmann eq (7); derived in DGM Corollary B.1 from Theorem B.1 with `rho_2 = rho_AB ⊗ I_C/d_C`, `phi = Tr_A`. No formal source | LOCAL-HEAVY | N3 |
| Monotonicity of relative entropy under a CPTP map (5, prerequisite) | HJPW eq (7), attributed to Uhlmann 1977 and Lindblad 1975; DGM Theorem B.1, whose only hypothesis is `supp rho_1 ⊆ supp rho_2` | LOCAL-HEAVY | N3 |
| Entropy bridge forward, `Markov rho → cmi rho = 0` (5) | HJPW section V, eq (11) with eqs (4), (5), (6), (7); DGMM Proposition 2, citing HJPW; DGM Lemma 4.1 (1 ⇔ 2), which assumes `rho_ABC` invertible | LOCAL-HEAVY | N3 |
| Entropy bridge reverse, `cmi rho = 0 → Markov rho` (5) | HJPW Theorem 3 (Petz, 1986/1988) plus eqs (8), (10), (11). No invertibility in the statement; eq (8) is asserted only on the support of `T sigma` | LOCAL-HEAVY | N3 |
| Canonical Petz recovery: the recovering channel is the one built from `rho`'s own marginals (3, 5, 6) | HJPW eqs (8), (10), (11), `R̂ = R̂_{rho_BC}` with `R̂(X) = rho_BC^{1/2}((rho_B^{-1/2} X rho_B^{-1/2}) ⊗ I_C) rho_BC^{1/2}`; DGMM eq (10); DGM Lemma 4.1 item 3 | LOCAL-HEAVY | N3 |
| `Theta_d`, `r_d`, and the spectral `gamma_B^{-1/2}` (5) | DGMM Theorem 2 (`Theta_ABC = rho_BC^{1/2} rho_B^{-1/2} rho_AB^{1/2}`), eq (19) `rho = Theta Theta†`; DGM Lemma 4.2. Both write `rho_B^{-1/2}` as an inverse, not as a support-restricted spectral function | LOCAL | N2 |
| Criterion, reverse: `Theta_d` normal → a Markov completion exists (5) | DGMM Theorem 2 (⇐), items (i)–(iii), eqs (19)–(22). Uses `rho_B^{-1/2} rho_B rho_B^{-1/2} = I` (eq 21), an invertibility step, and cites CPTP-ness of the Petz map to Sutter rather than proving it | LOCAL | N3 |
| Criterion, forward: a Markov completion exists → `Theta_d` normal (5) | DGMM Theorem 2 (⇒), eqs (17), (18), via HJPW Theorem 6, whose proof runs through Koashi–Imoto. DGMM eq (17) drops a factor: the direct sum carries `p_j^{1/2}`, not `p_j` | LOCAL-HEAVY | N3 |
| The completion is `r_d` and is unique among Markov completions (5) | Asserted by DGMM Theorem 2 and DGM Lemma 4.2; neither paper proves uniqueness in the Markov class | LOCAL-HEAVY | N3 |
| Round trips `compare (recover d) = d` and `recover (compare rho) = rho` for Markov `rho` (5) | Not stated in any source in this form; follows from the criterion plus the marginal laws | LOCAL | N3 |
| Markov fiber is always a subsingleton, nonempty exactly under the test (5) | Not in the sources; the Amalgam fiber vocabulary applies | LOCAL-HEAVY for nonemptiness | N3 |
| Entropy-gap law `S(r_d) - S(rho) = cmi rho` for every `rho` in `Completion(d)` (5) | Implicit in DGMM section 3 and DGM Lemma 4.2; the identity is algebra once the marginals of `r_d` are known and `cmi (r_d) = 0` | LOCAL | N3 |
| Maximum entropy in the fiber, `S(rho) ≤ S(r_d)` with equality iff `rho = r_d` (5) | DGMM Theorem 1; DGM Lemma 4.2, first sentence. Neither proves the equality case | LOCAL | N3 |
| Support containments `sigma_AB = (I_A ⊗ P_B) sigma_AB (I_A ⊗ P_B)`, `tau_BC = (P_B ⊗ I_C) tau_BC (P_B ⊗ I_C)`, and their square-root forms (6) | Not stated in any source; both papers work under invertibility | LOCAL | N2 |
| `gamma_B^{-1/2} gamma_B gamma_B^{-1/2} = P_B` (6) | Contradicts DGMM eq (21), which uses `= I` | LOCAL | N2 |
| Complete positivity of `R_d^0` (6) | DGMM section 3 cites Sutter; DGM's Lemma 4.1 proof says complete positivity "comes for free from the Hermitianicity" of the square roots, which is not a proof | LOCAL | N2 |
| Trace identity `Tr(R_d^0 X) = Tr(P_B X)`, so `R_d^0` is not trace preserving on the full algebra (6) | Absent from every source; both papers assert CPTP outright | LOCAL | N2 |
| Full extension `R_d(X) = R_d^0(X) + Tr((I_B - P_B) X) tau_BC` is CPTP, agrees with `R_d^0` on `P_B X P_B`, `R_d(gamma_B) = tau_BC`, `(id_A ⊗ R_d)(sigma_AB) = r_d` (6) | Absent from every source | LOCAL | N2 |
| Unconditional laws for `r_d`: positive semidefinite, `Tr r_d = 1`, `Tr_A r_d = tau_BC` (6) | DGMM Theorem 2 items (i), (ii), eq (21) | LOCAL | N2 |
| Conditional law `Tr_C(r_d) = sigma_AB ↔ Theta_d Theta_d† = Theta_d† Theta_d` (6) | DGMM eq (22) proves only "normal → `Tr_C(r_d) = sigma_AB`", the reverse direction here, which is algebraic. The forward direction `Tr_C r_d = sigma_AB → normal` is in no source. `Tr_C(Theta† Theta) = sigma_AB` holds unconditionally, so its hypothesis yields `Tr_C(Theta Theta† - Theta† Theta) = 0`. For an arbitrary operator that partial-trace equation does not imply normality; the statement required here is not about arbitrary operators but about the constrained `Theta_d` of an overlap-agreeing datum, where the theorem asserts the two conditions are equivalent. The forward direction is obtained through route (c), canonical recovery in both tensor orders, so it is exactly as heavy as that route | LOCAL-HEAVY for the forward direction | N3 |
| Classical gluing `p_*`, normalization, both marginals, conditional independence, uniqueness including zero mass (7) | HJPW Theorem 1 and eq (3), stated for `P_B(b) ≠ 0` and proved in three lines | LOCAL | N1 |
| Diagonal embedding of distributions, `S(rho_P) = H(P)`, marginals to marginals (7) | HJPW section I, `rho_P = ∑ P(x)|x⟩⟨x|`, `Tr_Y rho_P = rho_{P|X}` | LOCAL | N1, N4 |
| Classical conditional independence ↔ operational Markovness of the diagonal embedding (7) | HJPW Theorem 1 gives the classical half only; the bridge to the quantum operational definition is stated nowhere | LOCAL | N3, N4 |
| Pure-marginal extension lemma: any extension of a pure `AB` state is that state tensored with a state on `C` (7) | Absent from all three sources | LOCAL | N2 |
| Bell obstruction: two Bell marginals agree on a maximally mixed `B` yet `Completion` is empty (7) | Absent; follows from the extension lemma | LOCAL | N2 |
| W-state certificate: the `001` diagonal entry of `Theta Theta*` is `1/4` and that of `Theta* Theta` is `1/6` (7) | PROPOSAL section 7's own calculation; DGMM Corollary 1 only reports a numerical search for such an example | LOCAL | N0 arithmetic, N3 in Lean |
| Fourth control: constant `B`, two fair bits, one Markov and one non-Markov state with equal marginals (7) | Absent from the sources | LOCAL | N4 |
| Transport and local-unitary invariance of comparison, criterion, reconstruction (8) | Absent; `Matrix.IsHermitian.eigenvectorUnitary` and `Matrix.IsUnit.posSemidef_star_left_conjugate_iff` (`LinearAlgebra/Matrix/PosDef.lean:392`) are the relevant mathlib tools | LOCAL | N4 |

## Proof route

### (a) Strong subadditivity, `0 ≤ I_rho(A:C | B)`

The N0 candidate route uses joint operator concavity of the parallel sum
`(L,T) ↦ L (L+T)⁻¹ T`, initially for positive definite `L,T`, proved from the
Schur complement criterion. For singular inputs, this ordinary-inverse
formula needs a separate support or limit treatment.

This route is provisional. Before building its infrastructure in N3, start
from Petz 2003 sections 2–3 and map its finite-dimensional monotonicity and
equality proof to exact local lemmas, including the extension to singular
states. Its relative modular operator is a linear operator on matrices with
the Hilbert–Schmidt inner product, not a requirement to formalize general
von Neumann algebra modular theory. The steps below remain a candidate route,
not a mandatory implementation sequence.

1. **Vectorization.** `M_n(ℂ)` as a Hilbert space with the Hilbert–Schmidt inner
   product; left and right multiplication by `rho` and `sigma` become the
   commuting positive semidefinite matrices `L_rho = rho ⊗ₖ 1` and
   `R_sigma = 1 ⊗ₖ sigmaᵀ` on the index type `n × n`. LOCAL, mechanical.
   Support: `Matrix.kronecker`, `mul_kronecker_mul`, `Matrix.PosSemidef.kronecker`.

2. **Relative entropy in vectorized form.** For `supp rho ⊆ supp sigma`,

   ```text
   S(rho‖sigma) = ⟨vec 1, L_rho (log L_rho − log R_sigma) vec 1⟩
                = ⟨vec rho^{1/2}, (log L_rho − log R_sigma) vec rho^{1/2}⟩
   ```

   Proof by the joint eigenbasis `|e_i⟩⟨f_j|`, giving
   `∑_{ij} |⟨e_i|f_j⟩|² (λ_i log λ_i − λ_i log μ_j)`. LOCAL, moderate. The
   left-multiplication factor `L_rho` is what makes the expansion carry `λ_i` in
   both terms; dropping it would compute a different quantity. This form also
   yields **Klein's inequality** `0 ≤ S(rho‖sigma)` for states directly from
   `Real.negMulLog_le_one_sub_self` plus the fact that `p_ij = |⟨e_i|f_j⟩|²` is
   doubly stochastic: the pointwise bound is summed against `p`, and the sum
   telescopes to `1 − 1 = 0` only because both `∑_j p_ij = 1` and
   `∑_i p_ij = 1` hold. LOCAL, easy, and no operator inequality is needed.

3. **Joint operator concavity of the parallel sum** `L : T = L (L+T)⁻¹ T`, via
   the Anderson–Duffin variational characterization

   ```text
   L : T = max { Y = Y* : [[L − Y, −Y], [−Y, T − Y]] ≥ 0 }
   ```

   equivalently `diag(L, T) ≥ [[Y, Y], [Y, Y]]`. In the scalar case the
   determinant condition reads `lt − y(l+t) ≥ 0`, that is `y ≤ lt/(l+t)`. The
   constraint set is superadditive in `(L, T)`, which is what turns the maximum
   into a jointly concave function. LOCAL-HEAVY but elementary and
   finite-dimensional. Support: `Matrix.PosDef.fromBlocks₁₁`, with the Schur
   complement taken with respect to the `L − Y` corner, giving
   `T − Y − Y (L − Y)⁻¹ Y ≥ 0`; its `PosDef`/`Invertible` hypothesis on that
   corner forces an `L + ε` regularization plus a limit, or a separate
   positive-semidefinite Schur lemma proved locally.

4. **Scalar integral representation** `-log t = ∫_0^∞ (1/(t+s) - 1/(1+s)) ds` for
   `t > 0`, lifted through the functional calculus. LOCAL-HEAVY: the operator
   integral and its convergence are the work; the scalar identity is routine.

5. **Joint convexity of `(rho, sigma) ↦ S(rho‖sigma)`.** The integrand actually
   used is the perspective of `t log t`. For `t > 0`,

   ```text
   t log t = ∫_0^∞ [ t/(1+s) − 1 + s/(t+s) ] ds
   ```

   and hence, for `x, y > 0`,

   ```text
   x log(x/y) = ∫_0^∞ [ x/(1+s) − y + s·y²/(x+sy) ] ds
   ```

   lifted to the commuting pair `(L_rho, R_sigma)`. The first two terms are
   linear in `(x, y)`. The third carries all the content: `y²/(x+sy)` is jointly
   convex because of the parallel-sum identity

   ```text
   T (L + sT)⁻¹ T = (1/s²) (sT − L : sT)
   ```

   which on the commuting pair `(L_rho, R_sigma)` equals `T² (L + sT)⁻¹`, the
   form the integrand uses. Its right side is `sT` minus a jointly concave
   function of `(L, T)`, so the whole is jointly convex; the integral of
   pointwise convex integrands is convex; and
   `(rho, sigma) ↦ (L_rho, R_sigma)` is linear. LOCAL, given steps 3
   and 4. Half of the statement is already free: `sigma ↦ -Tr(rho log sigma)` is
   convex immediately from `CFC.concaveOn_log` plus positivity of
   `X ↦ Tr(rho X)`. The missing half is convexity in `rho`, which is operator
   convexity of `x ↦ x log x`; mathlib does not have it, and the parallel-sum
   route obtains the joint statement without it.

6. **Monotonicity under a CPTP map.** Two ingredients:

   - Choi's theorem, to extract Kraus operators `K_i` from an abstract completely
     positive `Λ`, then the isometry `V|ψ⟩ = ∑_i K_i|ψ⟩ ⊗ |i⟩` with
     `V*V = ∑ K_i* K_i = 1` from trace preservation, giving `Λ(X) = Tr_E(V X V*)`.
     LOCAL-HEAVY; mathlib has neither Choi nor Stinespring.
   - Invariance of `S(·‖·)` under `X ↦ V X V*` for an isometry `V` (LOCAL, easy)
     and monotonicity under `Tr_E`, obtained from joint convexity by twirling:
     `(1/d²) ∑_{jk} (1 ⊗ W_{jk}) X (1 ⊗ W_{jk})* = Tr_E(X) ⊗ 1/d` for the `d²`
     discrete Weyl operators on the ancilla. LOCAL-HEAVY, but a finite explicit
     sum identity.

7. **Strong subadditivity.** Specialize step 6 as in DGM Corollary B.1:
   `rho_1 = rho_ABC`, `rho_2 = rho_AB ⊗ (I_C / d_C)`, `Φ = Tr_A`. Then
   `S(rho_1‖rho_2) = S(rho_AB) - S(rho_ABC) + log d_C` and
   `S(Φ rho_1‖Φ rho_2) = S(rho_B) - S(rho_BC) + log d_C`, and the inequality is
   exactly `0 ≤ I_rho(A:C | B)`. LOCAL, easy given step 6. This `sigma` is
   preferable to HJPW's `rho_A ⊗ rho_BC` (section III, eq (5)) for the inequality
   alone, because `supp rho_ABC ⊆ supp rho_AB ⊗ H_C` makes the support hypothesis
   automatic. HJPW's `sigma` is still required for the equality analysis in route
   (c), where the tensor factorization of `sigma` is what produces
   `T̂ = id_A ⊗ R̂` (HJPW eq (10)).

Steps 3, 4, and 6 have substantial unproved dependencies. The forward entropy
bridge requires monotonicity under arbitrary CPTP recovery maps, but that
requirement does not force a Kraus extraction, Stinespring dilation, or twirling
proof. Petz 2003 supplies a direct route using the adjoint map and its Schwarz
inequality. Choose infrastructure by the complete inequality-and-equality
argument it supports; no line-count or implementation-time estimate settles
that choice.

### (b) `Markov rho → I_rho(A:C | B) = 0`

Hypothesis: a CPTP `R : B(H_B) → B(H_BC)` with `rho = (id_A ⊗ R)(rho_AB)`, where
`rho_AB = Tr_C rho`.

1. `R(rho_B) = rho_BC`, by applying `Tr_A` to the hypothesis and using
   `Tr_A ∘ (id_A ⊗ R) = R ∘ Tr_A`. LOCAL, easy. This is PROPOSAL section 5's
   `R(rho_B) = rho_BC` law, and it is the only place trace preservation of `R` is
   not yet used.
2. Support facts needed for finiteness:
   `supp rho_ABC ⊆ supp rho_A ⊗ supp rho_BC` and
   `supp rho_AB ⊆ supp rho_A ⊗ supp rho_B`. Both reduce to the single lemma
   `supp rho ⊆ supp (Tr_2 rho) ⊗ H_2`, applied twice and intersected. LOCAL.
   Without them, HJPW eqs (4) and (5) are equalities of `+∞` and certify nothing,
   which is exactly PROPOSAL section 3's warning.
3. The two relative-entropy identities, HJPW eqs (4) and (5):
   `S(rho_AB‖rho_A ⊗ rho_B) = S(rho_A) + S(rho_B) - S(rho_AB)` and
   `S(rho_ABC‖rho_A ⊗ rho_BC) = S(rho_A) + S(rho_BC) - S(rho_ABC)`. Each needs
   `log(X ⊗ Y) = log X ⊗ 1 + 1 ⊗ log Y` on the joint support. LOCAL, moderate.
4. HJPW eq (6): subtracting,
   `S(rho_ABC‖rho_A ⊗ rho_BC) - S(rho_AB‖rho_A ⊗ rho_B) = I_rho(A:C | B)`. LOCAL,
   arithmetic.
5. `≥ 0` is strong subadditivity, route (a) applied with `T = Tr_C`, giving
   `S(rho_ABC‖rho_A ⊗ rho_BC) ≥ S(rho_AB‖rho_A ⊗ rho_B)`.
6. `≤ 0` is monotonicity under `Λ = id_A ⊗ R`, using
   `Λ(rho_A ⊗ rho_B) = rho_A ⊗ R(rho_B) = rho_A ⊗ rho_BC` from step 1 and
   `Λ(rho_AB) = rho_ABC` from the hypothesis. This is where step 6 of route (a)
   is consumed at full CPTP generality.
7. Both inequalities together force `I_rho(A:C | B) = 0`.

### (c) `I_rho(A:C | B) = 0 → rho` is recovered by the Petz channel of its own marginals

This is HJPW Theorem 3 specialized by eqs (10) and (11).

1. By route (b) steps 3–5, `I_rho(A:C | B) = 0` is exactly equality in
   monotonicity of `S(·‖·)` under `T = Tr_C` at `rho = rho_ABC`,
   `sigma = rho_A ⊗ rho_BC`.
2. HJPW Theorem 3 (Petz): equality holds iff there is a quantum operation `T̂`
   with `T̂ T rho = rho` and `T̂ T sigma = sigma`, and on `supp(T sigma)`,
   `T̂ α = sigma^{1/2} T*((T sigma)^{-1/2} α (T sigma)^{-1/2}) sigma^{1/2}`
   (eq (8)). This is a local theorem obligation, not an available formal import.
   LOCAL-HEAVY.
3. `sigma = rho_A ⊗ rho_BC` is a tensor product and
   `T = id_A ⊗ (id_B ⊗ Tr_C)` with `T*(Y) = Y ⊗ I_C`. Substituting into eq (8)
   factorizes it: `T̂ = id_A ⊗ R̂` with
   `R̂(X) = rho_BC^{1/2}((rho_B^{-1/2} X rho_B^{-1/2}) ⊗ I_C) rho_BC^{1/2}`,
   HJPW eq (10). LOCAL once eq (8) is available; the `rho_A^{1/2}` factors from
   `sigma^{1/2} = rho_A^{1/2} ⊗ rho_BC^{1/2}` cancel against
   `(T sigma)^{-1/2} = rho_A^{-1/2} ⊗ rho_B^{-1/2}` only on `supp rho_A`, so the
   support-restricted form is what is actually proved.
4. Hence `rho_ABC = (id_A ⊗ R̂)(rho_AB)`, HJPW eq (11), which is `Markov rho`
   witnessed by the specific channel `R_d` built from `rho`'s own marginals,
   after the full-channel extension of PROPOSAL section 6. LOCAL.

**What in Petz's proof needs operator-algebraic facts.** Petz's original theorem
is stated for von Neumann algebras and proved through the relative modular
operator and the Connes cocycle. In finite dimensions two routes exist, and both
are substantial.

- *Cocycle route.* Petz 2003 (DGM Theorem B.2, requiring `rho_1`, `rho_2` and
  `φ(rho_i)` all invertible) gives equality iff
  `φ†(φ(rho_2)^{it} φ(rho_1)^{-it}) = rho_2^{it} rho_1^{-it}` for all real `t`,
  equivalently, differentiating at `t = 0`,
  `φ†(log φ rho_1 - log φ rho_2) = log rho_1 - log rho_2`. Specialized here, the
  differentiated form is DGMM Lemma 1,
  `log rho_ABC - log rho_AB = log rho_BC - log rho_B`. Passing from that log
  identity to the Petz formula requires the undifferentiated cocycle identity
  `rho_ABC^{it} = rho_AB^{it} rho_B^{-it} rho_BC^{it}` and an analytic
  continuation to `t = -i/2`. Formalizing that continuation in Lean is the
  hardest single step in the program.
- *Equality-case route, proposed in N0.* Extract the equality condition from the
  equality case of the joint convexity established in route (a) step 5, tracking
  equality through the parallel-sum inequality and the integral. This keeps the
  whole development inside real analysis and the functional calculus and avoids
  complex analytic continuation. This is not yet a complete proof plan for
  equality: identifying the maximum `Y = L : T` does not supply the equality
  conditions for joint concavity, the integral, and channel monotonicity.
  Those conditions and their implication of the canonical recovery formula
  must be stated and proved if this route is used.

**Koashi–Imoto is off the critical path.** HJPW's Theorem 6 direct-sum structure
theorem, and its Appendix A proof of the Koashi–Imoto theorem (their Theorem 10,
via Lemma 12's mean ergodic theorem for `F*` and Lemma 13's classification of
finite-dimensional star subalgebras, cited to Takesaki I.11), are needed only to
convert eq (11) into block form. DGMM's Theorem 2 forward direction is proved
that way, in their eqs (17) and (18), but Anamnesis does not need it:

> `I_rho(A:C | B)` is manifestly symmetric under `A ↔ C`, so route (c) applied in
> the order `C — B — A` gives
> `rho = sigma_AB^{1/2} gamma_B^{-1/2} tau_BC gamma_B^{-1/2} sigma_AB^{1/2} = Theta_d* Theta_d`,
> while route (c) in the order `A — B — C` gives `rho = Theta_d Theta_d*`.
> Therefore `Theta_d Theta_d* = Theta_d* Theta_d`.

That is the forward direction of the central criterion, and the forward direction
of the PROPOSAL section 6 conditional law, with no direct-sum decomposition and
no Koashi–Imoto. DGM's Remark after eq (3) observes the same coincidence of the
two Petz maps but justifies it only by "uniqueness, since the von Neumann entropy
is operator-concave", which is not an argument.

Uniqueness in the Markov fiber follows the same way: any Markov `rho` with
comparison datum `d` satisfies `rho = Theta_d Theta_d* = r_d` by route (c), and
`r_d` depends only on `d`. Subsingleton-ness of the Markov fiber is therefore a
corollary of route (c) rather than a separate theorem.

The converse half of the PROPOSAL section 6 conditional law rests on this Petz
equality argument, not on DGMM eq (22), which supplies only the direction
"normal → `Tr_C(r_d) = sigma_AB`".

### Supporting obligations inside the route

- **Relative entropy on pairs with support inclusion.** Define `S(rho‖sigma)`
  only where `supp rho ⊆ supp sigma`, or as an `EReal`/`ℝ≥0∞`-valued quantity
  with an explicit `⊤`. Finiteness must be proved for the four pairs actually
  used: `(rho_ABC, rho_A ⊗ rho_BC)`, `(rho_AB, rho_A ⊗ rho_B)`,
  `(rho_ABC, rho_AB ⊗ I_C/d_C)`, and `(rho_BC, rho_B ⊗ I_C/d_C)`. The first two
  reduce to the support lemma of route (b) step 2; the last two are automatic.
- **Complete positivity of `R_d^0`.** Factor it as three completely positive
  maps: `X ↦ gamma_B^{-1/2} X gamma_B^{-1/2}`, conjugation by a self-adjoint
  matrix; `Y ↦ Y ⊗ I_C`, a unital injective star algebra homomorphism, hence
  completely positive by
  `NonUnitalStarAlgHomClass.instCompletelyPositiveMapClass`; and
  `Z ↦ tau_BC^{1/2} Z tau_BC^{1/2}`. Complete positivity of `X ↦ A X A*` needs a
  short local lemma at the `k × k` amplification, whose underlying positivity is
  `Matrix.PosSemidef.conjTranspose_mul_mul_same`. Composition of completely
  positive maps is completely positive. No Kraus or Stinespring machinery is
  needed for this direction, which is why the criterion's reverse direction is
  LOCAL rather than LOCAL-HEAVY.
- **Trace on the support and the full-channel extension.**
  `Tr(R_d^0 X) = Tr(tau_BC ((gamma_B^{-1/2} X gamma_B^{-1/2}) ⊗ I_C)) = Tr(gamma_B · gamma_B^{-1/2} X gamma_B^{-1/2}) = Tr(P_B X)`,
  using `Matrix.trace_mul_comm`, the defining law
  `Tr((Y ⊗ I_C) Z) = Tr(Y · Tr_C Z)`, and
  `gamma_B^{-1/2} gamma_B gamma_B^{-1/2} = P_B`. The extension
  `R_d(X) = R_d^0(X) + Tr((I_B - P_B) X) tau_BC` is completely positive as a sum,
  the supplement being `X ↦ Tr(Q X) tau_BC` with `Q = I_B - P_B` positive
  semidefinite, and trace preserving because
  `Tr(P_B X) + Tr((I_B - P_B) X) = Tr X` and `Tr tau_BC = 1`.

## Singular supports

### What the sources actually assume

- DGMM Theorem 2 carries no invertibility hypothesis in its statement, but its
  proof does. The reverse direction, eq (21), computes
  `Tr_A(r_d) = tau_BC^{1/2} rho_B^{-1/2} rho_B rho_B^{-1/2} tau_BC^{1/2} = tau_BC`
  using `rho_B^{-1/2} rho_B rho_B^{-1/2} = I`, which is false when `gamma_B` is
  singular. The same line also silently uses that `rho_B^{-1/2}` is a genuine
  inverse rather than a support-restricted spectral function.
- DGMM's citation for complete positivity and trace preservation of `P_{B→BC}` is
  Sutter, and the claim is false as stated for singular `gamma_B`: on the full
  input algebra the map has trace `Tr(P_B X)`.
- DGMM Lemma 1, attributed to Petz, is stated as "Assume that `rho_ABC` is
  invertible".
- DGM section 4 states outright: "From this point on, we assume that `rho_ABC` is
  invertible (on its support), as invertible density operators are dense." Lemma
  4.1 repeats the hypothesis, Definition 4.3 restricts to a "non-singular" set of
  marginals, and Theorem B.2 (Petz 2003, Theorem 2) requires `rho_1`, `rho_2` and
  `φ(rho_i)` all invertible.
- HJPW is the exception: Theorem 3, Theorem 6, and eqs (10), (11) carry no
  invertibility hypothesis, and Theorem 3 is careful to say that eq (8)
  determines `T̂` only on the support of `T sigma`.

PROPOSAL section 3 rules out density of faithful states alone as a proof.
The inverse-square-root factor is singular at the boundary; that fact alone
does not establish discontinuity of its product with the constrained
marginals. Any limiting argument must prove convergence of the actual
expressions and preservation of the hypotheses needed for equality. The
statements below remain exact obligations, including at singular states.

### Statements Anamnesis proves instead of inheriting

1. `gamma_B^{-1/2}` is `invSqrt` of C5, the generic `cfc` of
   `λ ↦ if 0 < λ then (Real.sqrt λ)⁻¹ else 0`, not `gamma_B⁻¹` composed with a
   square root; `P_B` is `supportProj` of C5. Continuity is discharged by
   `Matrix.finite_real_spectrum.continuousOn`, and explicit entries are reached
   through `Matrix.IsHermitian.cfc_eq`.
2. `gamma_B^{-1/2} gamma_B gamma_B^{-1/2} = P_B`, together with
   `P_B gamma_B = gamma_B`, `P_B gamma_B^{-1/2} = gamma_B^{-1/2}`, and `P_B`
   idempotent and self-adjoint. These are the C5 lemmas
   `invSqrt_mul_self_mul_invSqrt`, `supportProj_mul_self_eq`,
   `supportProj_isIdempotent`, and `supportProj_isHermitian`.
3. Support containments forced by the two marginal equations,
   `sigma_AB = (I_A ⊗ P_B) sigma_AB (I_A ⊗ P_B)` and
   `tau_BC = (P_B ⊗ I_C) tau_BC (P_B ⊗ I_C)`, together with the square-root
   versions `sigma_AB^{1/2} = (I_A ⊗ P_B) sigma_AB^{1/2} (I_A ⊗ P_B)` and
   `tau_BC^{1/2} = (P_B ⊗ I_C) tau_BC^{1/2} (P_B ⊗ I_C)`. The containments are
   the last C5 lemma; the square-root versions follow because `CFC.sqrt` of a
   matrix supported in a subspace is supported in that subspace.
4. `Tr(R_d^0 X) = Tr(P_B X)` for all `X`, with the consequence that `R_d^0` is
   trace preserving exactly on `{X | Tr(P_B X) = Tr X}`, in particular on
   `P_B X P_B`.
5. `R_d` as displayed in PROPOSAL section 6 is completely positive and trace
   preserving on the full algebra, `R_d(X) = R_d^0(X)` whenever `X = P_B X P_B`,
   `R_d(gamma_B) = tau_BC`, and
   `(id_A ⊗ R_d)(sigma_AB) = (id_A ⊗ R_d^0)(sigma_AB) = r_d`. Statement 3 is what
   makes the last equality hold, since `sigma_AB` is supported under `I_A ⊗ P_B`.
6. `Tr_A(r_d) = tau_BC` unconditionally. Replacing DGMM eq (21):
   `Tr_A(r_d) = tau_BC^{1/2} (P_B ⊗ I_C) tau_BC^{1/2} = tau_BC` by statement 3,
   not by `rho_B^{-1/2} rho_B rho_B^{-1/2} = I`.
7. `Tr_C(Theta_d* Theta_d) = sigma_AB` unconditionally, by the mirror of
   statement 6, and therefore
   `Tr_C(r_d) = sigma_AB ↔ Tr_C(Theta_d Theta_d* - Theta_d* Theta_d) = 0`. The
   biconditional PROPOSAL section 6 requires is closed by the two-orders argument
   in route (c), not by DGMM eq (22), which gives only one direction.
8. Petz's equality theorem in the non-faithful case pins `T̂` only on
   `supp(T sigma)`, so its extension off that support is a choice of Anamnesis's,
   and the uniqueness claim is about the recovered state, not about the channel.
   PROPOSAL section 6 already says this; it is also what HJPW Theorem 3 literally
   says and what DGMM and DGM both elide.

## Planned signatures

Documentation only. Nothing below is a Lean axiom, a `sorry`, or a placeholder
proof, and none of it is compiled. PROPOSAL section 9 requires exactly this:
unproved planned signatures belong in documentation, and no signature here may
become an axiom or acquire a placeholder proof to make a milestone close.

Ambient variables for every block:

```lean
variable {ιA ιB ιC : Type}
  [Fintype ιA] [DecidableEq ιA] [Nonempty ιA]
  [Fintype ιB] [DecidableEq ιB] [Nonempty ιB]
  [Fintype ιC] [DecidableEq ιC] [Nonempty ιC]
```

Signatures stated at a single unnamed index, such as `vonNeumannEntropy` and
`diagonalEmbed`, use a second ambient index instead:

```lean
variable {ι : Type} [Fintype ι] [DecidableEq ι]
```

`lakefile.toml` sets `autoImplicit = false` and `relaxedAutoImplicit = false`, so
every index below is bound by one of these blocks or by the signature itself.

### Comparison and the completion fiber (N1)

```lean
/-- Overlap-agreeing observation data: an `AB` state, a `BC` state, and the equation
saying their `B` marginals coincide. This is the set `P` of the proposal. -/
abbrev Datum (ιA ιB ιC : Type) [Fintype ιA] [DecidableEq ιA]
    [Fintype ιB] [DecidableEq ιB] [Fintype ιC] [DecidableEq ιC] :=
  Function.Pullback
    (traceLeftDensity : Density (ιA × ιB) → Density ιB)
    (traceRightDensity : Density (ιB × ιC) → Density ιB)

/-- The comparison `Φ`: a joint state goes to its two supplied marginals. -/
def compare (ρ : Density (ιA × ιB × ιC)) : Datum ιA ιB ιC

/-- The ordinary completion fiber: joint states with the prescribed two marginals. -/
def Completion (d : Datum ιA ιB ιC) : Type :=
  {ρ : Density (ιA × ιB × ιC) // compare ρ = d}

/-- The completion fiber is Amalgam's comparison fiber for the span of the two
marginalization maps, and the identification exhibits both marginal equations. -/
def completion_equiv_fiber (d : Datum ιA ιB ιC) :
    Completion d ≃
      {ρ : Density (ιA × ιB × ιC) //
        marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau}

/-- `compare` is the Amalgam comparison map of the commuting square of marginalizations,
so its fibers are exactly `Function.Pullback.lift`'s fibers. -/
theorem compare_eq_pullback_lift :
    ∃ (h : ∀ ρ : Density (ιA × ιB × ιC),
        traceLeftDensity (marginalAB ρ) = traceRightDensity (marginalBC ρ)),
      Function.Pullback.lift marginalAB marginalBC h = compare
```

`Datum.sigma`, `Datum.tau`, and `Datum.overlap` below are readable aliases for
the pullback's `fst`, `snd`, and `comm`. There is one datum carrier; the closing
fiber identification reuses Amalgam's `fiberLiftEquiv`.

### Markov states and the recovery property (N3)

```lean
/-- Operational Markovness: some channel from `B` to `B ⊗ C` rebuilds `ρ` from its own
`AB` marginal. The channel is existentially quantified and is not part of the data. -/
def Markov (ρ : Density (ιA × ιB × ιC)) : Prop :=
  ∃ (R : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ),
    IsChannel R ∧ ampliate ιA R (marginalAB ρ).val = ρ.val

/-- Any channel witnessing Markovness sends the `B` marginal to the `BC` marginal.
This is proved, not assumed; it is not part of the definition of `Markov`. -/
theorem markov_marginal_law {ρ : Density (ιA × ιB × ιC)}
    {R : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ}
    (hR : IsChannel R) (h : ampliate ιA R (marginalAB ρ).val = ρ.val) :
    R (marginalB ρ).val = (marginalBC ρ).val
```

### Entropy (N3)

```lean
/-- von Neumann entropy, spectral, natural logarithm, `0 log 0 = 0`. -/
noncomputable def vonNeumannEntropy (ρ : Density ι) : ℝ

/-- Entropy is nonnegative. -/
theorem vonNeumannEntropy_nonneg (ρ : Density ι) : 0 ≤ vonNeumannEntropy ρ

/-- Conditional mutual information of the actual marginals of `ρ`. -/
noncomputable def cmi (ρ : Density (ιA × ιB × ιC)) : ℝ

/-- Strong subadditivity. Proved locally; mathlib has no quantum entropy at all. -/
theorem cmi_nonneg (ρ : Density (ιA × ιB × ιC)) : 0 ≤ cmi ρ

/-- The entropic bridge of Hayden-Jozsa-Petz-Winter: operational recovery and vanishing
conditional mutual information are the same condition. -/
theorem markov_iff_cmi_eq_zero (ρ : Density (ιA × ιB × ιC)) :
    Markov ρ ↔ cmi ρ = 0
```

### The algebraic test and the reconstruction (N2 definitions, N3 theorems)

```lean
/-- `Θ_d = τ_BC^{1/2} γ_B^{-1/2} σ_AB^{1/2}`, tensor identities made explicit. -/
noncomputable def Theta (d : Datum ιA ιB ιC) : Matrix (ιA × ιB × ιC) (ιA × ιB × ιC) ℂ :=
  extA (sqrt d.tau.val) * extB (invSqrt (gammaIsHermitian d)) * extC (sqrt d.sigma.val)

/-- `r_d = Θ_d Θ_d^*`, the reconstructed joint operator. -/
noncomputable def recover (d : Datum ιA ιB ιC) : Density (ιA × ιB × ιC)

/-- The support-defined Petz expression `R_d^0`. Not trace-preserving on the full
input algebra: its trace is `Tr (P_B X)`. -/
noncomputable def petzCandidate (d : Datum ιA ιB ιC) :
    Matrix ιB ιB ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ

/-- The stated full-channel extension `R_d X = R_d^0 X + Tr ((1 - P_B) X) • τ_BC`. -/
noncomputable def petzChannel (d : Datum ιA ιB ιC) :
    Matrix ιB ιB ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ

/-- The extension is completely positive and trace-preserving on the whole algebra. -/
theorem petzChannel_isChannel (d : Datum ιA ιB ιC) : IsChannel (petzChannel d)

/-- On inputs supported in `P_B` the extension agrees with the support formula. -/
theorem petzChannel_eq_candidate_of_support (d : Datum ιA ιB ιC) {X : Matrix ιB ιB ℂ}
    (hX : supportProj (gammaIsHermitian d) * X * supportProj (gammaIsHermitian d) = X) :
    petzChannel d X = petzCandidate d X

/-- The channel is calibrated to send the common overlap state to the supplied `BC`
state. Recovery does not infer `τ_BC`; it is supplied. -/
theorem petzChannel_gamma (d : Datum ιA ιB ιC) :
    petzChannel d (gamma d) = d.tau.val

/-- The reconstruction is the channel applied to the supplied `AB` state, through both
the support formula and the full extension. -/
theorem recover_eq_channel_apply (d : Datum ιA ιB ιC) :
    ampliate ιA (petzChannel d) d.sigma.val
      = ampliate ιA (petzCandidate d) d.sigma.val
    ∧ ampliate ιA (petzChannel d) d.sigma.val = (recover d).val
```

### Unconditional laws of the reconstruction (N2)

```lean
/-- Positivity of `r_d`, for every overlap-agreeing datum, with no test. -/
theorem recover_posSemidef (d : Datum ιA ιB ιC) : (recover d).val.PosSemidef

/-- Normalization of `r_d`, for every overlap-agreeing datum, with no test. -/
theorem recover_trace (d : Datum ιA ιB ιC) : (recover d).val.trace = 1

/-- The `BC` marginal of `r_d` is the supplied `τ_BC`, unconditionally. -/
theorem traceA_recover (d : Datum ιA ιB ιC) : marginalBC (recover d) = d.tau

/-- Support containments supplied by the two marginal equations. -/
theorem sigma_support (d : Datum ιA ιB ιC) :
    (1 ⊗ₖ supportProj (gammaIsHermitian d)) * d.sigma.val
      * (1 ⊗ₖ supportProj (gammaIsHermitian d)) = d.sigma.val

theorem tau_support (d : Datum ιA ιB ιC) :
    (supportProj (gammaIsHermitian d) ⊗ₖ 1) * d.tau.val
      * (supportProj (gammaIsHermitian d) ⊗ₖ 1) = d.tau.val

/-- The pseudo-inverse square root inverts `γ_B` only on its support. -/
theorem invSqrt_gamma_invSqrt (d : Datum ιA ιB ιC) :
    invSqrt (gammaIsHermitian d) * gamma d * invSqrt (gammaIsHermitian d)
      = supportProj (gammaIsHermitian d)
```

### The conditional law and the closing equivalence (N3)

```lean
/-- The `AB` marginal of `r_d` returns the supplied `σ_AB` exactly when the algebraic
test holds. This, not the type of `recover`, is what makes `r_d` a completion. -/
theorem traceC_recover_eq_iff_normal (d : Datum ιA ιB ιC) :
    marginalAB (recover d) = d.sigma ↔ IsStarNormal (Theta d)

/-- The Markov completion fiber. -/
def MarkovCompletion (d : Datum ιA ιB ιC) : Type :=
  {ρ : Completion d // Markov ρ.val}

/-- Uniqueness within the Markov class, unconditionally: at most one Markov completion,
whether or not one exists. -/
theorem markovCompletion_subsingleton (d : Datum ιA ιB ιC) :
    Subsingleton (MarkovCompletion d)

/-- Existence within the Markov class, exactly under the algebraic test. Failure of the
test says no Markov completion exists; it does not say `Completion d` is empty. -/
theorem markovCompletion_nonempty_iff_normal (d : Datum ιA ιB ιC) :
    Nonempty (MarkovCompletion d) ↔ IsStarNormal (Theta d)

/-- The packaged closing equivalence. Its forward function is the original comparison
and its inverse is the displayed reconstruction. -/
noncomputable def markovEquiv :
    {ρ : Density (ιA × ιB × ιC) // Markov ρ}
      ≃ {d : Datum ιA ιB ιC // IsStarNormal (Theta d)}

theorem markovEquiv_apply_coe (ρ : {ρ : Density (ιA × ιB × ιC) // Markov ρ}) :
    (markovEquiv ρ).val = compare ρ.val

theorem markovEquiv_symm_apply_coe (d : {d : Datum ιA ιB ιC // IsStarNormal (Theta d)}) :
    (markovEquiv.symm d).val = recover d.val

/-- Round trip: comparison after reconstruction. -/
theorem compare_recover (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d)) :
    compare (recover d) = d

/-- Round trip: reconstruction after comparison, for Markov states. -/
theorem recover_compare {ρ : Density (ιA × ιB × ιC)} (h : Markov ρ) :
    recover (compare ρ) = ρ
```

### Entropy gap and the maximum-entropy property (N3)

```lean
/-- For a datum admitting recovery, the entropy deficit of any completion is exactly its
conditional mutual information. -/
theorem entropy_gap (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d))
    (ρ : Completion d) :
    vonNeumannEntropy (recover d) - vonNeumannEntropy ρ.val = cmi ρ.val

/-- The reconstruction maximizes entropy in its own completion fiber. -/
theorem entropy_le_recover (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d))
    (ρ : Completion d) :
    vonNeumannEntropy ρ.val ≤ vonNeumannEntropy (recover d)

/-- Equality holds exactly at the reconstruction. -/
theorem entropy_eq_recover_iff (d : Datum ιA ιB ιC) (h : IsStarNormal (Theta d))
    (ρ : Completion d) :
    vonNeumannEntropy ρ.val = vonNeumannEntropy (recover d) ↔ ρ.val = recover d
```

### Classical calibration (N1, with the diagonal connection completed in N4)

```lean
/-- Conditional-independent gluing, with the zero-mass branch explicit. -/
def glue (pAB : Dist (ιA × ιB)) (pBC : Dist (ιB × ιC))
    (h : marginRight pAB = marginLeft pBC) : Dist (ιA × ιB × ιC)

theorem glue_apply (pAB pBC h) (a b c) :
    (glue pAB pBC h).val (a, b, c)
      = if marginRight pAB |>.val b = 0 then 0
        else pAB.val (a, b) * pBC.val (b, c) / (marginRight pAB).val b

theorem glue_marginAB (pAB pBC h) : marginAB (glue pAB pBC h) = pAB
theorem glue_marginBC (pAB pBC h) : marginBC (glue pAB pBC h) = pBC

/-- Conditional independence, stated through the actual marginals of `p`. -/
def CondIndep (p : Dist (ιA × ιB × ιC)) : Prop :=
  ∀ a b c, p.val (a, b, c) * (marginB p).val b
    = (marginAB p).val (a, b) * (marginBC p).val (b, c)

theorem glue_condIndep (pAB pBC h) : CondIndep (glue pAB pBC h)

/-- Uniqueness among conditionally independent completions, including zero mass. -/
theorem condIndep_unique {p : Dist (ιA × ιB × ιC)} (hp : CondIndep p)
    (pAB pBC h) (h₁ : marginAB p = pAB) (h₂ : marginBC p = pBC) :
    p = glue pAB pBC h

/-- The classical comparison is surjective. Injectivity is a separate question. -/
theorem classical_compare_surjective :
    Function.Surjective (classicalCompare (ιA := ιA) (ιB := ιB) (ιC := ιC))

/-- One fixed product basis for all diagonal embeddings. -/
def diagonalEmbed (p : Dist ι) : Density ι

/-- The quantum reconstruction specializes to the classical formula. -/
theorem recover_diagonal (pAB pBC h) :
    recover (diagonalDatum pAB pBC h) = diagonalEmbed (glue pAB pBC h)

/-- Classical conditional independence is operational Markovness of the embedding. -/
theorem condIndep_iff_markov_diagonal (p : Dist (ιA × ιB × ιC)) :
    CondIndep p ↔ Markov (diagonalEmbed p)

/-- Diagonal data always pass the algebraic test. -/
theorem isStarNormal_theta_diagonal (pAB pBC h) :
    IsStarNormal (Theta (diagonalDatum pAB pBC h))
```

### Transport (N4)

```lean
/-- Local unitary conjugation on the tripartite space. -/
def conjLocal (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    Density (ιA × ιB × ιC)

theorem compare_conjLocal (U V W) (ρ) :
    compare (conjLocal U V W ρ) = conjDatum U V W (compare ρ)

theorem isStarNormal_theta_conjDatum (U V W) (d : Datum ιA ιB ιC) :
    IsStarNormal (Theta (conjDatum U V W d)) ↔ IsStarNormal (Theta d)

theorem recover_conjDatum (U V W) (d : Datum ιA ιB ιC) :
    recover (conjDatum U V W d) = conjLocal U V W (recover d)

theorem markov_conjLocal (U V W) (ρ) : Markov (conjLocal U V W ρ) ↔ Markov ρ

theorem cmi_conjLocal (U V W) (ρ) : cmi (conjLocal U V W ρ) = cmi ρ

variable {ιA' ιB' ιC' : Type}
  [Fintype ιA'] [DecidableEq ιA'] [Nonempty ιA']
  [Fintype ιB'] [DecidableEq ιB'] [Nonempty ιB']
  [Fintype ιC'] [DecidableEq ιC'] [Nonempty ιC']

/-- Relabelling the coordinates changes nothing, so the matrix representation covers the
stated Hilbert-space generality. -/
theorem compare_reindex (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (ρ) :
    compare (reindexDensity eA eB eC ρ) = reindexDatum eA eB eC (compare ρ)
```

### The four controls (N2 for Bell, N3 for W, N4 for the rest)

```lean
/-- Any extension of a pure `AB` state is that state tensored with a state on `C`. -/
theorem pure_extension_factors {σ : Density (ιA × ιB)} (hσ : IsPure σ)
    (ρ : Density (ιA × ιB × ιC)) (h : marginalAB ρ = σ) :
    ∃ ω : Density ιC, ρ.val = Matrix.reindex (Equiv.prodAssoc _ _ _)
      (Equiv.prodAssoc _ _ _) (σ.val ⊗ₖ ω.val)

/-- Control 1: overlap agreement without a joint state. Two Bell pairs share the
maximally mixed `B` marginal, and the ordinary completion fiber is empty. -/
def bellDatum : Datum (Fin 2) (Fin 2) (Fin 2)
theorem bell_completion_isEmpty : IsEmpty (Completion bellDatum)

/-- Control 2: a joint state exists but no Markov completion does. The exact
certificate is the difference `1/4 - 1/6 = 1/12` at `|001⟩`. -/
def wDatum : Datum (Fin 2) (Fin 2) (Fin 2)
def wState : Density (Fin 2 × Fin 2 × Fin 2)
theorem w_compare : compare wState = wDatum
theorem w_theta_diag :
    (Theta wDatum * (Theta wDatum)ᴴ) wIndex001 wIndex001 = 1 / 4
  ∧ ((Theta wDatum)ᴴ * Theta wDatum) wIndex001 wIndex001 = 1 / 6
theorem w_not_normal : ¬ IsStarNormal (Theta wDatum)
theorem w_control : Nonempty (Completion wDatum) ∧ ¬ IsStarNormal (Theta wDatum)
theorem w_markovCompletion_isEmpty : IsEmpty (MarkovCompletion wDatum)

/-- Control 3: a datum passing the test, with the reconstruction, both marginal laws,
Markovness, and uniqueness in that class. Realized with a constant value inside a
two-dimensional `B`, so the support branch is exercised. -/
def rankDeficientDatum : Datum (Fin 2) (Fin 2) (Fin 2)
theorem rankDeficient_normal : IsStarNormal (Theta rankDeficientDatum)
theorem rankDeficient_gamma_not_posDef : ¬ (gamma rankDeficientDatum).PosDef
theorem rankDeficient_recover_marginals :
    marginalAB (recover rankDeficientDatum) = rankDeficientDatum.sigma
  ∧ marginalBC (recover rankDeficientDatum) = rankDeficientDatum.tau
theorem rankDeficient_markov : Markov (recover rankDeficientDatum)
theorem rankDeficient_unique : Nonempty (Unique (MarkovCompletion rankDeficientDatum))

/-- Control 4: a unique Markov completion need not be the actual joint state. Two fair
bits with a constant `B`: the independent state and the perfectly correlated state have
the same supplied marginals, and reconstruction selects the independent one. -/
def indepState : Density (Fin 2 × Fin 2 × Fin 2)
def correlatedState : Density (Fin 2 × Fin 2 × Fin 2)
theorem indep_ne_correlated : indepState ≠ correlatedState
theorem same_datum : compare indepState = compare correlatedState
theorem indep_markov : Markov indepState
theorem correlated_not_markov : ¬ Markov correlatedState
theorem recover_selects_indep : recover (compare correlatedState) = indepState
```

## Exact witness calculations

This section records the N0 arithmetic check of the W-state certificate, the
strict-control examples, and the singular-support branch of the Petz recovery
map. Every check is exact: the script computes with sympy rationals and
radicals and compares simplified expressions, never a floating-point tolerance
and never a numerical sign decision. The W-state entropy sign is settled by the
rational identity `exp(3 I(A:C|B)) = 27/4`, so the comparison performed is
`27/4 > 1`. Decimals appear only beside a closed form, as a reading aid.

Reproduce with

```bash
uv run scripts/witnesses.py
```

from the repository root. The script prints one `PASS`/`FAIL` line per named
check and exits nonzero if any check fails. It reports 94 of 94 checks passing.

### Conventions used by the script

These follow PROPOSAL sections 4 through 7 and are stated in the script's module
docstring.

- Fixed tensor-factor order `A, B, C`. Product bases are lexicographic, so a
  tripartite index is `a * dB * dC + b * dC + c`, and for qubits the basis runs
  `000, 001, 010, 011, 100, 101, 110, 111`.

- The trace is the ordinary unnormalized matrix trace, so `Tr(I_H) = dim H`.
  Partial traces use this convention and preserve the total trace. `Tr_A` traces
  out the first factor and `Tr_C` the last.

- Square roots are the unique positive semidefinite square roots, obtained from
  an exact spectral decomposition whose projectors are verified to resolve the
  identity and to reconstruct the input.

- `gamma_B^(-1/2)` is spectral: `1/sqrt(λ)` on `λ > 0` and zero on the kernel. It
  is not the ordinary inverse.

- Operator products act on the tripartite space by identity extension:

  ```text
  Theta_d = (I_A ⊗ tau_BC^(1/2)) (I_A ⊗ gamma_B^(-1/2) ⊗ I_C) (sigma_AB^(1/2) ⊗ I_C)
  r_d     = Theta_d Theta_d^*
  ```

- The algebraic test is normality, `Theta_d Theta_d^* = Theta_d^* Theta_d`.

- The Petz expression and its full extension are

  ```text
  R_d^0(X) = tau_BC^(1/2) ((gamma_B^(-1/2) X gamma_B^(-1/2)) ⊗ I_C) tau_BC^(1/2)
  R_d(X)   = R_d^0(X) + Tr((I_B - P_B) X) tau_BC
  ```

  with `P_B` the support projection of `gamma_B`.

### What these calculations certify, and what they do not

They certify that the specific numbers named in PROPOSAL section 7 are correct,
and that the support-branch identities of section 6 hold on concrete singular
data. They are witness arithmetic for the Lean statements of N1 through N4, not
evidence for them.

They do not prove any theorem. In particular:

- Normality failing is computed here; the inference "therefore no Markov
  completion exists" is the Di Giorgio-Mateus-Mera criterion and must be proved
  in Lean.
- Emptiness of the ordinary completion fiber for the Bell datum is not computed
  anywhere below. It is the pure-marginal extension lemma. No arithmetic on
  `Theta` can establish it.
- Positivity of `I(A:C | B)` for `rho_W` is computed exactly, for that one
  state. It does not exclude some other Markov completion of the same marginal
  datum; only the criterion does that.
- The complete positivity of `R_d^0` and `R_d`, and their CPTP status, are
  required by the proposal and remain to be proved in Lean. The script checks
  their trace behaviour and the specific action laws, not complete positivity.
- Operational Markovness of any state below is likewise not computed. Where a
  subsection says a state is Markov, that is the mathematics the Lean
  obligations must supply; the script checks the normality equation and the
  action laws that the criterion connects to it.

### 1. The W state: an exhibited joint state whose datum fails the test

`|W> = (|001> + |010> + |100>)/sqrt(3)`, `rho_W = |W><W|`.

Both computed marginals equal the matrix displayed in the proposal, in the
ordered basis `00, 01, 10, 11`:

```text
sigma_AB = Tr_C rho_W = tau_BC = Tr_A rho_W = (1/3) [[1,0,0,0],
                                                     [0,1,1,0],
                                                     [0,1,1,0],
                                                     [0,0,0,0]]
```

Overlap agreement holds, with `gamma_B = diag(2/3, 1/3)`. The positive square
roots are exactly as the proposal states, `1/sqrt(3) = sqrt(3)/3` in the `00`
entry and `1/sqrt(6) = sqrt(6)/6` in each entry of the `01, 10` block:

```text
sigma_AB^(1/2) = tau_BC^(1/2) = [[sqrt(3)/3,         0,         0, 0],
                                 [        0, sqrt(6)/6, sqrt(6)/6, 0],
                                 [        0, sqrt(6)/6, sqrt(6)/6, 0],
                                 [        0,         0,         0, 0]]

gamma_B^(-1/2) = diag(sqrt(6)/2, sqrt(3))
```

The two 8x8 products, given by their nonzero entries in the ordered basis:

| entry | `Theta Theta^*` | `Theta^* Theta` |
| --- | --- | --- |
| `(000, 000)` | `1/6` | `1/6` |
| `(001, 001)` | `1/4` | `1/6` |
| `(001, 010)` | `1/4` | `1/6` |
| `(001, 100)` | `1/6` | `1/6` |
| `(010, 001)` | `1/4` | `1/6` |
| `(010, 010)` | `1/4` | `1/4` |
| `(010, 100)` | `1/6` | `1/4` |
| `(011, 011)` | `0` | `1/12` |
| `(011, 101)` | `0` | `1/12` |
| `(100, 001)` | `1/6` | `1/6` |
| `(100, 010)` | `1/6` | `1/4` |
| `(100, 100)` | `1/6` | `1/4` |
| `(101, 011)` | `0` | `1/12` |
| `(101, 101)` | `1/12` | `1/12` |
| `(101, 110)` | `1/12` | `0` |
| `(110, 101)` | `1/12` | `0` |
| `(110, 110)` | `1/12` | `0` |

All entries not listed are zero in both matrices. The proposal's certificate is
confirmed exactly:

```text
<001|Theta Theta^*|001> = 1/4
<001|Theta^* Theta|001> = 1/6
difference               = 1/12
```

So normality fails. The candidate `r_d = Theta Theta^*` is nevertheless positive
semidefinite with `Tr(r_d) = 1`, and it satisfies the unconditional `BC` law
`Tr_A r_d = tau_BC`. Its `AB` marginal is not the supplied one:

```text
Tr_C r_d = [[5/12,   0,   0,    0],
            [   0, 1/4, 1/6,    0],
            [   0, 1/6, 1/4,    0],
            [   0,   0,   0, 1/12]]
```

which differs from `sigma_AB`. This is the conditional law of section 6 seen from
the failing side.

Entropies, natural logarithms, with `S(rho_W) = 0` because `rho_W` is pure:

```text
S(rho_AB) = S(rho_BC) = S(rho_B) = log 3 - (2/3) log 2
I(A:C|B)  = log 3 - (2/3) log 2 = 0.63651416829481281845...
```

The three marginal entropies coincide because `sigma_AB`, `tau_BC` and `gamma_B`
all have spectrum `{2/3, 1/3}`, with `sigma_AB` and `tau_BC` carrying two extra
zero eigenvalues, which contribute nothing.

The sign is decided exactly, without evaluating either logarithm. Multiplying
the closed form by 3 and exponentiating,

```text
exp(3 I(A:C|B)) = exp(3 log 3 - 2 log 2) = 27/4
```

and `27/4 > 1` is a comparison of rationals, so `I(A:C|B) > 0` because `exp` is
strictly increasing. Strict positivity is consistent with the failing normality
test, and it is not by itself a proof that no Markov completion of this datum
exists.

### 2. Bell pairs: overlap agreement without a joint state

`sigma_AB = tau_BC = |Phi+><Phi+|` with `|Phi+> = (|00> + |11>)/sqrt(2)`.

Both marginals have `gamma_B = I/2`, so overlap agreement holds and `gamma_B` is
invertible, `P_B = I_B`. The support branch is not exercised here.

The normality test fails. Exactly:

```text
Theta Theta^* = (1/2) I_A ⊗ |Phi+><Phi+|_BC = r_d
Theta^* Theta = (1/2) |Phi+><Phi+|_AB ⊗ I_C
```

These two are distinct, so `Theta` is not normal. `r_d` is positive semidefinite
with `Tr(r_d) = 1`, satisfies the unconditional law
`Tr_A r_d = tau_BC = |Phi+><Phi+|`, and has

```text
Tr_C r_d = I_AB / 4
```

which is not `sigma_AB`.

What this means. The ordinary completion fiber is empty for this datum, so a
Markov completion cannot exist either, and a failing test is consistent. Had the
test passed, that would have been a notable finding rather than a contradiction:
the criterion asserts an equivalence with existence of a Markov completion, and a
passing test on a datum with no joint state at all would signal an error in the
conventions or in the statement being formalized. It did not happen. What matters
for the contract is the direction of inference: the script shows only what the
Petz candidate produces. Emptiness of the ordinary completion fiber is not a
computation. It is the pure-marginal extension lemma, that any extension of a
pure `AB` state factors as that state tensored with a state on `C`, applied to
`|Phi+>`. N2 proves the Bell obstruction that way, through the production API,
not by inspecting `Theta`.

### 3. Constant `B` of dimension one, two fair bits

`dim B = 1`. `p_ind(a,c) = 1/4` for all `a, c`; `p_corr(a,c) = (1/2)·[a = c]`.
Both are embedded diagonally in the fixed product basis.

Both distributions supply the same datum: `sigma_AB = diag(1/2, 1/2)` and
`tau_BC = diag(1/2, 1/2)`. Overlap agreement holds with `gamma_B = [1]`.

`Theta` is normal. The recovered state is the diagonal embedding of the
independent distribution,

```text
r_d = diag(1/4, 1/4, 1/4, 1/4)
```

and both marginal laws hold, `Tr_C r_d = sigma_AB` and `Tr_A r_d = tau_BC`.

The correlated state `rho_corr = diag(1/2, 0, 0, 1/2)` is a density operator with
the same `AB` and `BC` marginals, and `rho_corr != r_d`. This supplies control 3,
a datum passing the test with the recovered state and both marginal laws, and
control 4, two distinct joint states with the same supplied datum and
reconstruction selecting the independent one. It does not by itself prove that
`rho_corr` is non-Markov or that `r_d` is the unique Markov completion; those are
the Lean statements of N1 and N3.

### 4. Rank-deficient overlap: constant value inside a two-dimensional `B`

Same two distributions, but the constant `B` value is realized as `|0><0|` inside
a two-dimensional `B`. Diagonal embeddings give

```text
sigma_AB = diag(1/2, 0, 1/2, 0)      (basis 00, 01, 10, 11)
tau_BC   = diag(1/2, 1/2, 0, 0)      (basis 00, 01, 10, 11)
gamma_B  = diag(1, 0),   P_B = diag(1, 0),   gamma_B^(-1/2) = diag(1, 0)
```

Checked exactly:

- `gamma_B^(-1/2) gamma_B gamma_B^(-1/2) = P_B`.
- `sigma_AB = (I_A ⊗ P_B) sigma_AB (I_A ⊗ P_B)`.
- `tau_BC = (P_B ⊗ I_C) tau_BC (P_B ⊗ I_C)`.
- `Theta` is normal.
- `r_d = diag(1/4, 1/4, 0, 0, 1/4, 1/4, 0, 0)`, the diagonal embedding of the
  independent joint distribution with `b` fixed at 0, and both marginal laws
  hold.

The trace behaviour of the two maps, with a symbolic input
`X = [[x00, x01], [x10, x11]]` on `B`:

```text
Tr R_d^0(X) = x00 = Tr(P_B X)        (not Tr X)
Tr R_d(X)   = x00 + x11 = Tr X
```

so `R_d^0` is not trace preserving on the full input algebra, exactly as section 6
warns, and the stated extension repairs it. On the concrete input `X = |1><1|`,
which lies entirely outside the support:

```text
R_d^0(|1><1|) = 0,          Tr R_d^0(|1><1|) = 0 != 1 = Tr |1><1|
R_d(|1><1|)   = tau_BC,     Tr R_d(|1><1|)   = 1
```

Also verified: `R_d(X) = R_d^0(X)` when `X = P_B X P_B`, taking `X = |0><0|`;
`R_d(gamma_B) = tau_BC`; and both `(id_A ⊗ R_d)(sigma_AB) = r_d` and
`(id_A ⊗ R_d^0)(sigma_AB) = r_d`.

### 5. Classical specialization with a zero-mass `b`

`|A| = 2`, `|B| = 3`, `|C| = 2`, chosen so that the conditional structure is
nontrivial and one `b` carries zero mass.

```text
p_AB(0,0) = 1/5    p_AB(1,0) = 3/10
p_AB(0,1) = 1/10   p_AB(1,1) = 2/5
p_AB(a,2) = 0

p_BC(0,0) = 1/4    p_BC(0,1) = 1/4
p_BC(1,0) = 1/10   p_BC(1,1) = 2/5
p_BC(2,c) = 0

p_B = (1/2, 1/2, 0)
```

The two supplied `B` marginals agree, and `p_B(2) = 0` exercises the zero-mass
branch. On the diagonal embeddings, `Theta` is normal and `r_d` equals the
diagonal embedding of

```text
p_*(a,b,c) = p_AB(a,b) p_BC(b,c) / p_B(b)   if p_B(b) > 0,
             0                              if p_B(b) = 0.
```

The eight nonzero values, in `(a,b,c)` order:

```text
(0,0,0) 1/10   (0,0,1) 1/10   (0,1,0) 1/50   (0,1,1) 2/25
(1,0,0) 3/20   (1,0,1) 3/20   (1,1,0) 2/25   (1,1,1) 8/25
```

These sum to 1. Both marginal laws hold, `R_d(gamma_B) = tau_BC`, and
`(id_A ⊗ R_d)(sigma_AB) = r_d`. This is the arithmetic behind the diagonal
connection required by section 7; the general specialization statement is a Lean
theorem, not this instance.

### 6. Reconnaissance: a non-diagonal singular datum that passes

Labelled reconnaissance. It is not required by any control, and it is offered as
a candidate witness for the support branch away from the diagonal case.

Take `dim A = 2`, `dim B = 3`, `dim C = 2` with

```text
|psi>    = sqrt(2/3) |0>_A|0>_B + sqrt(1/3) |1>_A|1>_B
sigma_AB = |psi><psi|,   pure and entangled
gamma_B  = diag(2/3, 1/3, 0),   rank 2 in dimension 3, singular
rho_C    = [[1/2, 1/4], [1/4, 1/2]]
tau_BC   = gamma_B ⊗ rho_C
```

Overlap agreement holds by construction. The identity-extended marginals do not
commute, `[sigma_AB ⊗ I_C, I_A ⊗ tau_BC] != 0`, because `sigma_AB` is entangled
and therefore does not commute with `I_A ⊗ gamma_B`. So this is not a disguised
diagonal example, unlike checks 3 through 5.

`Theta` is normal, and

```text
r_d = sigma_AB ⊗ rho_C
```

a density operator satisfying `Tr_C r_d = sigma_AB`, `Tr_A r_d = tau_BC`,
`R_d(gamma_B) = tau_BC`, and `(id_A ⊗ R_d)(sigma_AB) = r_d`. On the kernel
direction, `R_d^0(|2><2|) = 0` and `R_d(|2><2|) = tau_BC`.

The example was constructed rather than found by search: `r_d = sigma_AB ⊗ rho_C`
is a product across the `AB | C` cut, so `X ↦ X ⊗ rho_C` is a recovery map of the
operational form and the criterion predicts a passing test. The script confirms
the normality equation and the action laws exactly; that this datum is Markov is
the mathematics behind the prediction, not an output of the script. A genuinely
non-product Markov witness with singular `gamma_B` would need the
Hayden-Jozsa-Petz-Winter block structure with a nontrivial right factor, which
needs `dim B >= 4` plus a kernel direction; that was not attempted here because
no obligation in the proposal requires it.

### Script output

The check lines as the script prints them. The matrices it also prints are
displayed in the subsections above and are elided here.

```text
Anamnesis N0 - exact witness calculations
All arithmetic is exact; no numerical tolerance is used.

========================================================================
Check 1 - W state: an exhibited joint state whose datum fails the test
========================================================================
  . rho_W is an ordinary completion of its own marginals. That no Markov completion of those marginals exists is the criterion, not a result of this arithmetic.
  [PASS] rho_W is a density operator
  [PASS] Tr_C rho_W equals the proposal's matrix
  [PASS] Tr_A rho_W equals the proposal's matrix
  [PASS] overlap agreement Tr_A sigma_AB = Tr_C tau_BC
  [PASS] gamma_B = diag(2/3, 1/3)
  [PASS] sigma_AB^(1/2) has 1/sqrt(3) at 00 and 1/sqrt(6) in the 01,10 block
  [PASS] tau_BC^(1/2) has the same exact form
  <001|Theta Theta^*|001> = 1/4
  <001|Theta^* Theta|001> = 1/6
  difference = 1/12
  [PASS] <001|Theta Theta^*|001> = 1/4
  [PASS] <001|Theta^* Theta|001> = 1/6
  [PASS] the difference is exactly 1/12
  [PASS] normality fails for the W datum
  Tr(r_d) = 1
  [PASS] r_d is positive semidefinite
  [PASS] Tr(r_d) = 1
  [PASS] Tr_C r_d differs from sigma_AB
  [PASS] Tr_A r_d = tau_BC (unconditional BC law)
  S(rho_AB) = -2*log(2)/3 + log(3)
  S(rho_BC) = -2*log(2)/3 + log(3)
  S(rho_B) = -2*log(2)/3 + log(3)
  S(rho_W) = 0
  I(A:C|B) = -2*log(2)/3 + log(3)
  I(A:C|B) decimal = 0.63651416829481281845
  [PASS] S(rho_W) = 0 (pure state)
  [PASS] I(A:C|B) = log 3 - (2/3) log 2
  exp(3 I(A:C|B)) = 27/4
  [PASS] exp(3 I(A:C|B)) = 27/4 exactly
  [PASS] I(A:C|B) > 0, since exp is strictly increasing and 27/4 > 1

========================================================================
Check 2 - Bell pairs: overlap agreement without any joint state
========================================================================
  [PASS] sigma_AB is a density operator
  [PASS] overlap agreement holds
  [PASS] gamma_B = I/2 (maximally mixed)
  [PASS] gamma_B is invertible, so P_B = I_B
  [PASS] normality fails for the Bell datum
  [PASS] r_d = (1/2) I_A (x) |Phi+><Phi+|_BC
  [PASS] Theta^* Theta = (1/2) |Phi+><Phi+|_AB (x) I_C
  Tr(r_d) = 1
  [PASS] Tr(r_d) = 1
  [PASS] r_d is positive semidefinite
  [PASS] Tr_C r_d = I_AB/4, not sigma_AB
  [PASS] Tr_C r_d differs from sigma_AB
  [PASS] Tr_A r_d = tau_BC (unconditional BC law)
  . Emptiness of the ordinary completion fiber is NOT computed here; it follows from the pure-marginal extension lemma, not from this test.

========================================================================
Check 3 - constant B (dim 1), two fair bits: controls 3 and 4
========================================================================
  [PASS] p_ind and p_corr supply the same sigma_AB
  [PASS] p_ind and p_corr supply the same tau_BC
  [PASS] overlap agreement holds
  [PASS] gamma_B = [1]
  [PASS] Theta is normal
  [PASS] r_d = diagonal embedding of p_ind
  [PASS] Tr_C r_d = sigma_AB
  [PASS] Tr_A r_d = tau_BC
  [PASS] rho_corr is a density operator
  [PASS] rho_corr has the same AB marginal
  [PASS] rho_corr has the same BC marginal
  [PASS] rho_corr != r_d
  . Two distinct joint states share the datum; the reconstruction picks the independent one, so a Markov completion does not identify the actual joint state.

========================================================================
Check 4 - constant value inside dim-2 B: the support branch
========================================================================
  [PASS] p_corr supplies the same sigma_AB
  [PASS] p_corr supplies the same tau_BC
  [PASS] overlap agreement holds
  [PASS] gamma_B = diag(1, 0) is singular
  [PASS] gamma_B^(-1/2) gamma_B gamma_B^(-1/2) = P_B
  [PASS] sigma_AB = (I_A (x) P_B) sigma_AB (I_A (x) P_B)
  [PASS] tau_BC = (P_B (x) I_C) tau_BC (P_B (x) I_C)
  [PASS] Theta is normal
  [PASS] r_d = diagonal embedding of the independent joint
  [PASS] Tr_C r_d = sigma_AB
  [PASS] Tr_A r_d = tau_BC
  Tr R_d^0(X) for symbolic X = x00
  Tr(P_B X) = x00
  [PASS] Tr R_d^0(X) = Tr(P_B X) on the full input algebra
  [PASS] Tr R_d^0(X) != Tr X in general
  Tr R_d(X) for symbolic X = x00 + x11
  [PASS] R_d is trace preserving on symbolic X
  [PASS] R_d^0(|1><1|) = 0 (outside the support)
  [PASS] Tr R_d^0(|1><1|) = 0 != Tr(|1><1|) = 1
  [PASS] R_d(|1><1|) = tau_BC
  [PASS] Tr R_d(|1><1|) = 1
  [PASS] R_d(X) = R_d^0(X) whenever X = P_B X P_B
  [PASS] R_d(gamma_B) = tau_BC
  [PASS] (id_A (x) R_d)(sigma_AB) = r_d
  [PASS] (id_A (x) R_d^0)(sigma_AB) = r_d

========================================================================
Check 5 - classical p_* specialization with a zero-mass b
========================================================================
  p_AB = {(0, 0): '1/5', (1, 0): '3/10', (0, 1): '1/10', (1, 1): '2/5', (0, 2): '0', (1, 2): '0'}
  p_BC = {(0, 0): '1/4', (0, 1): '1/4', (1, 0): '1/10', (1, 1): '2/5', (2, 0): '0', (2, 1): '0'}
  p_B = ['1/2', '1/2', '0']
  [PASS] p_AB sums to 1
  [PASS] p_BC sums to 1
  [PASS] p_B(2) = 0 (zero-mass branch is exercised)
  [PASS] p_B from p_BC agrees
  [PASS] overlap agreement holds
  [PASS] gamma_B = diag(p_B)
  [PASS] Theta is normal
  p_* nonzero values = {'(0,0,0)': '1/10', '(0,0,1)': '1/10', '(0,1,0)': '1/50', '(0,1,1)': '2/25', '(1,0,0)': '3/20', '(1,0,1)': '3/20', '(1,1,0)': '2/25', '(1,1,1)': '8/25'}
  [PASS] p_* sums to 1
  [PASS] r_d = diagonal embedding of p_*
  [PASS] Tr_C r_d = sigma_AB
  [PASS] Tr_A r_d = tau_BC
  [PASS] (id_A (x) R_d)(sigma_AB) = r_d
  [PASS] R_d(gamma_B) = tau_BC

========================================================================
Check 6 (reconnaissance) - non-diagonal singular datum that passes
========================================================================
  . sigma_AB is pure and entangled with a rank-2 marginal inside a three-dimensional B, so gamma_B is singular and the extended marginals do not commute. The joint state sigma_AB (x) rho_C is a product across the AB | C cut, so the criterion predicts a passing normality test. Markovness itself is a Lean obligation, not a conclusion of the checks below.
  [PASS] sigma_AB is a pure density operator
  [PASS] sigma_AB is a rank-one projector
  [PASS] tau_BC is a density operator
  [PASS] gamma_B is singular
  [PASS] gamma_B has rank 2 in dim 3
  [PASS] overlap agreement holds
  [PASS] the extended marginals do not commute
  [PASS] Theta is normal
  [PASS] r_d is a density operator
  [PASS] r_d = sigma_AB (x) rho_C
  [PASS] Tr_C r_d = sigma_AB
  [PASS] Tr_A r_d = tau_BC
  [PASS] R_d(gamma_B) = tau_BC
  [PASS] (id_A (x) R_d)(sigma_AB) = r_d
  [PASS] R_d^0(|2><2|) = 0 (outside the support)
  [PASS] R_d(|2><2|) = tau_BC

========================================================================
Summary
========================================================================
  94/94 checks passed
  All checks passed.
```

## Descent recognition

`Descent.defect` in `/home/typh/dev/descent/Descent/Core/Defect.lean` is
`defect K a b = K a + K b - K (a ⊓ b) - K (a ⊔ b)`, defined for any
`ContextField K` on a lattice. On the square with `a = AB`, `b = BC`,
`a ⊓ b = B`, `a ⊔ b = ABC`, taking `K` to be the marginal von Neumann entropy
gives `S(rho_AB) + S(rho_BC) - S(rho_B) - S(rho_ABC)`, which is
`I_rho(A:C | B)` with the sign convention of PROPOSAL section 5 and of HJPW's
Corollary 7. The recognition is a definitional unfolding of `defect_def`; the
content of Anamnesis, that this quantity is nonnegative and vanishes exactly on
Markov states, is not supplied by Descent, whose results about `defect` are
symmetry, vanishing on comparable pairs, additivity in `K`, and naturality along
lattice homomorphisms. No dependency on Descent is to be added; the connection
belongs in the exposition.

## Module layout and milestone mapping

### C11 — Naming and module layout

Namespace `Anamnesis` throughout. Every module is imported by name; the root
`Anamnesis.lean` aggregator is the only importer of `Anamnesis/Status.lean`.

| Module | Contents | Milestone |
| --- | --- | --- |
| `Anamnesis/Quantum/Matrix.lean` | Scoped-instance preamble, `sqrt`, reindex helpers, trace under an `Equiv` | N1 |
| `Anamnesis/Quantum/Trace.lean` | `traceLeft`, `traceRight`, and the C3 laws | N1 |
| `Anamnesis/State.lean` | `Density`, eigenvalue bounds, `diagonalEmbed` | N1 |
| `Anamnesis/Marginal.lean` | `traceA`, `traceC`, `marginalAB/BC/B`, `extA/extB/extC` | N1 |
| `Anamnesis/Comparison.lean` | `Datum`, `compare`, `Completion`, `completion_equiv_fiber` | N1 |
| `Anamnesis/Classical.lean` | `Dist`, `glue`, `CondIndep`, uniqueness | N1 |
| `Anamnesis/Channel.lean` | `ampliate`, `IsCompletelyPositive`, `IsChannel`, Kraus criterion | N2 |
| `Anamnesis/Channel/CStarBridge.lean` | Bridge to `CompletelyPositiveMap`; leaf module | N2 |
| `Anamnesis/Support.lean` | `invSqrt`, `supportProj`, support containments | N2 |
| `Anamnesis/Recovery.lean` | `Theta`, `recover`, `petzCandidate`, `petzChannel`, unconditional laws | N2 |
| `Anamnesis/Entropy.lean` | `vonNeumannEntropy`, `cmi`, subadditivity, strong subadditivity | N3 |
| `Anamnesis/Markov.lean` | `Markov`, `markov_marginal_law`, entropy bridge | N3 |
| `Anamnesis/Completion.lean` | Conditional law, uniqueness, `markovEquiv`, entropy gap | N3 |
| `Anamnesis/Models/*.lean` | Classical independent/correlated control and quantum controls | N1 classical, N2 Bell, N3 W, N4 completion |
| `Anamnesis/Transport.lean` | C10 | N4 |
| `Anamnesis/Status.lean` | Typed `example` manifest, imitating `Amalgam/Status.lean` | Every milestone |

Preamble for every quantum module:

```lean
open Matrix
open scoped Kronecker MatrixOrder ComplexOrder
```

`Matrix.Norms.L2Operator` is opened only inside `Channel/CStarBridge.lean`, so no
global norm is fixed on `Matrix` elsewhere.

### Obligation groups by milestone

| Obligation group | Modules | Milestone |
| --- | --- | --- |
| Density operators, partial traces, marginals, the comparison and its fiber | `Quantum/Matrix`, `Quantum/Trace`, `State`, `Marginal`, `Comparison` | N1 |
| Classical gluing, conditional independence, uniqueness, surjectivity | `Classical` | N1 |
| Diagonal embedding and marginal laws; independent/correlated classical control | `State`, `Classical`, `Models`, `Status` | N1 |
| Channels, complete positivity, the Kraus criterion | `Channel`, `Channel/CStarBridge` | N2 |
| Support projections, containments, the pseudo-inverse square root | `Support` | N2 |
| `Theta`, `r_d`, the Petz candidate and its full extension, unconditional laws | `Recovery` | N2 |
| Bell obstruction and the pure-marginal extension lemma | `Models`, `Recovery` | N2 |
| Entropy, strong subadditivity, the entropy bridge | `Entropy`, `Markov` | N3 |
| The conditional law, the criterion, both round trips, Markov-fiber uniqueness, the entropy gap | `Completion` | N3 |
| W-state certificate through the production API | `Models` | N3 |
| Transport, diagonal recovery and Markov specialization, remaining controls | `Transport`, `Classical`, `Models`, `Status` | N4 |

## Risks and open questions

### Risks

1. **Strong subadditivity has unproved analytic dependencies.** The N0 route (a) uses three
   independent heavy pieces: joint operator concavity of the parallel sum via
   Schur complements, the operator integral representation of `-log`, and Choi
   plus Stinespring plus twirling for monotonicity under a general CPTP map.
   mathlib supplies none of them and supplies no Kraus, Choi, Stinespring,
   partial trace, or trace-preservation vocabulary at all. Mitigations: the
   parallel-sum root is elementary and finite-dimensional, and mathlib's
   Schur-complement lemmas are a real starting point; `CFC.concaveOn_log` and
   `CFC.log_monotoneOn` already exist and give the `sigma`-convexity half and
   Klein's inequality cheaply. No mitigation avoids the work, and PROPOSAL
   sections 5 and 8 explicitly forbid weakening `Markov` to the normality test or
   to a syntactic Petz fixed-point condition, so scope reduction is not available
   here.

2. **Canonical Petz recovery remains an unresolved proof obligation.** The three
   original proposal sources cite the equality theorem rather than proving it:
   HJPW Theorem 3 attributes it to Petz 1986/1988, DGMM
   Lemma 1 to Petz 2003 under an invertibility hypothesis, DGM Theorem B.2
   likewise. The cocycle route needs analytic continuation of
   `rho_ABC^{it} = rho_AB^{it} rho_B^{-it} rho_BC^{it}` to `t = -i/2`; the
   equality-case route needs the full chain of equality implications described
   above. Petz 2003 is now a primary proof source to assess. N3 cannot close
   without a proved canonical recovery law covering singular states; the
   currently listed routes are not an exhaustive classification of proofs.

3. **The forward direction of the central criterion, and of the section 6
   conditional law, both reduce to risk 2.** They reduce to nothing more: the
   `A ↔ C` symmetry of `I_rho(A:C | B)` plus route (c) applied in both orders
   yields `Theta_d Theta_d* = Theta_d* Theta_d` and Markov-fiber uniqueness at
   once, so HJPW Theorem 6 and the Koashi–Imoto theorem of its Appendix A stay
   off the critical path. If risk 2 is descoped, everything downstream of it
   fails together, which is a concentration of risk worth naming now rather than
   discovering in N3.

4. **Secondary.** Distinguish ordinary matrix CFC from the normed C\*-algebra
   interface. `Matrix.IsHermitian.instContinuousFunctionalCalculus` is an
   ordinary instance, and the basic `CFC.sqrt_unique` API works with
   `MatrixOrder`; it does not require the operator-norm scope. The C\*-algebra
   and isometric CFC instances do require `Matrix.Norms.L2Operator`.
   DGMM eq (17) drops a `p_j^{1/2}`
   factor, so its forward proof cannot be transcribed as written even if that
   route were taken. `PMF` and `klDiv` are `ℝ≥0∞`-valued and measure-theoretic,
   so the classical layer of PROPOSAL section 7 is cheaper with plain real-valued
   functions on a finite type than with either, which is C8.

### Deferred proof details

1. **Relative entropy and singular supports.** The planned entropy route uses
   relative entropy. Its implementation must encode support inclusion or an
   explicit infinite value, and prove finiteness for the pairs used in equality.
   Determine the interface from the exact canonical recovery proof before N3
   infrastructure work; a generic inequality theorem alone is insufficient.

2. **Whether opening `Matrix.Norms.L2Operator` inside `Channel/CStarBridge.lean`
   creates a topology mismatch with the `ContinuousFunctionalCalculus` instance
   used elsewhere.** `Analysis/Matrix/Order.lean:345` declares its isometric CFC
   instance under that scope, so mathlib itself expects the combination to work,
   but the two topologies on `Matrix n n ℂ`, the product topology and the
   L2-operator metric topology, agree only propositionally. A probe confirms that
   the `→CP` type elaborates under both scopes; it did not construct a term,
   which is where a diamond would show.

3. **Whether the W-state certificate is cleanest through
   `Matrix.IsHermitian.cfc_eq` and explicit eigenvectors, or through
   `CFC.sqrt_eq_iff` and a guessed square root.** The second is almost certainly
   shorter, since PROPOSAL section 7 already supplies the entries, `1/√3` at `00`
   and `1/√6` in each entry of the `01,10` block, and `CFC.sqrt_eq_iff` reduces
   the claim to one matrix multiplication plus a positivity check. Not probed.
