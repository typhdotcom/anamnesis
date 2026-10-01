# Anamnesis proof plan

This is the proof record for [PROPOSAL.md](PROPOSAL.md): the closure map,
mathlib/Amalgam API inventory, state/channel/support conventions, theorem
interfaces, proof route, and witness calculations. The dependency chain through
canonical Petz recovery is recorded lemma by lemma under
[Proof route](#proof-route); the closure map links the obligations to compiled
declarations and their typed examples.

PROPOSAL.md owns the enduring contract, README.md describes the public results,
and `REVIEW.md` carries the current coordination state and review verdict. The
Lean declarations supply the proofs; the prose explains their scope and route.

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
- **LOCAL-HEAVY** — substantive theorem work with no formal source identified
  in the pinned dependencies.

## Sources and notation

- **HJPW** — Hayden, Jozsa, Petz, Winter, arXiv:quant-ph/0304007v2. Base-2
  logarithms.
- **DGMM** — Di Giorgio, Mateus, Mera, arXiv:1902.10087.
- **DGM** — Di Giorgio, Mateus, arXiv:2005.13371.
- **HMPB** — Hiai, Mosonyi, Petz, Bény,
  [*Quantum f-divergences and error correction*](https://arxiv.org/abs/1008.2529),
  Rev. Math. Phys. 23 (2011) 691–747, v6, sections 2–5 and 8. This is the
  primary source for monotonicity of relative entropy and for equality in
  monotonicity, and the proof route below is its Theorem 4.3 and Theorem 5.1
  specialized to `f(x) = x log x`. It is written for finite-dimensional
  C\*-algebras throughout, takes every power and inverse on the support, and
  carries no invertibility hypothesis in either theorem. Its `S_f` convention
  puts the *second* argument in the vector slot,
  `S_f(rho‖sigma) = ⟨sigma^{1/2}, f(Delta) sigma^{1/2}⟩` with
  `Delta = L_rho R_sigma^{-1}`.
- **Petz 2003** — [*Monotonicity of quantum relative entropy revisited*](https://arxiv.org/abs/quant-ph/0209053),
  sections 2–3, and Lemma 1 of its section 4. The same argument under the
  hypothesis that `D_1`, `D_2` and `T(D_1)` are invertible, and the right
  orientation source. Its Theorem 2 stops at the `x^{it}` family and its
  differentiation at `t = 0`; only Lemma 1 continues analytically to
  `t = -i/2`. Its pairing is the opposite one, `Delta = L_{D_2} R_{D_1}^{-1}`
  with vector `D_1^{1/2}`; the two conventions must not be mixed inside one
  proof. Two of its steps are not usable verbatim, for the reasons given in
  route (c) under
  [Why not Petz 2003 verbatim](#why-not-petz-2003-verbatim).
- **Hansen–Pedersen** — the operator Jensen inequality
  `f(V* X V) ≤ V* f(X) V` for operator convex `f` with `f(0) ≤ 0` and a
  contraction `V`, cited by HMPB as their reference [13, Theorem 2.1].
  Anamnesis does **not** import it in general form: only the single family
  `phi_t` is needed, and route (c) lemma 9 proves that case from a Schur
  complement.

`cmi rho` abbreviates the conditional mutual information written
`I_rho(A:C | B)` in PROPOSAL section 5; it is also the Lean name, and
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

Implemented: `sqrt` and its laws in `Anamnesis/Quantum/Matrix.lean`, `invSqrt`,
`supportProj` and the containments in `Anamnesis/Support.lean`. Three names
differ from the list above. Uniqueness is
`sqrt_eq_iff (hA : A.PosSemidef) (hB : B.PosSemidef) : sqrt A = B ↔ B * B = A`,
which takes positivity of both matrices and orients the equation with the root on
the left; `sqrt_eq_of_mul_self` is the one-directional form the proofs use.
Idempotence is `supportProj_mul_self`, and the two-sided identity action is
`supportProj_mul` together with `mul_supportProj`. Uniqueness of the two spectral
operators is `eq_supportProj_of` and `eq_invSqrt_of`, which is how
`supportProj_diagonal`, `invSqrt_diagonal` and the concrete controls compute
entries, rather than through `Matrix.IsHermitian.cfc_eq`.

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

Implemented in `Anamnesis/Extension.lean`, not in `Marginal.lean`; the consuming
proofs are the recovery ones, so the extensions sit with them. The three
definitions are as displayed, and the algebra laws are `extA_one`, `extA_mul`,
`extA_add`, `extA_conjTranspose` and their `extB`, `extC` counterparts rather than
bundled `map_*` fields. `autoImplicit` is off and each definition binds three
index types while its argument mentions only two, so the index type that does not
appear in the argument must be supplied unless the expected type fixes it:
`extA (ιA := ιA) Y`, `extB (ιA := ιA) (ιC := ιC) X`, `extC (ιC := ιC) X`. The
instance binders are per-lemma rather than ambient: the definitions need only
`DecidableEq` on the index types carrying an identity, and the multiplicativity
laws add `Fintype`.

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

`R_d^0` is built as a composite of a conjugation, a unital star algebra
homomorphism and another conjugation, so its complete positivity does not need
Kraus operators; see
[Supporting obligations inside the route](#supporting-obligations-inside-the-route).
The Kraus criterion is still worth stating, because it is the cheapest way to
certify complete positivity of any map that is presented as a finite sum of
conjugations:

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

Implemented in `Anamnesis/Channel.lean`, with the bridge in
`Anamnesis/Channel/CStarBridge.lean`. `ampliate` and `IsCompletelyPositive` carry
the signatures displayed. `IsChannel` takes its two `Fintype` instances as
structure binders, `structure IsChannel [Fintype ιB] [Fintype ιD] (Φ : ...)`,
since the trace condition needs them while `IsCompletelyPositive` does not.
The arbitrary-`Fintype` version of complete positivity is
`IsCompletelyPositive.ampliate_posSemidef`, proved through `Fintype.equivFin` and
`Matrix.posSemidef_submatrix_equiv`. Beyond the Kraus criterion the module
supplies the three building blocks the recovery map composes, `conjMap`,
`kroneckerOneMap` and `traceSupplement`, each with its complete positivity and its
ampliation in closed form.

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
on, with the corresponding binary conjugations on `ιA × ιB` and `ιB × ιC`.
Reindexing along an `Equiv` of index types is treated the same way and is what
shows the matrix representation covers the stated Hilbert-space generality.

Implemented in `Anamnesis/Transport/Unitary.lean` and
`Anamnesis/Transport/Reindex.lean`, at arbitrary finite index types and, for the
relabelling half, between two independent triples of index types. Both modules
carry the same nine statements, and the second column names the relabelling
form.

| Statement | Local unitary | Relabelling |
| --- | --- | --- |
| The action sends `Density` to `Density` | `conjDensity`, `conjDensityEquiv`, `conjLocal` | `reindexDensity`, `reindexDensityEquiv`, `reindexLocal` |
| It commutes with each partial trace up to the smaller action | `traceLeftDensity_conjDensity`, `traceRightDensity_conjDensity`, `marginalAB_conjLocal`, `marginalBC_conjLocal`, `marginalB_conjLocal` | `traceLeftDensity_reindexDensity`, `traceRightDensity_reindexDensity`, `marginalAB_reindexLocal`, `marginalBC_reindexLocal`, `marginalB_reindexLocal` |
| It acts on data as `Function.Pullback.congr` | `conjDatum`, `conjDatum_eq_congr` | `reindexDatum` |
| It commutes with `compare`, by `Function.Pullback.congr_lift` | `compare_conjLocal` | `compare_reindexLocal` |
| `Theta` transforms by the same joint action | `Theta_conjDatum` | `Theta_reindexDatum` |
| The normality test is invariant in both directions | `isStarNormal_Theta_conjDatum_iff` | `isStarNormal_Theta_reindexDatum_iff` |
| `recover` intertwines the two actions, for every datum | `recover_conjDatum` | `recover_reindexDatum` |
| `vonNeumannEntropy`, `cmi` and `Markov` are invariant | `vonNeumannEntropy_conjDensity`, `cmi_conjLocal`, `markov_conjLocal_iff` | `vonNeumannEntropy_reindexDensity`, `cmi_reindexLocal`, `markov_reindexLocal_iff` |
| Fibers transport by `Function.Pullback.fiberLiftCongr`, restrict to Markov fibers, and respect `markovEquiv` | `completionCongr`, `markovCompletionCongr`, `markovEquiv_conjLocal` | `completionReindex`, `markovCompletionReindex`, `markovEquiv_reindexLocal` |

The fiber transport is Amalgam's, not new: `completionCongr` and
`completionReindex` are applications of `Function.Pullback.fiberLiftCongr`, and
their action on underlying states is `conjLocal` and `reindexLocal` by `rfl`.
Entropy invariance under a unitary is proved through the characteristic
polynomial, `charpoly_conj` from `Matrix.charpoly_units_conj` and then
`Matrix.IsHermitian.roots_charpoly_eq_eigenvalues`; no eigenvector
correspondence is constructed. Its relabelling form reuses the N3 lemma
`vonNeumannEntropy_submatrix_equiv`, which follows the same route through
`Matrix.charpoly_reindex`. Invariance of `Markov` goes through
`markov_iff_cmi_eq_zero` rather than by transporting a witnessing channel.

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
| `CFC.concaveOn_log` | `…/ExpLog/Order.lean:102` | Operator concavity of `log`. Reconnaissance: not consumed by the proof route, whose only operator-convexity input is `phi_t` through route (c) lemma 9 |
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
| `Real.negMulLog_le_one_sub_self` | `…/NegMulLog.lean:234` | The scalar bound behind Klein's inequality `0 ≤ S(rho‖sigma)`. Reconnaissance: nonnegativity of relative entropy is not consumed by the proof route, which needs only monotonicity and its equality case |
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
| Kraus, Choi, Stinespring | The complete-positivity criterion C7. None of the three is on the proof route: route (c) lemma 2 obtains complete positivity of the adjoint from complete positivity of the map, with no Kraus family |
| von Neumann entropy, subadditivity, strong subadditivity | The whole of `Anamnesis/Entropy.lean` |
| Petz recovery map, equality in monotonicity, HJPW structure theorem | The core of N3; routes (a) and (c) |
| A positivity bridge between `CStarMatrix k k (Matrix n n ℂ)` and `Matrix (k × n) (k × n) ℂ` | Blocked direct use of `CompletelyPositiveMap`; supplied locally as `Anamnesis.cstarMatrix_nonneg_iff_posSemidef` in the leaf bridge module, see C7 |
| `Matrix.compStarAlgEquiv`, the star version of `Matrix.compAlgEquiv` | Needed by the same bridge; supplied locally as `Anamnesis.compStarAlgEquiv` from `Matrix.compRingEquiv` and `Matrix.conjTranspose_comp'` |
| A `PosSemidef`/`Matrix.comp` compatibility lemma | The same bridge |

## Source-to-obligation map

This is the durable closure map. Every required item of PROPOSAL sections 4–8
has a row, with the section 2 Descent recognition added at the end; the five
completion conditions of PROPOSAL section 11 are collected in the subsection
after the table. Section numbers in the first column are PROPOSAL sections. The third column names the compiled declarations and the
module that carries them, all under the `Anamnesis` namespace, with `Models.` on
the witness-specific ones. The fourth column names the section of
`Anamnesis/Status.lean` whose typed examples mirror the row. The last column
carries the API status of the [status legend](#status-legend), the milestone
that closed the row, and one of three classifications:

- **endpoint** — an exported statement the public account rests on.
- **intermediate** — a supporting statement proved and consumed by an endpoint.
- **reconnaissance** — infrastructure or a dependency survey that the proposal
  asks for but no theorem consumes.

| Obligation | Source result and its hypotheses | Compiled declarations and module | Status section | Kind |
| --- | --- | --- | --- | --- |
| Density operator type `D(H)`: `PosSemidef` and `trace = 1`, unnormalized trace with `Tr(I) = dim H` (4) | No source states this; `Matrix.PosSemidef` and `Matrix.trace_one` give `trace 1 = Fintype.card n`, matching the convention | `Density`, `Density.isHermitian`, `Density.val_injective`, `Density.ext`, `Density.uniform`, `Density.instIsEmpty` — `State.lean` | Density operators and partial traces | LOCAL implemented, N1, endpoint |
| Arbitrary finite index types, singular states, pure states and rank-deficient marginals included; one-dimensional factors allowed (4) | PROPOSAL section 4's own generality requirement; the sources work under invertibility | The generic state, comparison and recovery endpoints allow singular state arguments and arbitrary `Fintype`/`DecidableEq` indices; `Density.uniform` needs `[Nonempty]`, and `Density.instIsEmpty` covers the empty index. Positive-definiteness hypotheses on auxiliary resolvent lemmas apply to shifted operators, not to the input states — `State.lean` and the generic proof modules | Every section | LOCAL implemented, N1–N4, endpoint |
| Both binary partial traces, tripartite `Tr_A` and `Tr_C`, and the overlap marginal on `B`, with computation and trace-preservation laws (4, 5) | HJPW section III writes `T = id_AB ⊗ Tr`; no formal source, and mathlib has no partial trace | `traceRight`, `traceLeft`, `traceRight_apply`, `traceLeft_apply`, `trace_traceRight`, `trace_traceLeft`, `traceRight_posSemidef`, `traceLeft_posSemidef`, `traceRightDensity`, `traceLeftDensity`, `traceA`, `traceC`, `traceC_apply`, `marginalAB`, `marginalBC`, `marginalB` — `Marginal.lean` | Density operators and partial traces | LOCAL implemented, N1, endpoint |
| The two routes to the `B` marginal agree, the commutation datum of the square (4) | Implicit in HJPW section III | `traceLeft_traceC`, `marginalB_eq`, `marginalB_eq_traceRightDensity_marginalBC` — `Marginal.lean` | Density operators and partial traces | LOCAL implemented, N1, endpoint |
| Channel naturality `Tr_A ∘ (id_A ⊗ R) = R ∘ Tr_A` (4, 5) | Same: used silently by HJPW section III and by route (b) step 1, stated nowhere. It is a statement about `ampliate`, which C11 places in `Channel.lean`, so it lands with the channel layer rather than with the partial traces. It is stated for the binary ancilla, `traceLeft (ampliate ιE Φ M) = Φ (traceLeft M)`, and its consumer is the marginal law, so it sits in `Markov.lean` | `traceLeft_ampliate` — `Markov.lean` | Operational Markovness | LOCAL implemented, N3, intermediate |
| Channels are complex-linear on the full operator algebras; complete positivity means positivity after tensoring with the identity on every finite ancilla (4) | HJPW section II and DGM Definition 4.1 both use the operator-algebra definition; mathlib's `CompletelyPositiveMap` quantifies over `Fin k` | `ampliate`, `ampliate_apply`, `IsCompletelyPositive`, `IsCompletelyPositive.ampliate_posSemidef`, `IsCompletelyPositive.posSemidef`, `IsChannel`, `IsChannel.comp`, `isCompletelyPositive_of_kraus` — `Channel.lean` | Complete positivity and channels | LOCAL implemented, N2, endpoint |
| Overlap agreement set `P` as a pullback of the two maps into `D(H_B)` (4) | mathlib's `Function.Pullback`, with Amalgam's `mk` and `comm` | `Datum`, `Datum.sigma`, `Datum.tau`, `Datum.overlap`, `Datum.ext'` — `Comparison.lean`, over mathlib's `Function.Pullback` in `Mathlib/Data/Set/Prod.lean`, using Amalgam's comparison API | The comparison and the completion fiber; Amalgam comparison | AVAILABLE (Amalgam) with LOCAL aliases, N1, endpoint |
| The comparison `Φ(ρ) = (Tr_C ρ, Tr_A ρ)` into `P` (4) | DGMM section 2; stated as a pair of marginals, not as a lift | `compare`, `compare_eq_lift` (by `rfl`), `sigma_compare`, `tau_compare`, `compare_eq_iff` — `Comparison.lean` | The comparison and the completion fiber | LOCAL implemented, N1, endpoint |
| `Completion(d)` identified with the generic comparison fiber, both marginal equations visible (4) | Amalgam `Function.Pullback.lift`, `fiberLiftEquiv`, `nonempty_fiber_lift_iff`, `subsingleton_fiber_lift_iff` | `Completion`, `completion_equiv`, `completion_equiv_apply_coe`, `completion_equiv_symm_apply_coe`, `nonempty_completion_iff`, `subsingleton_completion_iff`, `nonempty_unique_completion_iff`, `surjective_compare_iff`, `injective_compare_iff` — `Comparison.lean` | The comparison and the completion fiber; Amalgam fibers | AVAILABLE (Amalgam) plus LOCAL glue, N1, endpoint |
| Tensor associators, swaps, identity extension, fixed order `A,B,C`, explicit computation laws (4, 8) | `Matrix.kronecker`, `mul_kronecker_mul`, `kronecker_assoc`, `trace_kronecker`, `kroneckerMap_reindex` | `extA`, `extB`, `extC` (all three by `rfl`), `extA_mul`, `extB_mul`, `extC_mul`, `extA_conjTranspose`, `extB_eq_extA`, `extB_eq_extC`, `traceA_extA_mul_mul_extA`, `traceC_extC_mul_mul_extC`, `traceA_extC`, `traceC_extA`, `trace_extA_mul`, `trace_extC_mul` — `Extension.lean`; `trace_submatrix_equiv` — `Marginal.lean` | Identity extensions | AVAILABLE in part, plus LOCAL implemented, N1–N2, endpoint |
| `Markov rho` defined operationally by an existential CPTP `R : B(H_B) → B(H_BC)` with `rho = (id_A ⊗ R)(rho_AB)` (5) | HJPW eq (11); DGMM Definition 2; DGM Definition 4.1. All three use the same operational definition with no hypotheses | `Markov` — `Markov.lean` | Operational Markovness | LOCAL implemented, N3, endpoint |
| The `R(rho_B) = rho_BC` law (5) | DGM section 4, the sentence after Definition 4.1, stated without proof | `markov_marginal_law` — `Markov.lean` | Operational Markovness | LOCAL implemented, N3, endpoint |
| The partial traces are channels, so the entropy route may apply monotonicity to them (5, prerequisite) | Standard, absent from mathlib | `traceRightₗ`, `traceLeftₗ`, `traceAₗ`, `traceCₗ`, `isChannel_traceRightₗ`, `isChannel_traceLeftₗ`, `isChannel_traceAₗ`, `isChannel_traceCₗ`, `IsChannel.ampliate`, `ampliate_kronecker`, `ampliate_ampliate` — `Marginal.lean`, `Markov.lean` | Operational Markovness | LOCAL implemented, N3, intermediate |
| von Neumann entropy `S(rho) = -∑ λ_i log λ_i`, natural logs, `0 log 0 = 0` (5) | HJPW section I. mathlib has no von Neumann entropy; ingredients are `Matrix.IsHermitian.eigenvalues`, `Real.negMulLog`, `trace_eq_sum_eigenvalues` | `vonNeumannEntropy`, `vonNeumannEntropy_nonneg`, `vonNeumannEntropy_eq_neg_trace`, `matLog`, `Density.eigenvalues_nonneg`, `Density.sum_eigenvalues`, `Density.eigenvalues_le_one`, `vonNeumannEntropy_of_isPure`, `vonNeumannEntropy_submatrix_equiv` — `Entropy.lean` | Entropy | LOCAL implemented, N3, endpoint |
| Conditional mutual information `I(A:C \| B) = S(AB) + S(BC) - S(B) - S(ρ)` through the actual marginals (5) | HJPW eq (1); the Descent recognition below is the same expression as a lattice defect | `cmi` — `Entropy.lean` | Entropy | LOCAL implemented, N3, endpoint |
| Finite-valued Umegaki relative entropy on positive semidefinite pairs with support inclusion (3, 5) | HJPW section III; DGM Definition B.1. Their general definitions use `+∞` outside this domain; the total local trace expression has this interpretation on that finite domain. mathlib has only the classical measure-theoretic `klDiv` | `relEntropy`, `relEntropy_eq_sum`, `overlapWeight`, `sum_overlapWeight_left`, `sum_overlapWeight_right`, `trace_cfc_mul_cfc`, `overlapWeight_eq_zero` — `Entropy.lean`; `SuppLE`, `suppLE_iff_mul_supportProj`, `SuppLE.supportProj_mul`, `SuppLE.supportProj_le`, `SuppLE.exists_le_smul`, `SuppLE.map`, `suppLE_kronecker_marginals` — `Spectral.lean` | Entropy; Support inclusion | LOCAL implemented, N3, endpoint |
| `0 ≤ cmi rho`, strong subadditivity (5) | Lieb–Ruskai 1973, HJPW eq (1); no formal source. Obtained here as the row below at `Phi = Tr_C`, `rho = rho_ABC`, `sigma = rho_A ⊗ rho_BC`, plus HJPW eqs (4), (5), (6). It is not a separate theorem and needs no separate infrastructure: no Lieb concavity, no parallel-sum concavity, no operator integral | `cmi_nonneg` — `Bridge.lean`, from `cmi_eq_relEntropy_sub`, `relEntropy_marginal_kronecker`, `matLog_kronecker` — `Entropy/Product.lean` | Strong subadditivity and the entropic bridge | LOCAL implemented, N3, endpoint |
| Monotonicity of relative entropy under a CPTP map (5, prerequisite) | HMPB Theorem 4.3 at `f(x) = x log x`, with the representing measure supplied by HMPB Example 8.3(i). Hypotheses: `Phi` trace preserving with `Phi^*` a Schwarz map, and `supp rho ⊆ supp sigma`; no invertibility. Its inputs are the scalar integral representation of `x log x`, the contraction `V` of HMPB eq (4.1), and operator convexity of `phi_t`. HJPW eq (7) and DGM Theorem B.1 state the same result without proof | `relEntropy_map_le`, `relEntropy_eq_integral` — `Petz/Monotone.lean`; `integral_logKernel`, `sum_mul_log_eq_integral` — `Entropy/Integral.lean`; `Delta`, `contraction`, `contraction_contractive`, `posSemidef_Delta_sub_conj`, `resolventForm_map_le` — `Petz/Modular.lean`; `posSemidef_resolvent_jensen`, `posSemidef_inv_sub_inv`, `exists_not_posSemidef_resolvent_jensen_of_no_defect` — `Petz/Resolvent.lean`; `hsAdjoint`, `kadison_schwarz`, `IsChannel.hsAdjoint_schwarz` — `Adjoint.lean` | Monotonicity of relative entropy and canonical recovery; Adjoints, Schwarz maps, and the Petz map | LOCAL-HEAVY implemented, N3, endpoint |
| Entropy bridge forward, `Markov rho → cmi rho = 0` (5) | HJPW section V, eq (11) with eqs (4), (5), (6), (7); DGMM Proposition 2, citing HJPW; DGM Lemma 4.1 (1 ⇔ 2), which assumes `rho_ABC` invertible | `Markov.cmi_eq_zero` — `Bridge.lean` | Strong subadditivity and the entropic bridge | LOCAL-HEAVY implemented, N3, endpoint |
| Entropy bridge reverse, `cmi rho = 0 → Markov rho` (5) | HMPB Theorem 5.1, the chain (iv) ⟹ (v) ⟹ (vi) ⟹ (x). Hypotheses: `supp rho ⊆ supp sigma` and `Tr Phi(sigma) = Tr sigma`; no invertibility. Its support condition (5.4) is met outright, because the representing measure of `x log x` is Lebesgue measure on `(0, ∞)` by HMPB Example 8.3(i). HJPW Theorem 3 states the same conclusion and attributes it to Petz 1986/1988 without proof; its eq (8) is likewise asserted only on the support of `T sigma` | `markov_of_cmi_eq_zero`, `markov_iff_cmi_eq_zero` — `Bridge.lean`; `petzMap_apply_eq_of_relEntropy_eq`, `resolventForm_eq_of_relEntropy_eq` — `Petz/Monotone.lean`; `resolvent_transfer_of_eq` — `Petz/Modular.lean`; `eq_zero_of_forall_sum_inv_add_smul`, `compressed_adjoint_multiplicative`, `petzMap_apply_eq_of_resolvent` — `Petz/Transfer.lean` | Strong subadditivity and the entropic bridge; Monotonicity of relative entropy and canonical recovery | LOCAL-HEAVY implemented, N3, endpoint |
| Canonical Petz recovery: the recovering channel is the one built from `rho`'s own marginals (3, 5, 6) | HMPB Theorem 5.1 condition (x), `Phi^*_sigma(Phi rho) = rho` for the Petz map of HMPB eq (3.2), specialized by route (c) lemma 20: at `Phi = Tr_C` and `sigma = rho_A ⊗ rho_BC` that map factorizes as `Ad_{P_A} ⊗ R_d^0`, with `R_d^0` the PROPOSAL section 6 formula built from `rho_B` and `rho_BC`. Same statement as HJPW eqs (8), (10), (11), `R̂(X) = rho_BC^{1/2}((rho_B^{-1/2} X rho_B^{-1/2}) ⊗ I_C) rho_BC^{1/2}`; DGMM eq (10); DGM Lemma 4.1 item 3, the last two under invertibility | `petzMap`, `petzMap_apply`, `petzMap_map_self`, `petzMap_isCompletelyPositive` — `Adjoint.lean`; `petzMap_apply_eq_of_relEntropy_eq` — `Petz/Monotone.lean`; `hsAdjoint_traceCₗ_apply`, `hsAdjoint_traceAₗ_apply`, `petzMap_traceC_apply_marginalAB`, `petzMap_traceA_apply_marginalBC`, `extC_supportProj_containment`, `extA_supportProj_containment` — `Petz/Marginal.lean` | Adjoints, Schwarz maps, and the Petz map; The partial-trace specialization | LOCAL implemented, N3, endpoint |
| `Theta_d`, `r_d`, and the spectral `gamma_B^{-1/2}` (5) | DGMM Theorem 2 (`Theta_ABC = rho_BC^{1/2} rho_B^{-1/2} rho_AB^{1/2}`), eq (19) `rho = Theta Theta†`; DGM Lemma 4.2. Both write `rho_B^{-1/2}` as an inverse, not as a support-restricted spectral function | `Theta` (by `rfl`), `recover`, `recover_val` — `Recovery.lean`; `sqrt`, `sqrt_mul_self`, `sqrt_eq_iff`, `sqrt_diagonal` — `Quantum/Matrix.lean`; `invSqrt`, `supportProj`, `gamma`, `gammaIsHermitian`, `gamma_eq_traceRight_tau`, `gamma_eq_traceLeft_sigma` — `Support.lean` | The recovery operation; Square roots; The support projection and the pseudo-inverse square root | LOCAL implemented, N2, endpoint |
| Criterion, reverse: `Theta_d` normal → a Markov completion exists (5) | DGMM Theorem 2 (⇐), items (i)–(iii), eqs (19)–(22). Uses `rho_B^{-1/2} rho_B rho_B^{-1/2} = I` (eq 21), an invertibility step, and cites CPTP-ness of the Petz map to Sutter rather than proving it | `markov_recover`, `markovCompletion_nonempty_iff_isStarNormal` (mpr) — `Completion.lean`; `markov_recover_of_marginalAB` — `Markov.lean` | The Markov completion criterion | LOCAL implemented, N3, endpoint |
| Criterion, forward: a Markov completion exists → `Theta_d` normal (5) | Not DGMM Theorem 2 (⇒). Route (c) lemmas 21 and 22: `Markov rho` gives `cmi rho = 0` by route (b), and canonical recovery applied in the orders `A—B—C` and `C—B—A` gives `rho = Theta_d Theta_d*` and `rho = Theta_d* Theta_d`. DGMM's own proof runs through HJPW Theorem 6 and Koashi–Imoto and its eq (17) drops a factor, the direct sum carrying `p_j^{1/2}` rather than `p_j`; it is not used | `isStarNormal_Theta_compare_of_cmi_eq_zero`, `recover_compare_of_cmi_eq_zero`, `conjTranspose_mul_Theta_compare_of_cmi_eq_zero` — `Bridge.lean` | Strong subadditivity and the entropic bridge; The Markov completion criterion | LOCAL implemented, N3, endpoint |
| The completion is `r_d` and is unique among Markov completions (5) | Asserted by DGMM Theorem 2 and DGM Lemma 4.2; neither paper proves uniqueness in the Markov class. Proved here as a corollary of canonical recovery: every Markov `rho` with `compare rho = d` equals `Theta_d Theta_d* = r_d` by route (c) lemma 21, and `r_d` is a function of `d` alone | `markovCompletion_val_eq_recover`, `markovCompletion_subsingleton` — `Completion.lean` | The Markov completion criterion | LOCAL implemented, N3, endpoint |
| Round trips `compare (recover d) = d` for normal `Theta d`, and `recover (compare rho) = rho` for Markov `rho`, packaged as an equivalence whose forward map is the comparison and whose inverse is the reconstruction (5) | Not stated in any source in this form; follows from the criterion plus the marginal laws | `compare_recover`, `recover_compare`, `markovEquiv`, `markovEquiv_apply_coe` (by `rfl`), `markovEquiv_symm_apply_coe` (by `rfl`) — `Completion.lean` | The Markov completion criterion | LOCAL implemented, N3, endpoint |
| Markov fiber is always a subsingleton, nonempty exactly under the test (5) | Not in the sources; the Amalgam fiber vocabulary applies. Subsingleton-ness is the row above and is unconditional. Nonemptiness under the test is DGMM Theorem 2 (⇐) corrected for singular `gamma_B`: `r_d` is a completion by the conditional law and `R_d` is CPTP, both LOCAL. Failure of the test asserts nothing about `Completion d` | `MarkovCompletion`, `markovCompletion_subsingleton`, `markovCompletion_nonempty_iff_isStarNormal`, `nonempty_unique_markovCompletion_iff`, `exists_markov_completion_iff` — `Completion.lean` | The Markov completion criterion | LOCAL implemented, N3, endpoint |
| Entropy-gap law `S(r_d) - S(rho) = cmi rho` for normal `Theta d` and every `rho` in `Completion(d)` (5) | Implicit in DGMM section 3 and DGM Lemma 4.2; the identity is algebra once the marginals of `r_d` are known and `cmi (r_d) = 0` | `entropy_gap`, `cmi_recover` — `Completion.lean` | The entropy gap | LOCAL implemented, N3, endpoint |
| Maximum entropy in the fiber for normal `Theta d`: `S(rho) ≤ S(r_d)` with equality iff `rho = r_d` (5) | DGMM Theorem 1; DGM Lemma 4.2, first sentence. Neither proves the equality case | `entropy_le_recover`, `entropy_eq_recover_iff` — `Completion.lean` | The entropy gap | LOCAL implemented, N3, endpoint |
| The support-defined Petz expression `R_d^0` (6) | HJPW eqs (8), (10); DGMM eq (10), under invertibility | `petzCandidate`, `petzCandidate_apply` — `Recovery.lean`; `conjMap`, `kroneckerOneMap`, `traceSupplement` with their ampliations — `Channel.lean` | The recovery operation; Complete positivity and channels | LOCAL implemented, N2, endpoint |
| Support containments `sigma_AB = (I_A ⊗ P_B) sigma_AB (I_A ⊗ P_B)`, `tau_BC = (P_B ⊗ I_C) tau_BC (P_B ⊗ I_C)`, and their square-root forms (6) | Not stated in any source; both papers work under invertibility | `posSemidef_eq_conj_of_trace`, `supportProj_containment_left`, `supportProj_containment_right`, `sqrt_containment_left`, `sqrt_containment_right`, `sigma_support`, `tau_support`, `sqrt_sigma_support`, `sqrt_tau_support` — `Support.lean` | Support containments forced by the marginal equations | LOCAL implemented, N2, endpoint |
| `gamma_B^{-1/2} gamma_B gamma_B^{-1/2} = P_B` (6) | Contradicts DGMM eq (21), which uses `= I` | `invSqrt_mul_self_mul_invSqrt`, `invSqrt_gamma_invSqrt`, `sqrt_mul_invSqrt`, `invSqrt_mul_sqrt`, `supportProj_mul_self`, `supportProj_mul`, `mul_supportProj`, `eq_supportProj_of`, `eq_invSqrt_of` — `Support.lean` | The support projection and the pseudo-inverse square root | LOCAL implemented, N2, endpoint |
| Complete positivity of `R_d^0` (6) | DGMM section 3 cites Sutter; DGM's Lemma 4.1 proof says complete positivity "comes for free from the Hermitianicity" of the square roots, which is not a proof | `petzCandidate_isCompletelyPositive` — `Recovery.lean`, composing `isCompletelyPositive_conjMap`, `isCompletelyPositive_kroneckerOneMap` and `IsCompletelyPositive.comp` — `Channel.lean` | The recovery operation | LOCAL implemented, N2, endpoint |
| Trace identity `Tr(R_d^0 X) = Tr(P_B X)`, so `R_d^0` need not be trace preserving on the full algebra (6) | Absent from every source; both papers assert CPTP outright | `trace_petzCandidate` — `Recovery.lean` | The recovery operation | LOCAL implemented, N2, endpoint |
| Full extension `R_d(X) = R_d^0(X) + Tr((I_B - P_B) X) tau_BC` is CPTP, agrees with `R_d^0` on `P_B X P_B`, `R_d(gamma_B) = tau_BC`, `(id_A ⊗ R_d)(sigma_AB) = (id_A ⊗ R_d^0)(sigma_AB) = r_d` (6) | HMPB Theorem 5.1, proof of (x)⟹(i), supplies the general trace supplement. Specialize its chosen output state to `tau_BC` and prove the displayed action laws | `petzChannel`, `petzChannel_apply`, `petzChannel_isChannel`, `petzChannel_eq_candidate_of_support`, `petzChannel_gamma`, `petzCandidate_gamma`, `ampliate_petzCandidate_sigma`, `ampliate_petzChannel_sigma`, `recover_eq_channel_apply`, `one_sub_supportProj_posSemidef` — `Recovery.lean` | The recovery operation | LOCAL implemented, N2, endpoint |
| Unconditional laws for `r_d`: positive semidefinite, `Tr r_d = 1`, `Tr_A r_d = tau_BC` (6) | DGMM Theorem 2 items (i), (ii), eq (21) | `recover_posSemidef`, `recover_trace`, `marginalBC_recover`, `traceA_Theta_mul_conjTranspose`, `traceC_conjTranspose_mul_Theta`, `Theta_conjTranspose`, `Theta_mul_conjTranspose`, `conjTranspose_mul_Theta` — `Recovery.lean` | The recovery operation | LOCAL implemented, N2, endpoint |
| Conditional law `Tr_C(r_d) = sigma_AB ↔ Theta_d Theta_d† = Theta_d† Theta_d` (6) | DGMM eq (22) proves only "normal → `Tr_C(r_d) = sigma_AB`", the reverse direction here, which is algebraic. The forward direction `Tr_C r_d = sigma_AB → normal` is in no source. `Tr_C(Theta† Theta) = sigma_AB` holds unconditionally, so its hypothesis yields `Tr_C(Theta Theta† - Theta† Theta) = 0`. For an arbitrary operator that partial-trace equation does not imply normality; the statement required here is not about arbitrary operators but about the constrained `Theta_d` of an overlap-agreeing datum, where the theorem asserts the two conditions are equivalent. The forward direction is obtained through route (c), canonical recovery in both tensor orders, so it is exactly as heavy as that route | `marginalAB_recover_iff_isStarNormal` — `Completion.lean` | The Markov completion criterion | LOCAL-HEAVY implemented for the forward direction, N3, endpoint |
| The recovery map is calibrated from the supplied `tau_BC` and `gamma_B`, and recovery does not infer `tau_BC` from `sigma_AB` (6) | HJPW section IV; the calibration is implicit in every source formula | `petzChannel_apply` displays the supplement as `Tr((1 - P_B) X) • d.tau.val`; `petzChannel_gamma` and `petzCandidate_gamma` are `R_d(γ) = R_d^0(γ) = τ` — `Recovery.lean` | The recovery operation | LOCAL implemented, N2, endpoint |
| Classical gluing `p_*`, normalization, both marginals, conditional independence, uniqueness including zero mass (7) | HJPW Theorem 1 and eq (3), stated for `P_B(b) ≠ 0` and proved in three lines | `Dist`, `Dist.marginLeft`, `Dist.marginRight`, `Dist.marginAB`, `Dist.marginBC`, `Dist.marginB`, `Dist.marginB_eq`, `glue`, `glue_apply`, `glue_apply'`, `glue_apply_of_pos`, `glue_apply_of_eq_zero`, `glue_marginAB`, `glue_marginBC`, `CondIndep`, `glue_condIndep`, `glue_compare_of_condIndep`, `condIndep_unique`, `eq_of_condIndep`, `existsUnique_condIndep_completion`, `Dist.eq_zero_of_marginLeft_eq_zero`, `Dist.eq_zero_of_marginRight_eq_zero`, `Dist.eq_zero_of_marginB_eq_zero` — `Classical.lean` | Classical distributions, gluing, and conditional independence | LOCAL implemented, N1, endpoint |
| The classical comparison is surjective; injectivity is a separate question (7) | HJPW Theorem 1 gives surjectivity; injectivity is refuted by control 4 | `ClassicalDatum`, `classicalCompare`, `classicalCompare_glue`, `classical_compare_surjective`, `ClassicalCompletion`, `classicalCompletionEquiv`, `nonempty_classicalCompletion`, `subsingleton_condIndep_classicalCompletion` — `Classical.lean`; `Models.not_injective_classicalCompare` — `Models/FairBits.lean` | Classical distributions, gluing, and conditional independence; The fair-bit control | LOCAL implemented, N1, endpoint |
| Diagonal embedding in one fixed product basis, marginals to marginals, comparison to comparison (7) | HJPW section I, `rho_P = ∑ P(x)` times the projection onto `x`, and `Tr_Y rho_P` is the embedding of the marginal of `P` on `X` | `diagonalEmbed`, `diagonalEmbed_val`, `diagonalEmbed_injective`, `diagonalEmbed_ne_iff`, `traceLeftDensity_diagonalEmbed`, `traceRightDensity_diagonalEmbed`, `marginalAB_diagonalEmbed`, `marginalBC_diagonalEmbed`, `marginalB_diagonalEmbed`, `diagonalDatum`, `diagonalDatum_injective`, `compare_diagonalEmbed`, `compare_diagonalEmbed_eq_iff`, `completion_of_classical`, `nonempty_completion_diagonalDatum` — `Diagonal.lean` | Diagonal observations | LOCAL implemented, N1, endpoint |
| The quantum construction specializes to the classical formula, including the zero-mass branch, and diagonal data always pass the test (7) | HJPW Theorem 1 together with section I; no source proves the specialization of the support-corrected `Theta` | `recover_diagonalDatum`, `isStarNormal_Theta_diagonalDatum`, `gamma_diagonalDatum`, `Theta_diagonalDatum`, `markov_diagonalEmbed_glue`, `recover_compare_diagonalEmbed` — `Diagonal/Recovery.lean` | The diagonal specialization | LOCAL implemented, N4, endpoint |
| Classical conditional independence ↔ operational Markovness of the diagonal embedding (7) | HJPW Theorem 1 gives the classical half only; the bridge to the quantum operational definition is stated nowhere | `condIndep_iff_markov_diagonalEmbed`, `cmi_diagonalEmbed_eq_zero_iff` — `Diagonal/Recovery.lean` | The diagonal specialization | LOCAL implemented, N4, endpoint |
| Spectral entropy of a diagonal state is finite Shannon entropy, `S(rho_P) = H(P)`, zeros included (7) | HJPW section I; `Real.negMulLog_zero` supplies the convention | `vonNeumannEntropy_diagonalEmbed` — `Diagonal/Recovery.lean`, through `vonNeumannEntropy_eq_neg_trace` and `matLog_diagonal` — `Entropy.lean` | The diagonal specialization | LOCAL implemented, N4, endpoint |
| Pure-marginal extension lemma: any extension of a pure `AB` state is that state tensored with a state on `C` (7) | Absent from all three sources | `IsPure`, `IsPure.exists_unit_vector`, `IsPure.mul_self`, `Density.ofVector`, `isPure_ofVector`, `pure_extension_factors`, `marginalBC_of_pure_extension`, `traceA_reindex_kronecker` — `Pure.lean` | Purity and the pure-marginal extension theorem | LOCAL implemented, N2, endpoint |
| Control 1, overlap agreement without a joint state: two Bell marginals agree on a maximally mixed `B` yet `Completion` is empty (7) | Absent; follows from the extension lemma. PROPOSAL section 7 forbids a monogamy slogan in its place | `Models.bellState`, `Models.bellState_val_apply`, `Models.isPure_bellState`, `Models.traceLeft_bellState`, `Models.traceRight_bellState`, `Models.bellDatum`, `Models.bellDatum_sigma`, `Models.bellDatum_tau`, `Models.bellDatum_overlap`, `Models.not_exists_bell_joint`, `Models.bell_completion_isEmpty`, `Models.not_surjective_compare`, `Models.not_forall_overlap_completable` — `Models/Bell.lean` | The Bell obstruction | LOCAL implemented, N2, endpoint |
| Control 2, a joint state without a Markov completion: the `001` diagonal entry of `Theta Theta*` is `1/4` and that of `Theta* Theta` is `1/6` (7) | PROPOSAL section 7's own calculation; DGMM Corollary 1 only reports a numerical search for such an example | `Models.wState`, `Models.isPure_wState`, `Models.wMarginal`, `Models.marginalAB_wState`, `Models.marginalBC_wState`, `Models.wDatum`, `Models.compare_wState`, `Models.nonempty_completion_wDatum`, `Models.gamma_wDatum`, `Models.sqrt_wMarginal`, `Models.invSqrt_gamma_wDatum`, `Models.Theta_mul_conjTranspose_wDatum_001`, `Models.conjTranspose_mul_Theta_wDatum_001`, `Models.not_isStarNormal_Theta_wDatum`, `Models.w_control` — `Models/WState.lean`; `Models.w_markovCompletion_isEmpty`, `Models.w_separation`, `Models.not_markov_wState`, `Models.cmi_wState_ne_zero` — `Models/WStateFiber.lean` | The W-state separation | LOCAL implemented, N0 arithmetic and N3 in Lean, endpoint |
| Control 3, Markov completion and exact reconstruction, on a rank-deficient overlap realized inside a two-dimensional `B` (7) | Absent from the sources | `Models.fair_control`, `Models.recover_fairDatum`, `Models.isStarNormal_Theta_fairDatum`, `Models.marginalAB_recover_fairDatum`, `Models.marginalBC_recover_fairDatum`, `Models.markov_recover_fairDatum`, `Models.fair_markovCompletion_unique`, `Models.fair_support_branch` — `Models/FairBitsMarkov.lean`; `Models.fairDatum`, `Models.fairDatum_eq` — `Models/FairBits.lean` | The fair-bit controls | LOCAL implemented, N4, endpoint |
| Control 4, a unique Markov completion does not determine the actual joint state: two distinct diagonal joints with equal comparison data, one Markov and one not, with reconstruction selecting the former (7) | Absent from the sources | `Models.fair_selection`, `Models.markov_diagonalEmbed_indep`, `Models.not_markov_diagonalEmbed_corr`, `Models.cmi_diagonalEmbed_corr_ne_zero`, `Models.recover_compare_diagonalEmbed_corr` — `Models/FairBitsMarkov.lean`; `Models.compare_diagonal_indep_eq_corr`, `Models.diagonalEmbed_indep_ne_corr`, `Models.not_injective_compare`, `Models.not_subsingleton_completion_fairDatum` — `Models/FairBits.lean` | The fair-bit controls; The fair-bit control | LOCAL implemented, N4, endpoint |
| The rank-deficient overlap and the support branch of the recovery channel are exercised, not avoided (7) | PROPOSAL section 7's explicit requirement to realize the constant `B` value inside a two-dimensional space | `Models.indep`, `Models.corr`, `Models.marginB_indep_true`, `Models.marginB_indep_false`, `Models.marginB_corr_true`, `Models.condIndep_indep`, `Models.not_condIndep_corr`, `Models.glue_compare_indep` — `Models/FairBits.lean`; `Models.gamma_fairDatum`, `Models.supportProj_fairDatum`, `Models.gamma_fairDatum_not_posDef`, `Models.outsideInput`, `Models.outsideInput_ne_zero`, `Models.trace_outsideInput`, `Models.supportProj_mul_outsideInput`, `Models.petzCandidate_outsideInput`, `Models.petzChannel_outsideInput` — `Models/FairBitsRecovery.lean` | The fair-bit control; The singular-support boundary certificate | LOCAL implemented, N1–N2, endpoint |
| Numerical experiments may locate examples, but the distinguishing statements must be exact Lean theorems (7) | PROPOSAL section 7's own instruction | `scripts/witnesses.py`, exact sympy rational and radical arithmetic, 94 named checks; it certifies matrix and scalar identities only, and complete positivity, CPTP status and Markovness are Lean obligations | — | reconnaissance, N0 |
| Baseline Lean/mathlib pair taken from the accepted Amalgam snapshot, with a reproducible package source and revision (8) | PROPOSAL section 8; Amalgam's own dependency metadata | `lakefile.toml` requires Amalgam by git at the pinned revision and inherits mathlib from it; `lean-toolchain` names `leanprover/lean4:v4.33.1`. Tabulated under [Pinned revisions](#pinned-revisions) | — | AVAILABLE, N0, reconnaissance |
| Dependency reconnaissance over the pinned mathlib, by declaration as well as filename (8) | PROPOSAL section 8 names seven mathlib files as pointers, not as a claim of coverage | The seven named modules are checked to exist at the pinned revision by the imports of `Status.lean`; the survey of what is present and absent is the [API inventory](#api-inventory) and [Confirmed absent from the pinned mathlib](#confirmed-absent-from-the-pinned-mathlib) above | — | reconnaissance, N0 |
| Reuse the mathlib CP-map interface where it fits, or prove the complete-positivity meaning of a finite-matrix channel representation and supply the bridge (8) | mathlib's `CompletelyPositiveMap`; the positivity bridge it needs is absent, see the table above | `cstarMatrixStarAlgEquiv`, `compStarAlgEquiv`, `cstarMatrix_nonneg_iff_posSemidef`, `IsCompletelyPositive.toCompletelyPositiveMap`, `IsCompletelyPositive.toCompletelyPositiveMap_apply` — `Channel/CStarBridge.lean`, a leaf module imported only by `Status.lean`, so no norm is fixed on matrices on the proof route | Complete positivity and channels | LOCAL implemented, N2, reconnaissance |
| Module boundaries follow the proofs that consume them; generic mathematics keeps generic names and witness-specific calculations live in `Models` (8) | PROPOSAL section 8's shape suggestion, which it says is not binding | The realized layout is [C11](#c11--naming-and-module-layout); every `Models/*` module is witness-specific and the generic proof modules do not import models; the root aggregator and Status manifest collect both | — | LOCAL implemented, every milestone, reconnaissance |
| Transport: local unitary changes of basis preserve the comparison, the criterion, and reconstruction (8) | Absent; `Matrix.IsHermitian.eigenvectorUnitary` and `Matrix.IsUnit.posSemidef_star_left_conjugate_iff` (`LinearAlgebra/Matrix/PosDef.lean:392`) are the relevant mathlib tools | `conjDensity`, `conjDensityEquiv`, `pairUnitary`, `localUnitary`, `conjLocal`, `conjDatum`, `conjDatum_eq_congr`, `traceLeftDensity_conjDensity`, `traceRightDensity_conjDensity`, `marginalAB_conjLocal`, `marginalBC_conjLocal`, `marginalB_conjLocal`, `compare_conjLocal`, `Theta_conjDatum`, `isStarNormal_Theta_conjDatum_iff`, `recover_conjDatum`, `vonNeumannEntropy_conjDensity`, `cmi_conjLocal`, `markov_conjLocal_iff`, `completionCongr`, `markovCompletionCongr`, `markovEquiv_conjLocal`, `conjLocal_conjLocal_inv`, `conjDatum_conjDatum_inv`, with `cfc_unitary_conj`, `sqrt_conj`, `invSqrt_conj`, `charpoly_conj` as its spectral inputs; `supportProj_conj` is a companion lemma in the same module consumed by nothing — `Transport/Unitary.lean` | Transport under local unitaries | LOCAL implemented, N4, endpoint |
| Finite index types cover the stated Hilbert-space generality: relabelling preserves comparison, recovery, the criterion and Markovness in both directions (8) | Absent; `Matrix.charpoly_reindex`, `Matrix.posSemidef_submatrix_equiv`, `Matrix.submatrix_mul_equiv` and `Equiv.prodCongr` are the mathlib tools | `reindexDensity`, `reindexDensityEquiv`, `localEquiv`, `reindexLocal`, `reindexDatum`, `traceLeftDensity_reindexDensity`, `traceRightDensity_reindexDensity`, `marginalAB_reindexLocal`, `marginalBC_reindexLocal`, `marginalB_reindexLocal`, `compare_reindexLocal`, `gamma_reindexDatum`, `Theta_reindexDatum`, `isStarNormal_Theta_reindexDatum_iff`, `recover_reindexDatum`, `vonNeumannEntropy_reindexDensity`, `cmi_reindexLocal`, `markov_reindexLocal_iff`, `completionReindex`, `markovCompletionReindex`, `markovEquiv_reindexLocal`, `reindexDatum_symm_reindexDatum` — `Transport/Reindex.lean`; the spectral reindexing inputs `sqrt_submatrix_equiv` — `Quantum/Matrix.lean`; `invSqrt_submatrix_equiv` — `Spectral.lean`; `vonNeumannEntropy_submatrix_equiv` — `Entropy.lean` | Transport under relabelling | LOCAL implemented, N4, endpoint |
| The Descent recognition: `cmi` is the lattice defect of the marginal entropies on the square with bottom `B`, sides `AB` and `BC`, and top `ABC` (2) | `Descent.defect K a b = K a + K b - K (a ⊓ b) - K (a ⊔ b)` in `/home/typh/dev/descent/Descent/Core/Defect.lean` | Recorded in [Descent recognition](#descent-recognition) below. `cmi` is defined directly; no dependency on Descent is added, since none is consumed | Entropy | reconnaissance, N0 |

### Closure of PROPOSAL section 11

The declared scope is complete when the five conditions below hold. Each names
the compiled declarations that discharge it; all are implemented, and none is
carried by prose alone.

| Condition | Compiled evidence |
| --- | --- |
| 1. The physical comparison and its fibers are identified through real partial traces, with the classical specialization checked | `compare = Function.Pullback.lift marginalAB marginalBC marginalB_eq` by `compare_eq_lift`, with `traceA` and `traceC` the actual partial traces; `completion_equiv` exhibits both marginal equations; `nonempty_completion_iff` and `subsingleton_completion_iff` are the pointwise criteria. The classical specialization is `compare_diagonalEmbed`, `recover_diagonalDatum`, `isStarNormal_Theta_diagonalDatum`, `condIndep_iff_markov_diagonalEmbed` and `vonNeumannEntropy_diagonalEmbed` |
| 2. The exact Markov completion criterion holds for arbitrary finite dimensions, including singular states, with an actual CPTP recovery operation and both round trips | `marginalAB_recover_iff_isStarNormal`, `markovCompletion_nonempty_iff_isStarNormal` and `exists_markov_completion_iff` at arbitrary `Fintype`/`DecidableEq` indices with no invertibility hypothesis; `petzChannel_isChannel` is the CPTP operation and `recover_eq_channel_apply` its action; `compare_recover`, `recover_compare` and `markovEquiv` are the round trips. Singularity is not an edge case: `invSqrt_gamma_invSqrt` returns `P_B` rather than `1`, and `sigma_support` and `tau_support` are what replace the sources' invertibility step |
| 3. Markovness has its proved conditional-mutual-information meaning, and completion uniqueness and the entropy-gap law are established | `markov_iff_cmi_eq_zero`, from `cmi_nonneg`, `Markov.cmi_eq_zero` and `markov_of_cmi_eq_zero`, which rest on `relEntropy_map_le` and `petzMap_apply_eq_of_relEntropy_eq`; `markovCompletion_subsingleton` and `markovCompletion_val_eq_recover`; `entropy_gap`, `entropy_le_recover` and `entropy_eq_recover_iff` |
| 4. The four controls separate every claimed distinction through the same API | `Models.bell_completion_isEmpty`, `Models.w_separation`, `Models.fair_control` with `Models.fair_support_branch`, and `Models.fair_selection`. All four are stated with the production `Datum`, `compare`, `Theta`, `recover`, `Completion` and `MarkovCompletion`, and none introduces a parallel definition |
| 5. The support and transport conventions, public claims, dependencies, and proof assumptions pass the closure audit | The support convention is the `invSqrt`/`supportProj` layer of `Support.lean` with `petzChannel`'s supplement calibrated from `d.tau`; the transport convention is C10, implemented in `Transport/Unitary.lean` and `Transport/Reindex.lean`. Public claims are mirrored as typed examples in `Status.lean`; dependencies are pinned in `lakefile.toml` and `lean-toolchain`; the axiom audit and the import audit are recorded in `REVIEW.md` for the accepted candidate |

## Proof route

### (a) Strong subadditivity, `0 ≤ I_rho(A:C | B)`

**One argument covers both this section and route (c).** The whole of routes
(a) and (c) is a single inequality between two quadratic forms on the
Hilbert–Schmidt space, together with its equality case:

```text
  <(Phi sigma)^{1/2}, ( V^H phi_t(Delta) V - phi_t(Delta') ) (Phi sigma)^{1/2} >  >=  0,
```

where `Delta` is the relative modular operator of the pair, `Delta'` is that of
its image, and `V` is the contraction built from the Hilbert–Schmidt **adjoint
of the channel**. Integrating that form over `t` is monotonicity of relative
entropy (this section); the case where it vanishes is canonical Petz recovery
(route (c)). There is no second construction. Kraus extraction, Choi's theorem,
Stinespring dilation, twirling, joint operator concavity of the parallel sum,
Lieb concavity and the operator integral representation of `-log` are all
**off the route** and appear in no step of either section.

The numbered chain, with hypotheses and status marks, is stated once under
route (c) because the two sections share every lemma up to lemma 12. Route (a)
is lemmas 1–12; route (c) continues with 13–22.

#### The two prerequisites, stated with hypotheses

These are how monotonicity is obtained at full CPTP generality without a
dilation. Both are restated here so this section is self-contained; both are
proved under route (c).

> **Schwarz inequality for the adjoint (route (c) lemmas 1–4).** Let
> `Phi : M_n(C) →ₗ[C] M_m(C)` be linear, completely positive and trace
> preserving, and let `Phi^*` be its Hilbert–Schmidt adjoint, characterized by
> `Tr (Phi^*(Y) X) = Tr (Y Phi(X))`. Then `Phi^*` is unital, completely
> positive, and satisfies
>
> ```text
> Phi^*(Y^H) Phi^*(Y) <= Phi^*(Y^H Y)    for every Y in M_m(C).
> ```
>
> Hypotheses used: complete positivity of `Phi` only through 2-positivity, at
> the ancilla `Fin 2` of C7; trace preservation of `Phi` only through
> `Phi^*(I) = I`. No Kraus family, no ancilla dilation, no minimality.
> Status: LOCAL (lemma 1 easy, lemma 2 moderate, lemma 3 moderate). The two
> nontrivial ingredients are that the adjoint of a `k`-positive map is
> `k`-positive, and that a unital 2-positive map satisfies Kadison–Schwarz;
> both have short block-matrix proofs given under route (c).

> **Monotonicity of relative entropy under an arbitrary channel (route (c)
> lemma 12).** Let `Phi` be as above and let `rho`, `sigma` be positive
> semidefinite on `M_n(C)` with `supp rho ⊆ supp sigma`. Then both sides are
> finite and
>
> ```text
> S(Phi rho ‖ Phi sigma)  <=  S(rho ‖ sigma).
> ```
>
> Hypotheses used: exactly the two above, plus `supp rho ⊆ supp sigma`. No
> invertibility of `rho`, `sigma`, `Phi rho` or `Phi sigma`, and no limit of
> faithful states. Status: LOCAL-HEAVY; it is the one substantial analytic
> item on the whole route. Source: HMPB Theorem 4.3 at `f(x) = x log x`, with
> the representing measure of `x log x` supplied by HMPB Example 8.3(i).

Route (b) step 6 consumes the second statement at `Phi = Lambda = id_A ⊗ R`
for the arbitrary CPTP `R` witnessing `Markov rho`. Its Schwarz hypothesis is
discharged by the first statement applied to `Lambda`, which needs that the
ampliation of a completely positive map is completely positive and that
`Lambda^* = id_A ⊗ R^*`. Both are LOCAL and mechanical from C7's definition.
**Nothing anywhere on the route decomposes `R`.**

#### The specialization to strong subadditivity

1. **Support.** `supp rho_ABC ⊆ supp (rho_A ⊗ rho_BC)`, route (b) step 2.
   LOCAL. This is the only hypothesis of the monotonicity statement beyond
   `Phi` being a channel.
2. **The channel and its adjoint.** `Phi := Tr_C` is a channel (C3 laws 2 and
   4 give trace preservation and positivity; complete positivity is C7's
   definition at each ancilla), and `(Tr_C)^*(Y) = extC Y = Y ⊗ I_C` under the
   C2 associator. That adjoint is a **unital `*`-algebra homomorphism** (C6
   `map_one`, `map_mul`, `map_star`), so its Schwarz inequality holds with
   equality and the first prerequisite above is free in this instance: lemmas
   2 and 3 are not invoked at all for strong subadditivity. LOCAL.
3. **Marginals.** `Tr_C (rho_A ⊗ rho_BC) = rho_A ⊗ rho_B` and
   `Tr_C rho_ABC = rho_AB`. LOCAL, C3 law 5 plus C3 law 2.
4. **The inequality.** Monotonicity gives
   `S(rho_AB ‖ rho_A ⊗ rho_B) ≤ S(rho_ABC ‖ rho_A ⊗ rho_BC)`, and route (b)
   step 4 identifies the difference as `I_rho(A:C | B)`, so `0 ≤ cmi rho`.
   LOCAL.

The `sigma = rho_AB ⊗ I_C/d_C` variant is no longer used. It was preferred
only because it made the support hypothesis automatic; `rho_A ⊗ rho_BC` is
needed anyway for route (c), its support hypothesis is a stated local lemma,
and running two different reference states would double the entropy-identity
work of route (b) step 3.

### (b) `Markov rho → I_rho(A:C | B) = 0`

Hypothesis: a CPTP `R : B(H_B) → B(H_BC)` with `rho = (id_A ⊗ R)(rho_AB)`, where
`rho_AB = Tr_C rho`.

Steps 2, 3 and 4 hold for every joint state and use no part of that hypothesis.
They are entropy bookkeeping about `rho`'s own marginals, and route (a) cites
them at that generality; only steps 1, 5, 6 and 7 are conditional on
`Markov rho`.

1. `R(rho_B) = rho_BC`, by applying `Tr_A` to the hypothesis and using
   `Tr_A ∘ (id_A ⊗ R) = R ∘ Tr_A`. LOCAL, easy. This is PROPOSAL section 5's
   `R(rho_B) = rho_BC` law, and it is the only place trace preservation of `R` is
   not yet used.
2. Unconditional. Support facts needed for finiteness:
   `supp rho_ABC ⊆ supp rho_A ⊗ supp rho_BC` and
   `supp rho_AB ⊆ supp rho_A ⊗ supp rho_B`. Both reduce to the single lemma
   `supp rho ⊆ supp (Tr_2 rho) ⊗ H_2`, applied twice and intersected. LOCAL.
   Without them, HJPW eqs (4) and (5) are equalities of `+∞` and certify nothing,
   which is exactly PROPOSAL section 3's warning.
3. Unconditional. The two relative-entropy identities, HJPW eqs (4) and (5):
   `S(rho_AB‖rho_A ⊗ rho_B) = S(rho_A) + S(rho_B) - S(rho_AB)` and
   `S(rho_ABC‖rho_A ⊗ rho_BC) = S(rho_A) + S(rho_BC) - S(rho_ABC)`. Each needs
   `log(X ⊗ Y) = log X ⊗ 1 + 1 ⊗ log Y` on the joint support. LOCAL, moderate.
4. Unconditional. HJPW eq (6): subtracting,
   `S(rho_ABC‖rho_A ⊗ rho_BC) - S(rho_AB‖rho_A ⊗ rho_B) = I_rho(A:C | B)`. LOCAL,
   arithmetic.
5. `≥ 0` is route (a) applied with `Phi = Tr_C`, giving
   `S(rho_ABC‖rho_A ⊗ rho_BC) ≥ S(rho_AB‖rho_A ⊗ rho_B)`.
6. `≤ 0` is the same monotonicity theorem applied to `Lambda = id_A ⊗ R` for
   the CPTP `R` supplied by `Markov rho`, using
   `Lambda(rho_A ⊗ rho_B) = rho_A ⊗ R(rho_B) = rho_A ⊗ rho_BC` from step 1 and
   `Lambda(rho_AB) = rho_ABC` from the hypothesis. This is the only place the
   theorem is used at full CPTP generality. Its Schwarz hypothesis is
   discharged by lemmas 3–4 of route (c): `Lambda` completely positive and
   trace preserving forces `Lambda^*` unital and 2-positive, and a unital
   2-positive map satisfies Kadison–Schwarz. No Kraus decomposition, Choi
   matrix or Stinespring dilation of `R` is extracted anywhere. LOCAL.
7. Both inequalities together force `I_rho(A:C | B) = 0`.

Additionally, for use by route (c) in the mirrored order, record the mirrored
identities alongside steps 3–4:

3'. `S(rho_ABC‖rho_AB ⊗ rho_C) = S(rho_AB) + S(rho_C) - S(rho_ABC)` and
`S(rho_BC‖rho_B ⊗ rho_C) = S(rho_B) + S(rho_C) - S(rho_BC)`, on the
supports `supp rho_ABC ⊆ supp (rho_AB ⊗ rho_C)` and
`supp rho_BC ⊆ supp (rho_B ⊗ rho_C)`. LOCAL, the same proof as step 3
with `A` and `C` exchanged.

4'. Subtracting, `S(rho_ABC‖rho_AB ⊗ rho_C) - S(rho_BC‖rho_B ⊗ rho_C)     = I_rho(A:C | B)`. LOCAL, arithmetic; `I_rho(A:C | B)` is visibly the same
number as in step 4, since C9 defines it symmetrically in `A` and `C`.

Steps 3' and 4' are pure entropy bookkeeping. They do not presuppose route (c)
and are not used in route (b)'s own conclusion.

### (c) `I_rho(A:C | B) = 0 → rho` is recovered by the Petz channel of its own marginals

**Chosen route: HMPB Theorem 5.1, implication chain (v) ⟹ (vi) ⟹ (x), with
the relative-entropy input supplied by HMPB Theorem 4.3 for `f(x) = x log x`
and Example 8.3(i).** This is one concrete finite-dimensional route, stated
below as a chain of 22 lemmas. Nothing in it is a limit of faithful states,
an analytic continuation in a complex variable, a Stone–Weierstrass
approximation, a Kraus or Stinespring decomposition, a direct-sum structure
theorem, or the Connes cocycle.

Sources actually consumed:

- HMPB Definition 2.1, Corollary 2.3 (2.6), Lemma 3.1, Lemma 3.2,
  eq. (3.1)–(3.2), eq. (4.1)–(4.2), Lemma 4.1, Lemma 4.2 (4.3), eq. (4.9),
  Theorem 4.3 with (4.12)–(4.14), Theorem 5.1 (iv)⟹(v)⟹(vi)⟹(x),
  Theorem 8.1, Example 8.3(i). HMPB Lemma 5.2 (Cauchy-matrix invertibility)
  and HMPB Lemma 3.9 / Corollary 3.10 (multiplicative domain) are read but
  **not** consumed; lemmas 15 and 18 below replace them with shorter
  finite-dimensional arguments. HMPB Lemma 3.5 (monotonicity of the Renyi
  2-divergence) is used in Theorem 4.3 only to handle the `b x²` term of the
  integral representation; for `f(x) = x log x` that coefficient is `b = 0`
  (Example 8.3(i)), so Lemma 3.5 is not consumed either.
- Petz 2003 sections 2–3, eqs. (3), (4), (5), (7), (8), (9), (10), (11) and
  Theorem 2, plus Lemma 1 of its section 4, for orientation and for the two
  places where HMPB's treatment is strictly needed instead (note *Why not
  Petz 2003 verbatim*).
- HJPW eqs. (8), (10), (11) and Theorem 3, only as the statement of the target
  in the specialized form; HJPW's own proof is not used, and Theorem 6,
  Koashi–Imoto, Lemma 12 and Lemma 13 are off the route entirely.
- Nothing is consumed from Petz 1986/1988, Jenčová–Petz, Mosonyi–Petz,
  Jenčová 2011 or Ohya–Petz. Those were read to choose the route and are not
  dependencies of it.

#### Representation

Every operator below is a matrix. `M_n(C)` carries the Hilbert–Schmidt inner
product `⟨X, Y⟩ = Tr(Xᴴ Y)`, and is identified with `EuclideanSpace C (n × n)`
by `X ↦ fun (i, j) => X i j`; that identification is an isometry, so a linear
operator on `M_n(C)` is a matrix indexed by `n × n` and its Hilbert–Schmidt
adjoint is its conjugate transpose. Under it,

```text
L_X = X ⊗ₖ 1,     R_Y = 1 ⊗ₖ Yᵀ,     L_X R_Y = X ⊗ₖ Yᵀ.
```

Norms of vectors in the Hilbert–Schmidt space are Hilbert–Schmidt norms.
Norms of operators, including `V` and the matrices in lemmas 5 and 10, are
the induced Euclidean operator norms. In particular the identity
`‖Z‖² = ‖Z Zᴴ‖` in lemma 10 is an operator-norm identity, not an identity for
the Hilbert–Schmidt norm or Lean's default entrywise matrix norm. Make the
operator representation or local norm scope explicit wherever those laws
are used.

So `Delta := L_rho R_sigma^{-1} = rho ⊗ₖ (sigma^{-1})ᵀ` is an ordinary matrix
on `n × n`, positive semidefinite by `Matrix.posSemidef_transpose_iff` and
`Matrix.PosSemidef.kronecker`, and all of C5's functional calculus applies to
it unchanged. No modular theory, no von Neumann algebra, no unbounded
operator: `Delta` is a Kronecker product of two positive semidefinite
matrices. AVAILABLE for the two positivity facts, LOCAL for the isometry and
the two multiplication identities.

Throughout: `X^{-1}` is the pseudo-inverse (C5 `invSqrt` for `X^{-1/2}`),
`X^0` is the support projection (C5 `supportProj`), and `supp X ⊆ supp Y`
abbreviates `X^0 ≤ Y^0`. No invertibility assumption is imposed on `rho`,
`sigma` or their images; the shifted resolvents are positive definite.

#### Compression to the supports

The whole route lives on `supp sigma` and `supp (Phi sigma)`. Stating that
once fixes the meaning of every pseudo-inverse below, and it is what makes the
sources' invertibility hypotheses literally true rather than approximated.

Set

```text
A_1 := sigma^0 M_n(C) sigma^0,          A_2 := (Phi sigma)^0 M_m(C) (Phi sigma)^0,
```

two finite-dimensional C\*-algebras with units `sigma^0` and `(Phi sigma)^0`.

1. **`Phi` restricts.** `Phi` maps `A_1` into `A_2`, and the restriction is
   completely positive and **trace preserving on `A_1`**. LOCAL, easy.
   Positivity: for `0 ≤ X ∈ A_1` we have `X ≤ c · sigma` for some `c > 0`,
   hence `Phi X ≤ c · Phi sigma`, hence `supp Phi X ⊆ supp Phi sigma`;
   linearity extends this from the positive cone. Trace preservation on the
   corner, as opposed to on all of `M_n(C)`, is HMPB Lemma 3.2(iv), and it is
   equivalent to `Tr Phi(sigma) = Tr sigma`.

2. **The adjoint of the restriction is the compression of the adjoint.** For
   `Y ∈ A_2`, `(Phi|_{A_1})^*(Y) = sigma^0 Phi^*(Y) sigma^0 =: Psi(Y)`, since
   `Tr (Psi(Y) X) = Tr (Phi^*(Y) X) = Tr (Y Phi X)` for `X ∈ A_1`. It is
   unital as a map `A_2 → A_1`, that is `Psi((Phi sigma)^0) = sigma^0`, which
   is again HMPB Lemma 3.2 (i)⟺(ii). LOCAL, easy. **`Psi` is therefore not an
   ad hoc gadget: it is the adjoint of the compressed channel, and lemma 18
   below is its Schwarz inequality.**

3. **What becomes invertible.** In `A_1` the element `sigma` is invertible,
   and in `A_2` so is `Phi sigma`; their inverses are the pseudo-inverses of
   C5. **These are exactly the two invertibility hypotheses Petz 2003 section
   3 imposes** on `D_1` and `T(D_1)`, so on the compression his argument
   applies with no hypothesis weakened and nothing approximated.

4. **What does not become invertible, and is never needed.** `rho` may still
   be singular inside `supp sigma`, so `Delta` is not invertible. Nothing on
   the route needs it. Petz 2003 additionally assumes `D_2` invertible because
   his pairing writes the relative entropy as `-⟨D_1^{1/2}, (log Delta) D_1^{1/2}⟩`
   and `log` is undefined at `0`; HMPB's pairing writes it as
   `⟨sigma^{1/2}, f(Delta) sigma^{1/2}⟩` with `f(x) = x log x` and `f(0) = 0`,
   so the kernel of `Delta` contributes nothing. This is the second reason the
   HMPB convention is the one adopted.

5. **How the modular operator sees the supports.** Let
   `E := L_{rho^0} R_{sigma^0}`, the orthogonal projection `X ↦ rho^0 X sigma^0`
   on the Hilbert–Schmidt space, and let `P_1` be the projection onto `A_1`,
   `X ↦ sigma^0 X sigma^0`. Then, using `rho^0 ≤ sigma^0`,

   ```text
   Delta = E Delta = Delta E = P_1 Delta P_1,
   ```

   so `Delta` annihilates the orthogonal complement of `A_1`, preserves `A_1`,
   and is positive definite on `ran E`. LOCAL, easy. Consequently, for any `f`
   with `f(0) = 0`, `f(Delta) = f(Delta) E = E f(Delta)`, and the divergence
   `⟨sigma^{1/2}, f(Delta) sigma^{1/2}⟩` depends only on `E sigma^{1/2} = rho^0 sigma^{1/2}`. **Both functions that appear inside a divergence on
   this route, `x log x` and `phi_t(x) = -x/(x+t)`, vanish at `0`**, which is
   what makes the formula insensitive to the kernel.

6. **Where a function that does not vanish at `0` is used.** The resolvent
   `(Delta + t)^{-1}`, `t > 0`, appears in lemmas 14 to 16. It is a genuine
   inverse on the whole Hilbert–Schmidt space because `Delta ≥ 0` and `t > 0`,
   so those lemmas need no restriction at all, and the spectral projection
   `E_0` at the eigenvalue `0` is simply one of the finitely many projections
   they range over. It is discarded again at lemma 17, whose single function
   `h = sqrt` has `h(0) = 0`.

7. **`V` under compression.** `V` as defined in lemma 8 maps into `M_n(C)`;
   the compressed contraction is `Vtilde = P_1 ∘ V`, and
   `Vtilde^* = V^*|_{A_1}`. Every identity the route uses is unchanged,
   because `V (Phi sigma)^{1/2} = sigma^{1/2} ∈ A_1`,
   `V^* sigma^{1/2} = (Phi sigma)^{1/2}`, and `Delta = P_1 Delta P_1` gives
   `Vtilde^* Delta Vtilde = V^* Delta V`. LOCAL, easy.

**Formalization decision.** The compression is the invariant meaning; the
representation of record stays on the full index types with C5's
`supportProj` and `invSqrt`. A corner `sigma^0 M_n(C) sigma^0` is not a matrix
algebra over an index type until a basis of the support is chosen, and that
choice would have to be transported through every lemma and would collide with
C1's fixed index types and C10's transport laws. Every statement on the route
is already written with support projections, so the two pictures differ only
by the dictionary above.

#### The chain

Standing data for lemmas 1–19: finite nonempty index types, a linear map
`Phi : M_n(C) →ₗ[C] M_m(C)` with `IsChannel Phi` (C7), and
`rho, sigma : M_n(C)` positive semidefinite with `supp rho ⊆ supp sigma`.
`Phi^*` is the Hilbert–Schmidt adjoint, characterized by
`Tr(Phi^*(Y) X) = Tr(Y Phi(X))`. Write `Delta := L_rho R_sigma^{-1}` and
`Delta' := L_{Phi rho} R_{(Phi sigma)}^{-1}`.

01. **Adjoint elementary laws.** `Phi^*` exists, is unique, is linear, is
    `*`-preserving (`Phi^*(Yᴴ) = Phi^*(Y)ᴴ`), and `Phi^*(I) = I` iff `Phi` is
    trace preserving. LOCAL, easy; the last is
    `Tr(Phi^*(I) X) = Tr(Phi X) = Tr X` for all `X`.
    Implemented: `hsAdjoint`, `hsInner_hsAdjoint`, `hsAdjoint_unique`,
    `hsAdjoint_conjTranspose`, `hsAdjoint_one_iff`, `IsChannel.hsAdjoint_one`.

02. **Positivity transfers to the adjoint.** For linear `Psi` between matrix
    algebras, `Psi` is positive iff `Psi^*` is positive; consequently `Psi` is
    `k`-positive iff `Psi^*` is, since `(id_k ⊗ Psi)^* = id_k ⊗ Psi^*`. LOCAL,
    moderate. Proof: `Z` is positive semidefinite iff `Tr(YZ) ≥ 0` for every
    positive semidefinite `Y`, tested on rank-one `Y = v vᴴ`; a complex matrix
    with real nonnegative quadratic form is Hermitian and positive
    semidefinite. Support: `Matrix.posSemidef_iff_dotProduct_mulVec`. **This is
    the step that removes Choi's theorem from the program**: complete
    positivity of `Phi^*` is obtained from complete positivity of `Phi`
    directly, with no Kraus operators.
    Implemented: `hsAdjoint_posSemidef` and `IsCompletelyPositive.hsAdjoint`,
    through `ampliate_hsAdjoint`.

03. **Kadison–Schwarz.** If `Psi : M_m(C) →ₗ[C] M_n(C)` is unital and
    2-positive then `Psi(Yᴴ Y) ≥ Psi(Y)ᴴ Psi(Y)` for every `Y`. LOCAL,
    moderate. Proof: with `N := Matrix.fromRows Yᴴ 1`,

    ```text
    N * Nᴴ = fromBlocks (Yᴴ Y) Yᴴ Y 1 ≥ 0
    ```

    by `Matrix.fromRows_mul_fromCols`,
    `Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose` and
    `Matrix.posSemidef_self_mul_conjTranspose`. Apply `id_2 ⊗ Psi`, which is
    entrywise on blocks and is C7's `ampliate (Fin 2)` after
    `Matrix.compRingEquiv`, to get
    `fromBlocks (Psi (YᴴY)) (Psi(Y)ᴴ) (Psi Y) 1 ≥ 0`; then
    `Matrix.PosDef.fromBlocks₂₂` with the invertible positive definite corner
    `Psi(I) = 1` gives `Psi(YᴴY) - Psi(Y)ᴴ 1⁻¹ Psi(Y) ≥ 0`. Support:
    `Matrix.PosDef.fromBlocks₂₂` (AVAILABLE,
    `LinearAlgebra/Matrix/PosDef.lean:582`),
    `Matrix.fromRows_mul_fromCols` (AVAILABLE,
    `Data/Matrix/ColumnRowPartitioned.lean:237`),
    `Matrix.posSemidef_self_mul_conjTranspose` (AVAILABLE,
    `LinearAlgebra/Matrix/PosDef.lean:365`).
    Implemented: `kadison_schwarz`. The block bookkeeping is `ofBlockCol`,
    `blockOf` and `conjTranspose_ofBlockCol_mul_mul`, which replace the
    `fromBlocks` route with a two-index column of blocks; the Schur complement is
    not needed once the conjugating column is chosen as `(1, -Psi Y)`.

04. **`Phi^*` is a Schwarz map.** For `IsChannel Phi`, `Phi^*` is unital
    (lemma 1) and completely positive, hence 2-positive (lemma 2 with the C7
    `Fin k` quantifier at `k = 2`), hence satisfies
    `Phi^*(Yᴴ)Phi^*(Y) ≤ Phi^*(YᴴY)` (lemma 3). LOCAL. For `Phi = Tr_C` this is
    an equality, since `Phi^*(Y) = Y ⊗ I_C` is a unital `*`-algebra
    homomorphism (C6); lemmas 2 and 3 are then not used at all.
    Implemented: `IsChannel.hsAdjoint_schwarz`, with the mirrored order
    `IsChannel.hsAdjoint_schwarz'`.

05. **Support monotonicity.** `supp rho ⊆ supp sigma` implies
    `supp Phi(rho) ⊆ supp Phi(sigma)`, and `Tr Phi(rho) = Tr rho`. LOCAL, easy.
    The case `sigma = 0` has `rho = 0` and is immediate. Otherwise,
    `rho ≤ c · sigma` for some `c > 0` because `rho ≤ ‖rho‖ rho^0 ≤ ‖rho‖ sigma^0 ≤ ‖rho‖ mu^{-1} sigma` with `mu` the least nonzero
    eigenvalue of `sigma`; positivity of `Phi` preserves that inequality. The
    domination argument is the one HMPB Lemma 3.1 runs, but that lemma states
    support *equality* transfer, `A^0 = B^0 → Phi(A)^0 = Phi(B)^0`, so the
    inclusion is proved locally rather than cited. The trace half is HMPB
    Lemma 3.2(iv).
    Implemented: `SuppLE.map`, whose domination step is `SuppLE.exists_le_smul`
    and `exists_smul_one_sub_posSemidef`, together with `IsChannel.tp` for the
    trace half.

06. **`f`-divergence, spectral form.** With `rho = Σ_a a P_a`,
    `sigma = Σ_b b Q_b` the spectral decompositions and
    `supp rho ⊆ supp sigma`,

    ```text
    ⟨sigma^{1/2}, f(Delta) sigma^{1/2}⟩ = Σ_{a} Σ_{b ≠ 0} b · f(a/b) · Tr(P_a Q_b)
    ```

    for every `f : ℝ → ℝ`. LOCAL, moderate. This is HMPB (2.6) restricted to
    the support-inclusion case, and it is the only computation rule the route
    needs for `S_f`. Support: C5's `cfc` mechanism, `Matrix.finite_real_spectrum`.
    Implemented: `form_deltaFun_vec_sqrt`, with the weights `overlapWeight` and
    their doubly stochastic laws `sum_overlapWeight_left`,
    `sum_overlapWeight_right`, and their vanishing `overlapWeight_eq_zero`.

07. **Relative entropy in modular form.** For `supp rho ⊆ supp sigma`,

    ```text
    S(rho‖sigma) = Tr rho (log rho - log sigma)
                 = ⟨sigma^{1/2}, f(Delta) sigma^{1/2}⟩,   f(x) = x log x
    ```

    LOCAL, moderate, immediately from lemma 6:
    `Σ b (a/b) log(a/b) Tr(P_a Q_b) = Σ a (log a - log b) Tr(P_a Q_b)`.
    Note the vector slot carries `sigma^{1/2}`, not `rho^{1/2}`; this is HMPB's
    convention and it is what makes the singular case work without a limit,
    because `sigma^{1/2}` is the vector `V` is calibrated on.
    Implemented: `trace_cfc_mul_cfc` and `relEntropy_eq_sum` for the trace-pairing
    form, `form_deltaFun_vec_sqrt` for the modular form, and
    `resolventForm_eq_resolventSum` for the identification the route consumes.

08. **The contraction `V`.** Define
    `V : M_m(C) →ₗ[C] M_n(C)`, `V(X) := Phi^*(X (Phi sigma)^{-1/2}) sigma^{1/2}`
    (HMPB (4.1)). Then, as matrices over the vectorized indices,
    `V = R_{sigma^{1/2}} ∘ Phi^* ∘ R_{(Phi sigma)^{-1/2}}`, hence
    `V^* = R_{(Phi sigma)^{-1/2}} ∘ Phi ∘ R_{sigma^{1/2}}` and

    ```text
    V^*(sigma^{1/2}) = (Phi sigma)^{1/2}        (HMPB (4.2))
    V(  (Phi sigma)^{1/2}) = sigma^{1/2}        (HMPB Lemma 4.1)
    Vᴴ V ≤ 1                                     (HMPB Lemma 4.2)
    ```

    LOCAL, moderate. The second uses `Phi^*((Phi sigma)^0) sigma^{1/2} = sigma^{1/2}`, which is HMPB Lemma 3.2 (i)⟹(ii) and holds exactly because
    `Tr Phi(sigma) = Tr sigma`. **Lemma 8 is where trace preservation takes the
    place of invertibility of `Phi(sigma)`**: HMPB Lemma 4.1 makes
    `V (Phi sigma)^{1/2} = sigma^{1/2}` *equivalent* to `Tr Phi(sigma) = Tr sigma`,
    and that identity is what Petz 2003 obtains instead from `T(D_1)` being
    invertible. Trace preservation is consumed at five places in all, namely
    lemmas 1, 5, 8, 12(d) and 18, and once more in *Compression to the
    supports*, item 1; it is not confined to this lemma.
    The third display is HMPB (4.4)–(4.5). With `Z := X (Phi sigma)^{-1/2}`, so
    that `V X = Phi^*(Z) sigma^{1/2}` and
    `Zᴴ Z = (Phi sigma)^{-1/2} Xᴴ X (Phi sigma)^{-1/2}`,

    ```text
    ‖V X‖²  = Tr( sigma^{1/2} Phi^*(Zᴴ) Phi^*(Z) sigma^{1/2} )
           <= Tr( sigma^{1/2} Phi^*(Zᴴ Z) sigma^{1/2} )            (lemma 4)
            = Tr( Phi(sigma) (Phi sigma)^{-1/2} Xᴴ X (Phi sigma)^{-1/2} )
            = Tr( (Phi sigma)^0 Xᴴ X )
           <= Tr( Xᴴ X ) = ‖X‖²,                                   ((Phi sigma)^0 <= 1)
    ```

    the order of the factors being fixed by the definition of `V`.
    Implemented: `contractionMap`, `contraction`, `hsAdjoint_contractionMap`,
    `contraction_mulVec_vec_sqrt`, `conjTranspose_contraction_mulVec_vec_sqrt`,
    `hsInner_contractionMap_le` and `contraction_contractive`.

09. **Operator Jensen for the resolvent family, elementary form.** Let
    `phi_t(x) := -x/(x+t) = -1 + t (x+t)^{-1}` for `t > 0` (HMPB (4.9)). For
    every contraction `V` and positive semidefinite `X`,

    ```text
    phi_t(Vᴴ X V) ≤ Vᴴ phi_t(X) V,   equivalently
    t (Vᴴ X V + t)^{-1} ≤ t Vᴴ (X + t)^{-1} V + (1 - Vᴴ V).
    ```

    LOCAL, moderate, with a self-contained proof; **the general
    Hansen–Pedersen operator Jensen inequality is not imported.** Proof: set
    `D := CFC.sqrt (1 - Vᴴ V)`, which exists because `V` is a contraction, and
    `W := Matrix.fromRows V D`; then `Wᴴ W = Vᴴ V + D² = 1` by
    `Matrix.fromCols_mul_fromRows` and `CFC.sqrt_mul_sqrt_self`, so `W` is an
    isometry. Put `Ẑ := fromBlocks ((X + t)/t) 0 0 1`, positive definite with
    `Ẑ ≥ 1` for `t > 0`, so `Ẑ⁻¹ = fromBlocks (t (X+t)^{-1}) 0 0 1`. By
    `Matrix.fromBlocks_mul_fromRows` and `Matrix.fromCols_mul_fromRows`,

    ```text
    Wᴴ Ẑ  W = (Vᴴ X V + t)/t,        Wᴴ Ẑ⁻¹ W = t Vᴴ (X+t)^{-1} V + (1 - Vᴴ V),
    ```

    the second corner being positive definite because `Wᴴ Ẑ W ≥ Wᴴ W = 1`. The
    claim is then the isometry case `(Wᴴ Ẑ W)^{-1} ≤ Wᴴ Ẑ^{-1} W`, proved from
    `fromBlocks Ẑ^{-1} 1 1 Ẑ ≥ 0` — it is `N Nᴴ` for
    `N := Matrix.fromRows Ẑ^{-1/2} Ẑ^{1/2}`, by the same three lemmas as in
    lemma 3 — conjugating by `fromBlocks W 0 0 W` via
    `Matrix.fromBlocks_multiply` and `Wᴴ W = 1`, then taking the Schur
    complement with `Matrix.PosDef.fromBlocks₂₂` at the corner `Wᴴ Ẑ W`.
    Support: `Matrix.PosDef.fromBlocks₂₂`, `Matrix.fromBlocks_multiply`
    (`Data/Matrix/Block.lean:214`),
    `Matrix.fromBlocks_mul_fromRows` (`Data/Matrix/ColumnRowPartitioned.lean:260`),
    `Matrix.PosSemidef.conjTranspose_mul_mul_same` (all AVAILABLE).
    **Hypothesis that must not be dropped:** `phi_t(0) = 0`.
    For `f(x) = (x+t)^{-1}`, which has `f(0) = 1/t > 0`, the inequality is
    false for a general contraction (take `V = 0`), and Petz 2003 eq. (5) uses
    exactly that form; see *Why not Petz 2003 verbatim*.
    Implemented: `posSemidef_resolvent_jensen`. The proof is by quadratic forms
    and Cauchy–Schwarz, `PosSemidef.norm_form_sq_le` and
    `PosDef.norm_dotProduct_sq_le`, rather than by the block matrix `W` and a
    Schur complement; the two-dimensional Cauchy–Schwarz step is
    `resolvent_scalar`. The load-bearing hypothesis has a formal witness:
    `exists_not_posSemidef_resolvent_jensen_of_no_defect` exhibits `V = 0`,
    `X = 0` where the same inequality without the `1 - Vᴴ V` term fails.

10. **Operator antitonicity of the resolvent.** `0 ≤ X ≤ Y` implies
    `(Y + t)^{-1} ≤ (X + t)^{-1}` for `t > 0`. LOCAL, easy: `P := X + t` and
    `Q := Y + t` are positive definite with `0 < P ≤ Q`, and then
    `P^{1/2} Q^{-1} P^{1/2} = (Q^{-1/2} P^{1/2})ᴴ (Q^{-1/2} P^{1/2}) ≤ 1`
    because `‖Q^{-1/2} P^{1/2}‖² = ‖Q^{-1/2} P Q^{-1/2}‖ ≤ 1`, which is
    `P ≤ Q` conjugated by `Q^{-1/2}`; conjugating back by `P^{-1/2}` gives
    `Q^{-1} ≤ P^{-1}`. Also AVAILABLE as
    `CStarAlgebra.inv_le_inv` (`Analysis/CStarAlgebra/ContinuousFunctionalCalculus/Order.lean:349`)
    under `open scoped MatrixOrder Matrix.Norms.L2Operator`; the local proof
    avoids importing that scope into the main chain.
    Implemented: `posSemidef_inv_sub_inv`, with `posDef_add_smul_one` supplying
    the two positive definite shifts and `posSemidef_resolvent_compare`
    combining it with lemma 9.

11. **`Vᴴ Delta V ≤ Delta'`.** HMPB Lemma 4.2, eq. (4.3). LOCAL, moderate.
    Proof, for arbitrary `X ∈ M_m(C)`, writing `Y := Phi^*(X (Phi sigma)^{-1/2})`:

    ```text
    ⟨X, Vᴴ Delta V X⟩ = Tr( rho · Y · sigma^0 · Yᴴ )        (sigma^{1/2} sigma^{-1} sigma^{1/2} = sigma^0)
                      ≤ Tr( rho · Y · Yᴴ )                   (rho ≥ 0, 1 - sigma^0 ≥ 0)
                      ≤ Tr( rho · Phi^*(X (Phi sigma)^{-1} Xᴴ) )   (lemma 4)
                      = Tr( Phi(rho) X (Phi sigma)^{-1} Xᴴ ) = ⟨X, Delta' X⟩.
    ```

    The `sigma^0` in the first line is precisely where invertibility of
    `sigma` would have been used and is not.
    Implemented: `posSemidef_Delta_sub_conj`, whose `sigma^0` step is
    `sqrt_mul_pinv_mul_sqrt`.

12. **Monotonicity (route (a)).** For `IsChannel Phi` and
    `supp rho ⊆ supp sigma`,
    `S(Phi rho‖Phi sigma) ≤ S(rho‖sigma)`. LOCAL-HEAVY (the largest single
    item on the route, but elementary). Proof, HMPB Theorem 4.3 specialized to
    `f(x) = x log x` with Example 8.3(i):

    a. Scalar identity `x log x = ∫_0^∞ ( x/(1+t) - x/(x+t) ) dt` for `x ≥ 0`.
    LOCAL, real analysis only.
    b. Substituting (a) into lemma 6 termwise and exchanging the finite sum
    with the integral,

    ```text
    S(rho‖sigma) = ∫_0^∞ [ (Tr rho)/(1+t) + S_{phi_t}(rho‖sigma) ] dt,
    S_{phi_t}(rho‖sigma) := ⟨sigma^{1/2}, phi_t(Delta) sigma^{1/2}⟩
                          = - Σ_{a, b ≠ 0} (a b / (a + b t)) Tr(P_a Q_b).
    ```

    **No operator-valued integral is needed**: the integral is taken of the
    single combined integrand

    ```text
    Σ_{a, b ≠ 0} [ a/(1+t) - a b/(a + b t) ] Tr(P_a Q_b)
          =  Σ_{a, b ≠ 0} [ a (a - b) / ((1+t)(a + b t)) ] Tr(P_a Q_b),
    ```

    each term of which is `O(t^{-2})` at infinity and therefore integrable.
    **The two pieces displayed on the first line are each only `O(t^{-1})`
    separately**, so they may not be integrated apart; only their
    combination converges. This is a finite sum of ordinary improper Riemann
    integrals of explicit rational functions, not an operator integral.
    LOCAL, moderate.
    c. `S_{phi_t}(Phi rho‖Phi sigma) ≤ S_{phi_t}(rho‖sigma)` for each `t > 0`
    (HMPB (4.13)–(4.14)):

    ```text
    S_{phi_t}(rho‖sigma) = ⟨V (Phi sigma)^{1/2}, phi_t(Delta) V (Phi sigma)^{1/2}⟩   (lemma 8)
                         = ⟨(Phi sigma)^{1/2}, (Vᴴ phi_t(Delta) V) (Phi sigma)^{1/2}⟩
                         ≥ ⟨(Phi sigma)^{1/2}, phi_t(Vᴴ Delta V) (Phi sigma)^{1/2}⟩  (lemma 9)
                         ≥ ⟨(Phi sigma)^{1/2}, phi_t(Delta') (Phi sigma)^{1/2}⟩      (lemmas 10, 11)
                         = S_{phi_t}(Phi rho‖Phi sigma).
    ```

    d. `Tr rho = Tr Phi(rho)` (lemma 5) kills the `(1+t)^{-1}` terms, so (b)
    and (c) give the inequality. LOCAL.
    Implemented: (a) is `integral_logKernel`, with the antiderivative
    `logPrimitive` and the integrability `integrableOn_logKernel`; (b) is
    `sum_mul_log_eq_integral`, `sum_logKernel_eq` and `relEntropy_eq_integral`;
    (c) is `resolventForm_map_le`; the whole of (d) is `relEntropy_map_le`.
    The integral kernel needs `a ≠ 0 → b ≠ 0` as a hypothesis, since for `a > 0`
    and `b = 0` the integrand is `a/(1+t)`, which is not integrable on `(0, ∞)`.
    On the route that hypothesis is supplied by support inclusion, through
    `overlapWeight_vanishing`, which is why the weighted forms
    `integrableOn_logKernel_term` and `sum_mul_log_eq_integral` take the
    vanishing-weight hypothesis `∀ i j, a i ≠ 0 → b j = 0 → w i j = 0` instead.

13. **Equality forces the whole `phi_t` family.** If
    `S(rho‖sigma) = S(Phi rho‖Phi sigma)` then
    `S_{phi_t}(rho‖sigma) = S_{phi_t}(Phi rho‖Phi sigma)` for **every**
    `t > 0`. LOCAL, moderate. Proof: by 12(b) and 12(d), the difference of the
    two relative entropies is `∫_0^∞ g(t) dt` with
    `g(t) := S_{phi_t}(rho‖sigma) - S_{phi_t}(Phi rho‖Phi sigma) ≥ 0` by 12(c).
    Each `S_{phi_t}` on its own is `O(t^{-1})` with leading coefficient
    `-(Tr rho)/t` and `-(Tr Phi rho)/t` respectively, so `g` is `O(t^{-2})`
    **precisely because those leading terms cancel**, by
    `Tr Phi(rho) = Tr rho` (lemma 5); that cancellation is what makes `g`
    integrable, and it is the same one that discharges 12(d). `g` is a finite
    sum of rational functions, hence continuous on `(0, ∞)`,
    and a nonnegative continuous function with vanishing integral is zero.
    Support: `MeasureTheory.integral_eq_zero_iff_of_nonneg`
    (`MeasureTheory/Integral/Bochner/Basic.lean:735`) plus continuity to
    upgrade the almost-everywhere conclusion. This is HMPB Theorem 5.1
    (iv)⟹(v); the hypothesis `|supp mu_f| ≥ |spec Delta ∪ spec Delta'|` of
    HMPB (5.4) is satisfied outright because Example 8.3(i) identifies
    `mu_f` for `x log x` as Lebesgue measure on `(0, ∞)`, whose support is
    infinite. **No other `f`-divergence is needed**, so Anamnesis never
    defines `S_f` for general operator convex `f`, and HMPB Theorem 8.1 is
    used only through the single explicit integral 12(a).
    Implemented: `resolventSum_eq_of_integral_eq`, whose vanishing-integral step
    is `eq_zero_of_integral_eq_zero`, and `resolventForm_eq_of_relEntropy_eq`.
    The comparison of the two integrals needs the vanishing-weight hypothesis on
    both families, again supplied by support inclusion through
    `overlapWeight_vanishing`, since without it neither integrand is integrable
    and the difference of two divergent integrals carries no information.

14. **Equality of scalars becomes an operator identity.** For each `t > 0`,

    ```text
    Vᴴ (Delta + t)^{-1} sigma^{1/2} = (Delta' + t)^{-1} (Phi sigma)^{1/2}.
    ```

    LOCAL, moderate. Proof: `M_t := Vᴴ phi_t(Delta) V - phi_t(Delta')` is
    positive semidefinite by 12(c)'s two inequalities, and lemma 13 says
    `⟨(Phi sigma)^{1/2}, M_t (Phi sigma)^{1/2}⟩ = 0`; a positive semidefinite
    matrix annihilates any vector on which its quadratic form vanishes, so
    `M_t (Phi sigma)^{1/2} = 0`. Expanding `phi_t = -1 + t(· + t)^{-1}`, the
    two `-1` terms cancel exactly, because
    `Vᴴ V (Phi sigma)^{1/2} = Vᴴ sigma^{1/2} = (Phi sigma)^{1/2}` by lemma 8;
    dividing by `t` leaves the display. Support:
    `Matrix.PosSemidef.dotProduct_mulVec_zero_iff` (AVAILABLE,
    `Analysis/Matrix/Order.lean:138`). **This is the equality case actually
    used.** It is not an equality case of the operator Jensen inequality as a
    theorem about operator convex functions; it is the equality case of a
    scalar quadratic form of a positive semidefinite matrix, which is why no
    Hansen–Pedersen equality analysis appears anywhere.
    Implemented: `resolvent_transfer_of_eq`, with
    `resolvent_transfer_of_relEntropy_eq` the form that takes the equality of
    relative entropies directly.

15. **Finite-spectrum separation.** Let `S` be a finite subset of `[0, ∞)` and
    `(w_x)_{x ∈ S}` a family of vectors in a complex vector space with
    `Σ_{x ∈ S} (x + t)^{-1} w_x = 0` for `|S|` pairwise distinct values
    `t > 0`. Then `w_x = 0` for every `x ∈ S`. LOCAL, easy. Proof: the vectors
    are matrices, so it suffices to argue in one fixed entry, where everything
    is a complex scalar and `Polynomial C` is available. Multiply by
    `Π_{y ∈ S} (y + t)`; the result is the polynomial
    `Σ_x (Π_{y ≠ x} (y + t)) w_x` in `t`, of degree `≤ |S| - 1`, vanishing at
    `|S|` distinct points, hence the zero polynomial; evaluating it at
    `t = -x` leaves `(Π_{y ≠ x} (y - x)) w_x = 0` with a nonzero scalar
    factor. Support: the finite-root count, or, since in the application the
    identity holds for every `t > 0`,
    `Polynomial.eq_zero_of_infinite_isRoot` (`Algebra/Polynomial/Roots.lean:147`).
    This replaces HMPB Lemma 5.2 (a Cauchy-matrix
    invertibility argument) and Petz 2003's Stone–Weierstrass step. **This is
    where finiteness of the spectra does the work: because `Delta` and
    `Delta'` are matrices, their spectra are finite, so the "for all `t`"
    family collapses to finitely many spectral projections and the whole
    functional-calculus transfer is finite linear algebra.**
    Implemented: `eq_zero_of_forall_sum_inv_add_smul`, through
    `Polynomial.eq_zero_of_infinite_isRoot`.

16. **Projection-level transfer.** Let
    `S := spec(Delta) ∪ spec(Delta') ⊂ [0, ∞)`, a finite set, and for `x ∈ S`
    let `E_x := cfc (fun y => if y = x then 1 else 0) Delta` and
    `F_x := cfc (…) Delta'` be the spectral projections, which are `0` when
    `x` is not in the corresponding spectrum. Then

    ```text
    (i)  Vᴴ E_x sigma^{1/2} = F_x (Phi sigma)^{1/2}        for every x ∈ S,
    (ii) V  F_x (Phi sigma)^{1/2} = E_x sigma^{1/2}        for every x ∈ S.
    ```

    LOCAL, moderate. Proof of (i): `(Delta + t)^{-1} = Σ_{x ∈ S} (x+t)^{-1} E_x`
    and likewise for `Delta'`, so lemma 14 and lemma 15 applied to
    `w_x := Vᴴ E_x sigma^{1/2} - F_x (Phi sigma)^{1/2}` give (i). Proof of
    (ii), HMPB's norm argument at the projection level: using
    `F_x² = F_x`, then (i), then `V (Phi sigma)^{1/2} = sigma^{1/2}`
    (lemma 8), then `E_x² = E_x`,

    ```text
    ‖Vᴴ E_x sigma^{1/2}‖² = ‖F_x (Phi sigma)^{1/2}‖² = ⟨F_x (Phi sigma)^{1/2}, (Phi sigma)^{1/2}⟩
                          = ⟨Vᴴ E_x sigma^{1/2}, (Phi sigma)^{1/2}⟩
                          = ⟨E_x sigma^{1/2}, V (Phi sigma)^{1/2}⟩
                          = ⟨E_x sigma^{1/2}, sigma^{1/2}⟩ = ‖E_x sigma^{1/2}‖².
    ```

    With `xi := E_x sigma^{1/2}` and `‖V‖ ≤ 1` this gives
    `‖V Vᴴ xi - xi‖² = ‖V Vᴴ xi‖² - 2‖Vᴴ xi‖² + ‖xi‖² ≤ 0`, so
    `V Vᴴ xi = xi`, and substituting (i) yields (ii). C5's `cfc` machinery
    supplies the projections; the discontinuous indicator is admissible by
    `Matrix.finite_real_spectrum.continuousOn`, exactly as for `supportProj`.
    Implemented: `conjTranspose_contraction_mulVec_deltaProj` for (i) and
    `contraction_mulVec_deltaProj` for (ii), over the spectral set
    `spectralSet` with the projections `deltaProj` and the resolution
    `deltaFun_eq_sum_deltaProj_of_subset`.

17. **The canonical Petz identity, one square root.** Summing (ii) of lemma 16
    against `h(x) := Real.sqrt x` over `x ∈ S`, and using
    `Delta'^{1/2} (Phi sigma)^{1/2} = Phi(rho)^{1/2}` and
    `Delta^{1/2} sigma^{1/2} = rho^{1/2}` (both from lemma 5's support
    inclusions and the Kronecker form of `Delta`), the definition of `V`
    gives

    ```text
    Phi^*( Phi(rho)^{1/2} (Phi sigma)^{-1/2} ) sigma^{1/2} = rho^{1/2},        (17a)
    sigma^0 Phi^*( (Phi sigma)^{-1/2} Phi(rho)^{1/2} ) = sigma^{-1/2} rho^{1/2}. (17b)
    ```

    LOCAL, easy given lemma 16. (17a) is HMPB (5.8) at `z = 1/2`; (17b) is
    (17a) multiplied on the right by `sigma^{-1/2}` and then adjointed, using
    that `Phi^*` is `*`-preserving (lemma 1), that is HMPB Theorem 5.1 (vi) at
    `z = 1/2`. **Exactly one function of the family is used**, namely
    `h = sqrt`, evaluated on the finite set `S`. The complex family
    `h(x) = x^{it}`, HMPB (vi)/(viii) and Petz 2003 (11), is never formed, so
    there is no analytic continuation to `t = -i/2` and no entire-function
    argument.
    Implemented: `hsAdjoint_sqrt_mul_invSqrt_mul_sqrt` for (17a) and
    `supportProj_mul_hsAdjoint_invSqrt_mul_sqrt` for (17b), with
    `deltaFun_sqrt_mulVec_vec_sqrt` the square-root identity
    `Delta^{1/2} sigma^{1/2} = rho^{1/2}` they consume.

18. **Multiplicativity at one element.** Let
    `Psi(Y) := sigma^0 Phi^*(Y) sigma^0` and
    `a := (Phi sigma)^{-1/2} Phi(rho)^{1/2}`. Then
    `Psi(a aᴴ) = Psi(a) Psi(aᴴ)`. LOCAL, moderate. `Psi` is the adjoint of the
    compressed channel `Phi|_{A_1} : A_1 → A_2` and is unital as a map
    `A_2 → A_1` (*Compression to the supports*, item 2), so this lemma is the
    equality case of that map's own Schwarz inequality at one element. Proof:
    `Psi` is a Schwarz map, since
    `Phi^*(YᴴY) ≥ Phi^*(Yᴴ)Phi^*(Y) ≥ Phi^*(Yᴴ) sigma^0 Phi^*(Y)`
    (lemma 4 and `sigma^0 ≤ 1`), compressed by `sigma^0` on both sides; so
    `N := Psi(a aᴴ) - Psi(a)Psi(aᴴ) ≥ 0`. Lemma 17(b) gives
    `Psi(a) = sigma^{-1/2} rho^{1/2}`, using `rho^{1/2} sigma^0 = rho^{1/2}`.
    Then

    ```text
    Tr( sigma^{1/2} N sigma^{1/2} ) = Tr( sigma Phi^*(a aᴴ) ) - Tr( sigma · sigma^{-1/2} rho sigma^{-1/2} )
                                    = Tr( Phi(sigma) (Phi sigma)^{-1/2} Phi(rho) (Phi sigma)^{-1/2} ) - Tr( sigma^0 rho )
                                    = Tr( (Phi sigma)^0 Phi(rho) ) - Tr rho
                                    = Tr Phi(rho) - Tr rho = 0,
    ```

    using lemma 5 twice. A positive semidefinite matrix of zero trace is zero
    (`Matrix.PosSemidef.trace_eq_zero_iff`, AVAILABLE,
    `Analysis/Matrix/PosDef.lean:52`), so `sigma^{1/2} N sigma^{1/2} = 0`;
    both terms of `N` are already compressed by `sigma^0`, so multiplying by
    `sigma^{-1/2}` on both sides gives `N = 0`. **This replaces HMPB's route
    through the multiplicative domain `M_Psi` (their Lemma 3.9 and Corollary
    3.10) and the analytic continuation from `iR` to `z = 1/2`.** Those are
    needed only to reach multiplicativity for a whole one-parameter family;
    the single element `a` suffices, and its Schwarz defect is annihilated by
    the trace identity above.
    Implemented: `compressed_adjoint_multiplicative`, from the compressed
    Schwarz map `psd_compressed_schwarz` and the trace argument
    `compressed_adjoint_eq`.

19. **The Petz map fixed point.** Define the Petz map of `Phi` at `sigma`,
    HMPB (3.2):

    ```text
    Phi^*_sigma(Y) := sigma^{1/2} Phi^*( (Phi sigma)^{-1/2} Y (Phi sigma)^{-1/2} ) sigma^{1/2}.
    ```

    Under the hypotheses of lemma 12 and the equality
    `S(rho‖sigma) = S(Phi rho‖Phi sigma)`,

    ```text
    Phi^*_sigma( Phi(rho) ) = rho,     and unconditionally    Phi^*_sigma( Phi(sigma) ) = sigma.
    ```

    LOCAL, easy given lemma 18. Proof: `a aᴴ = (Phi sigma)^{-1/2} Phi(rho) (Phi sigma)^{-1/2}`,
    so lemma 18 reads
    `sigma^0 Phi^*((Phi sigma)^{-1/2} Phi(rho) (Phi sigma)^{-1/2}) sigma^0 = sigma^{-1/2} rho sigma^{-1/2}`; multiplying by `sigma^{1/2}` on both sides
    gives `Phi^*_sigma(Phi rho) = sigma^0 rho sigma^0 = rho`. The second
    identity is HMPB Lemma 3.2 (i)⟺(v) and needs only trace preservation.
    This is HMPB Theorem 5.1 condition (x), and it is HJPW Theorem 3's eq. (8)
    with `T̂ = Phi^*_sigma`, in the support-qualified form HJPW states.
    Implemented: `petzMap` and `petzMap_apply` for the map,
    `petzMap_apply_eq_of_resolvent` for the equality case, and
    `petzMap_map_self` for the unconditional second identity, whose ingredient
    is `IsChannel.hsAdjoint_supportProj_mul_sqrt`.
    `petzMap_apply_eq_of_relEntropy_eq` is the closing form, taking the equality
    of relative entropies rather than the resolvent family.

#### Specialization to the two supplied marginals

20. **The tensor factorization, order `A — B — C`.** Take
    `Phi := Tr_C : M(ιA × ιB × ιC) → M(ιA × ιB)`, so `Phi^*(Y) = extC Y`
    (C6), `rho := rho_ABC`, `sigma := rho_A ⊗ rho_BC`. Then
    `Phi(sigma) = rho_A ⊗ rho_B`, `Phi(rho) = rho_AB`, and

    ```text
    sigma^{1/2}     = rho_A^{1/2}  ⊗ rho_BC^{1/2},
    (Phi sigma)^{-1/2} = rho_A^{-1/2} ⊗ rho_B^{-1/2},
    Phi^*_sigma  =  (Ad_{rho_A^{1/2}} ⊗ Rhat) ∘ (Ad_{rho_A^{-1/2}} ⊗ Ad_{rho_B^{-1/2}})
                 =  (Ad_{rho_A^{1/2}} ∘ Ad_{rho_A^{-1/2}}) ⊗ (Rhat ∘ Ad_{rho_B^{-1/2}})
                 =  Ad_{P_A} ⊗ R_d^0,
    Rhat(Y)  = tau_BC^{1/2} (Y ⊗ I_C) tau_BC^{1/2},
    R_d^0(X) = tau_BC^{1/2} ( (gamma_B^{-1/2} X gamma_B^{-1/2}) ⊗ I_C ) tau_BC^{1/2},
    ```

    writing `Ad_Z(X) := Z X Zᴴ`, for the datum `d := compare rho`, that is
    `sigma_AB = rho_AB`, `tau_BC = rho_BC`, `gamma_B = rho_B`. Hence
    `Phi^*_sigma(Phi rho) = (id_A ⊗ R_d^0)(rho_AB) = Theta_d Theta_dᴴ = r_d`.
    LOCAL, moderate. Four ingredients, each exact and none asymptotic:
    pseudo-inverse square roots of a Kronecker product factor,
    `(X ⊗ₖ Y)^{-1/2} = X^{-1/2} ⊗ₖ Y^{-1/2}` (LOCAL, from C5 and
    `Matrix.mul_kronecker_mul`); conjugation by a Kronecker product splits as a
    tensor product of conjugations (LOCAL, `Matrix.mul_kronecker_mul` twice);
    `Phi^*(Y) = extC Y` intertwines the `BC`-leg with `Y ↦ Y ⊗ I_C` under the
    C2 associator; and the composite `A`-leg
    `Ad_{rho_A^{1/2}} ∘ Ad_{rho_A^{-1/2}} = Ad_{P_A}` acts as the identity on
    `rho_AB` because `supp rho_AB ⊆ supp rho_A ⊗ I_B` (the same support lemma
    as route (b) step 2, and the same family as the C5 marginal containment).
    **The `A`-leg is the one place a singular `rho_A` could be papered over**:
    it must be discharged by that containment, never by cancelling
    `rho_A^{1/2} rho_A^{-1/2}` to `I`.
    **This is the step that makes the recovery canonical**: the channel is
    `R_d`, built from `rho`'s own marginals `rho_B` and `rho_BC`, not merely
    some map with the recovery property. It is HJPW eq. (10) and PROPOSAL
    section 6's `R_d^0` verbatim.
    Implemented: `petzMap_traceC_apply_marginalAB`, which states the conclusion
    directly as `(recover (compare rho)).val` rather than through an intermediate
    tensor factorization of `Phi^*_sigma`. Its ingredients are
    `hsAdjoint_traceCₗ_apply`, `invSqrt_eq_kronecker`, `sqrt_kronecker`, the
    commutation lemmas `kronecker_mul_extC_kronecker` and
    `extC_kronecker_mul_kronecker`, and the `A`-leg cancellation
    `extC_supportProj_containment`.

21. **Canonical recovery.** If `I_rho(A:C | B) = 0` then, chaining route (b)
    steps 3–4 (which turn `I_rho(A:C | B) = 0` into equality in monotonicity
    under `Tr_C` at `(rho_ABC, rho_A ⊗ rho_BC)`), lemma 19 and lemma 20,

    ```text
    rho_ABC = (id_A ⊗ R_d^0)(rho_AB) = (id_A ⊗ R_d)(rho_AB) = r_d,   d = compare rho,
    ```

    the middle equality by PROPOSAL section 6's extension law, whose
    hypothesis `X = P_B X P_B` holds for `rho_AB` by the C5 containment. In
    particular `Markov rho` holds, witnessed by the specific CPTP `R_d`.
    LOCAL given 19 and 20. This is HJPW eq. (11).
    Implemented: `recover_compare_of_cmi_eq_zero` for the state identity and
    `markov_of_cmi_eq_zero` for operational Markovness, the latter through
    `markov_recover_of_marginalAB` and `recover_eq_channel_apply`.

22. **The mirrored order `C — B — A`.** Apply lemmas 12–19 with
    `Phi' := Tr_A`, `rho := rho_ABC`, `sigma' := rho_AB ⊗ rho_C`, followed by
    the `A ↔ C` mirror of lemma 20, whose recovered channel is
    `R'_d(X) = sigma_AB^{1/2} ( I_A ⊗ (gamma_B^{-1/2} X gamma_B^{-1/2}) ) sigma_AB^{1/2}`
    acting on the `BC` marginal. The equality
    hypothesis is supplied by route (b) steps 3'–4', which express the same
    number `I_rho(A:C | B)` as the monotonicity gap of `Tr_A` at
    `(rho_ABC, rho_AB ⊗ rho_C)`; the `C`-leg cancels to `P_C` exactly as the
    `A`-leg did in lemma 20, and

    ```text
    rho_ABC = sigma_AB^{1/2} gamma_B^{-1/2} tau_BC gamma_B^{-1/2} sigma_AB^{1/2} = Theta_dᴴ Theta_d.
    ```

    LOCAL given 12–20; no new heavy lemma. Together with lemma 21,
    `Theta_d Theta_dᴴ = rho_ABC = Theta_dᴴ Theta_d`, so `IsStarNormal (Theta d)`.
    Implemented: `petzMap_traceA_apply_marginalBC` for the mirrored
    specialization, `conjTranspose_mul_Theta_compare_of_cmi_eq_zero` for the
    state identity, and `isStarNormal_Theta_compare_of_cmi_eq_zero` for the
    conclusion. The mirrored `C`-leg cancellation is
    `extA_supportProj_containment`.

#### What the chain yields, and why it is not circular

The three consequences below all take **`Markov rho`, the operational
definition of PROPOSAL section 5, as their input**, and pass through route (b)
before touching route (c). None of them assumes the criterion, assumes that
`r_d` is a completion, or uses the conditional law of PROPOSAL section 6.

- *Criterion, forward.* `Markov rho` ⟹ `I_rho(A:C | B) = 0` (route (b))
  ⟹ `rho = Theta_d Theta_dᴴ` and `rho = Theta_dᴴ Theta_d` (lemmas 21 and 22
  at `d = compare rho`) ⟹ `IsStarNormal (Theta_d)`. No direct-sum structure
  theorem, no Koashi–Imoto, no HJPW Theorem 6.
- *Markov-fiber uniqueness.* `r_d = Theta_d Theta_dᴴ` is a function of `d`
  alone. Any Markov `rho` with `compare rho = d` satisfies `rho = r_d` by
  lemma 21. Hence at most one Markov completion of `d` exists, for every `d`,
  whether or not one exists. `Subsingleton (MarkovCompletion d)` is a
  corollary, not a separate theorem.
- *Conditional law, the direction no source proves.* Assume
  `Tr_C(r_d) = sigma_AB`. Since `Tr_A(r_d) = tau_BC` holds unconditionally
  (Singular supports statement 6), `r_d` is a completion of `d` and
  `compare (r_d) = d`. Since `r_d = (id_A ⊗ R_d)(sigma_AB) = (id_A ⊗ R_d)(Tr_C r_d)` with `R_d` CPTP, `Markov (r_d)` holds
  operationally. Applying the forward bullet to `rho := r_d` gives
  `IsStarNormal (Theta_d)`. The converse direction is DGMM eq. (22) and stays
  LOCAL. So the biconditional
  `Tr_C(r_d) = sigma_AB ↔ Theta_d Theta_dᴴ = Theta_dᴴ Theta_d` is proved,
  and the partial-trace identity
  `Tr_C(Theta_d Theta_dᴴ - Theta_dᴴ Theta_d) = 0` is used only as a
  restatement of the hypothesis, never as if it implied normality for a
  general operator. For an unconstrained operator it does not.

#### Where faithfulness is used in the sources, and what replaces it

Every invertibility hypothesis in the literature enters at one of the places
tabulated below, and the route above meets each one with an exact statement.
**No step is a limit of faithful states, a continuity argument in the state, or
a density claim.** The recovered operator is produced by an equation between
matrices, not by a limit of such equations.

| Where a source needs faithfulness | What is used instead |
| --- | --- |
| Petz 2003 §3 defines `Delta a = D_2 a D_1^{-1}` with `D_1` invertible | `Delta := L_rho R_sigma^{-1}` with the pseudo-inverse; as a matrix `rho ⊗ₖ (sigma^{-1})ᵀ`, positive semidefinite with no invertibility (Representation, above). Invariantly this is Petz's `Delta` on the compression `A_1`, where `sigma` **is** invertible: *Compression to the supports*, items 3 and 5 |
| Petz 2003 §3 also assumes `D_2` invertible, because it writes the entropy through `log Delta` | HMPB's pairing uses `f(x) = x log x` with `f(0) = 0`, so `ker Delta` contributes nothing and `rho` may be singular inside `supp sigma`: *Compression to the supports*, items 4 and 5 |
| Petz 2003 eq. (3) needs `T(D_1)^{1/2}` invertible for `V` to be defined on all of `B(K)` | HMPB (4.1) defines `V(X) := Phi^*(X (Phi sigma)^{-1/2}) sigma^{1/2}` on all of `M_m(C)` with the pseudo-inverse; `V (Phi sigma)^{1/2} = sigma^{1/2}` is then equivalent to `Tr Phi(sigma) = Tr sigma`, HMPB Lemma 4.1, and that is the hypothesis actually available (lemma 8) |
| Petz 2003 eq. (5) uses `(y+t)^{-1}`, whose operator Jensen inequality for a contraction needs `V` isometric | `phi_t(x) = -x/(x+t)` with `phi_t(0) = 0`, for which the contraction form is true and elementary (lemma 9); the `-1` terms cancel exactly against `Vᴴ V (Phi sigma)^{1/2} = (Phi sigma)^{1/2}` in lemma 14 |
| Petz 2003 Lemma 1, in its section 4, passes from `t ∈ R` to `t = -i/2` by analytic continuation | The `x^{it}` family is never formed. Lemma 16 gives the transfer for every function on the finite set `S`, and lemma 17 uses the single real function `sqrt` (HMPB Theorem 5.1's `z = 1/2` instance, reached without its `z ∈ C` step) |
| DGMM eq. (21) uses `rho_B^{-1/2} rho_B rho_B^{-1/2} = I`; DGM assumes `rho_ABC` invertible "as invertible density operators are dense" | `gamma_B^{-1/2} gamma_B gamma_B^{-1/2} = P_B` (Singular supports statement 2) and the marginal support containments (statement 3); the `A`-leg and `C`-leg cancellations of lemmas 20 and 22 produce `P_A` and `P_C`, which act as identities on `rho_AB` and `rho_BC` by those containments |
| HMPB Theorem 4.3 uses `B_eps := B + eps A` and a limit `eps ↘ 0` | Only in the branch `supp A ⊄ supp B`. Under `supp rho ⊆ supp sigma`, HMPB's first proof paragraph applies directly and no limit is taken; that hypothesis is discharged for the six pairs listed under *Supporting obligations* |

Two further support facts are internal to the chain and are stated so that
the equality hypothesis and the recovered operator both survive:

- The hypothesis survives because it is an equation between two finite real
  numbers. Both `S(rho‖sigma)` and `S(Phi rho‖Phi sigma)` are finite: the
  first by `supp rho ⊆ supp sigma` and lemma 7, the second by lemma 5, which
  propagates the support inclusion through `Phi`. No infinite value is
  compared with another, which is what PROPOSAL section 3 forbids.
- The recovered operator survives because `Phi^*_sigma(Y)` is
  `sigma^{1/2}(…)sigma^{1/2}`, so `supp Phi^*_sigma(Y) ⊆ supp sigma` for every
  `Y`, matching `supp rho ⊆ supp sigma` on the nose. The conclusion
  `Phi^*_sigma(Phi rho) = sigma^0 rho sigma^0 = rho` of lemma 19 is exactly
  where that compression is discharged.

#### Why not Petz 2003 verbatim

Petz 2003 sections 2–3 is the same argument and is the right orientation
source. Its invertibility hypotheses on `D_1` and `T(D_1)` are not the
obstacle: they hold verbatim on the compression `A_1`, `A_2`, and its extra
hypothesis on `D_2` is removed by HMPB's choice of pairing, as tabulated
above. Two of its steps still cannot be transcribed:

1. Its eq. (5) applies the operator Jensen inequality to `y ↦ (y+t)^{-1}`,
   which has a strictly positive value at `0`, for a map `V` that is only a
   contraction. That inequality is false for a general contraction. HMPB's
   `phi_t` fixes it, and the fix is not cosmetic: the `-1` term is what makes
   lemma 14 close.
2. Its passage from eq. (10) to the Petz map uses `f(x) = x^{it}` plus
   analytic continuation to `t = -i/2` (explicitly, in the proof of its
   Lemma 1). Lemma 16 of the chain above supplies the same transfer for every
   function on a finite set, so `sqrt` can be substituted directly. Since the
   spectra of `Delta` and `Delta'` are finite, "for all continuous `f`" and
   "for all `f`" are the same statement, and the analytic step is eliminated
   rather than formalized.

Petz 2003's Theorem 2 conditions (1) and (2) are therefore not on the route;
neither is DGMM Lemma 1's differentiated form
`log rho_ABC - log rho_AB = log rho_BC - log rho_B`.

**Koashi–Imoto and HJPW Theorem 6 remain off the critical path**, now for a
stronger reason than before: the forward direction of the criterion is the
two-orders corollary above, and the two orders are two instances of one
theorem rather than two separate developments. DGM's Remark after eq. (3)
observes the same coincidence of the two Petz maps but justifies it only by
"uniqueness, since the von Neumann entropy is operator-concave", which is not
an argument; lemmas 21 and 22 are.

### Supporting obligations inside the route

- **Relative entropy on pairs with support inclusion.** Define `S(rho‖sigma)`
  only where `supp rho ⊆ supp sigma`, as `Tr rho (log rho - log sigma)` with
  `log` the C5 `cfc` of `Real.log` (so `log 0 = 0` and the trace is a finite
  real). No `EReal` or `ℝ≥0∞` value is needed anywhere on the route, because
  every pair used carries the inclusion. Route (c) lemma 7 supplies the second
  representation `⟨sigma^{1/2}, f(Delta) sigma^{1/2}⟩`, and both are needed:
  the first is what route (b) computes with, the second is what routes (a)
  and (c) decompose into the `phi_t` family. Finiteness must be proved for the six pairs actually used:
  `(rho_ABC, rho_A ⊗ rho_BC)`, `(rho_AB, rho_A ⊗ rho_B)`,
  `(rho_ABC, rho_AB ⊗ rho_C)`, `(rho_BC, rho_B ⊗ rho_C)`, and their images
  under the relevant channel, `(rho_AB, rho_A ⊗ rho_B)` again and
  `(Lambda rho_AB, Lambda (rho_A ⊗ rho_B))` for route (b) step 6. The first
  four reduce to the single lemma `supp rho ⊆ supp (Tr_2 rho) ⊗ H_2` applied
  and intersected; the images are route (c) lemma 5. The bridge is routed
  through relative entropy, finite-valued, on stated supports.
- **The integral interface carries the support hypothesis explicitly.** Two
  places need it. `integrableOn_logKernel` and `integral_logKernel` take
  `a ≠ 0 → b ≠ 0`: for `a > 0` and `b = 0` the kernel is `a/(1+t)`, which is not
  integrable on `(0, ∞)`, so the identity of 12(a) is false there. The weighted
  forms take the equivalent hypothesis on the weights,
  `∀ i j, a i ≠ 0 → b j = 0 → w i j = 0`, which is exactly
  `overlapWeight_vanishing` under `SuppLE rho sigma`. The same hypothesis is
  needed a second time by `resolventSum_eq_of_integral_eq` of lemma 13, for both
  families at once, since the comparison of the two integrals is meaningless
  unless both converge. Support inclusion supplies it in every application.
- **The Hilbert–Schmidt representation layer.** The isometry
  `M_n(C) ≃ EuclideanSpace C (n × n)`, the identities `L_X = X ⊗ₖ 1`,
  `R_Y = 1 ⊗ₖ Yᵀ`, adjoint = conjugate transpose, and the transfer matrix of a
  linear map between two such spaces. LOCAL, mechanical, and it is what lets
  every positivity statement of route (c) be an ordinary
  `Matrix.PosSemidef` statement. At the pinned revision mathlib has no
  Hilbert–Schmidt inner product instance on `Matrix n n C`
  (`Matrix.toMatrixInnerProductSpace`, `Analysis/Matrix/Order.lean:336`, is
  the inner product induced by a chosen positive semidefinite matrix, not the
  trace pairing), so the vectorized index `n × n` is the representation of
  record.
- **Adjoints of channels.** `Phi^*` as a linear map, its unitality from trace
  preservation, its complete positivity from `Phi`'s (route (c) lemma 2), and
  the Kadison–Schwarz inequality (lemma 3). LOCAL. Monotonicity under an
  arbitrary CPTP map is obtained from the adjoint's Schwarz inequality alone,
  so no Kraus decomposition, Choi matrix, Stinespring dilation or twirling
  identity is required for it. Also needed at the ampliation:
  `(id_A ⊗ R)^* = id_A ⊗ R^*` and complete positivity of an ampliation, both
  LOCAL and mechanical from C7.
- **The support compression.** The corner algebras `sigma^0 M_n(C) sigma^0`
  and `(Phi sigma)^0 M_m(C) (Phi sigma)^0`, the restriction of `Phi` between
  them, its trace preservation there, and the identification of its adjoint
  with `Psi(Y) = sigma^0 Phi^*(Y) sigma^0`. LOCAL, easy; stated in full under
  route (c), *Compression to the supports*. This is the invariant content of
  every pseudo-inverse on the route, and it is where the sources' invertibility
  hypotheses become true statements rather than approximations. It is stated
  and used mathematically; it is not built as a Lean type, per the
  formalization decision recorded there.
- **Complete positivity of `R_d^0`.** Factor it as
  `X ↦ gamma_B^{-1/2} X gamma_B^{-1/2}`, then `Y ↦ Y ⊗ I_C` (a unital
  injective star algebra homomorphism, completely positive by
  `NonUnitalStarAlgHomClass.instCompletelyPositiveMapClass`), then
  `Z ↦ tau_BC^{1/2} Z tau_BC^{1/2}`, with
  `Matrix.PosSemidef.conjTranspose_mul_mul_same` underneath the two
  conjugations. No Kraus or Stinespring machinery.
- **Trace on the support and the full-channel extension.**
  `Tr(R_d^0 X) = Tr(gamma_B · gamma_B^{-1/2} X gamma_B^{-1/2}) = Tr(P_B X)`,
  and `R_d(X) = R_d^0(X) + Tr((I_B - P_B) X) tau_BC` is CPTP.
- **The two-orders bookkeeping.** Route (b) steps 3'–4', the mirrored support
  containments, and the `C`-leg cancellation of route (c) lemma 22. LOCAL,
  and each is the `A ↔ C` image of a lemma already required.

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
- HMPB is the other exception, and the one the route follows: Theorem 4.3 and
  Theorem 5.1 assume no invertibility at all. Where their proofs need it, they
  compress to the supports instead, which route (c) states as
  [Compression to the supports](#compression-to-the-supports). Their one limit,
  `B_eps := B + eps A` with `eps ↘ 0` in Theorem 4.3, occurs only in the branch
  `supp A ⊄ supp B`, which the hypothesis `supp rho ⊆ supp sigma` excludes.

PROPOSAL section 3 rules out density of faithful states alone as a proof.
The inverse-square-root factor is singular at the boundary; that fact alone
does not establish discontinuity of its product with the constrained
marginals. Any limiting argument must prove convergence of the actual
expressions and preservation of the hypotheses needed for equality. The
statements below remain exact obligations, including at singular states, and
the chosen route takes no limit at any step: the table under route (c),
[Where faithfulness is used in the sources, and what replaces
it](#where-faithfulness-is-used-in-the-sources-and-what-replaces-it), meets
each invertibility hypothesis above with an exact statement.

### Statements Anamnesis proves instead of inheriting

01. `gamma_B^{-1/2}` is `invSqrt` of C5, the generic `cfc` of
    `λ ↦ if 0 < λ then (Real.sqrt λ)⁻¹ else 0`, not `gamma_B⁻¹` composed with a
    square root; `P_B` is `supportProj` of C5. Continuity is discharged by
    `Matrix.finite_real_spectrum.continuousOn`, and explicit entries are reached
    through `Matrix.IsHermitian.cfc_eq`.
02. `gamma_B^{-1/2} gamma_B gamma_B^{-1/2} = P_B`, together with
    `P_B gamma_B = gamma_B`, `P_B gamma_B^{-1/2} = gamma_B^{-1/2}`, and `P_B`
    idempotent and self-adjoint. These are the C5 lemmas
    `invSqrt_mul_self_mul_invSqrt`, `supportProj_mul_self_eq`,
    `supportProj_isIdempotent`, and `supportProj_isHermitian`.
03. Support containments forced by the two marginal equations,
    `sigma_AB = (I_A ⊗ P_B) sigma_AB (I_A ⊗ P_B)` and
    `tau_BC = (P_B ⊗ I_C) tau_BC (P_B ⊗ I_C)`, together with the square-root
    versions `sigma_AB^{1/2} = (I_A ⊗ P_B) sigma_AB^{1/2} (I_A ⊗ P_B)` and
    `tau_BC^{1/2} = (P_B ⊗ I_C) tau_BC^{1/2} (P_B ⊗ I_C)`. The containments are
    the last C5 lemma; the square-root versions follow because `CFC.sqrt` of a
    matrix supported in a subspace is supported in that subspace.
04. `Tr(R_d^0 X) = Tr(P_B X)` for all `X`, with the consequence that `R_d^0` is
    trace preserving exactly on `{X | Tr(P_B X) = Tr X}`, in particular on
    `P_B X P_B`.
05. `R_d` as displayed in PROPOSAL section 6 is completely positive and trace
    preserving on the full algebra, `R_d(X) = R_d^0(X)` whenever `X = P_B X P_B`,
    `R_d(gamma_B) = tau_BC`, and
    `(id_A ⊗ R_d)(sigma_AB) = (id_A ⊗ R_d^0)(sigma_AB) = r_d`. Statement 3 is what
    makes the last equality hold, since `sigma_AB` is supported under `I_A ⊗ P_B`.
06. `Tr_A(r_d) = tau_BC` unconditionally. Replacing DGMM eq (21):
    `Tr_A(r_d) = tau_BC^{1/2} (P_B ⊗ I_C) tau_BC^{1/2} = tau_BC` by statement 3,
    not by `rho_B^{-1/2} rho_B rho_B^{-1/2} = I`.
07. `Tr_C(Theta_d* Theta_d) = sigma_AB` unconditionally, by the mirror of
    statement 6, and therefore
    `Tr_C(r_d) = sigma_AB ↔ Tr_C(Theta_d Theta_d* - Theta_d* Theta_d) = 0`. The
    biconditional PROPOSAL section 6 requires is closed by the two-orders argument
    in route (c), not by DGMM eq (22), which gives only one direction.
08. Petz's equality theorem in the non-faithful case pins the recovery map only
    on `supp(Phi sigma)`, so its extension off that support is a choice of
    Anamnesis's, and the uniqueness claim is about the recovered state, not
    about the channel. PROPOSAL section 6 already says this; it is also what
    HJPW Theorem 3 literally says, what HMPB eq. (3.2) and Theorem 5.1 (x)
    formalize with pseudo-inverses, and what DGMM and DGM both elide.
09. `(X ⊗ₖ Y)^{-1/2} = X^{-1/2} ⊗ₖ Y^{-1/2}` and
    `(X ⊗ₖ Y)^0 = X^0 ⊗ₖ Y^0` for positive semidefinite `X`, `Y`, with the
    pseudo-inverse and support projection of C5. Needed by route (c) lemma 20
    to split `(rho_A ⊗ rho_B)^{-1/2}`; DGMM and DGM never state it because
    under invertibility it is the ordinary inverse of a Kronecker product.
    Implemented as `invSqrt_kronecker` and `supportProj_kronecker`, with the
    reindexing partners `invSqrt_submatrix_equiv` and
    `supportProj_submatrix_equiv`; `invSqrt_eq_kronecker` is the form that takes
    the product presentation as a hypothesis, which is how the two reference
    states of lemmas 20 and 22 are split.
10. `supp rho ⊆ supp sigma → supp Phi(rho) ⊆ supp Phi(sigma)` for a positive
    `Phi`, and `Tr Phi(rho) = Tr rho` for a trace-preserving `Phi`. Route (c)
    lemma 5; HMPB Lemma 3.1 and Lemma 3.2(iv). These are what keep both sides
    of the equality hypothesis finite, so that no equation between infinite
    values is ever compared.
    Implemented as `SuppLE.map` and `IsChannel.tp`. Support inclusion is
    `SuppLE`, kernel inclusion, with `suppLE_iff_mul_supportProj` the algebraic
    form and `SuppLE.supportProj_le` the Loewner form.
11. `Phi^*((Phi sigma)^0) sigma^{1/2} = sigma^{1/2}`, equivalent to
    `Tr Phi(sigma) = Tr sigma` for a positive trace-non-increasing `Phi`
    (HMPB Lemma 3.2 (i)⟺(ii), Lemma 4.1). This identity is what replaces
    invertibility of `Phi(sigma)` in Petz 2003 eq. (3). It is not the only use
    of trace preservation on the route: statement 10 above and route (c)
    lemmas 1, 12(d) and 18 use it too.
    Implemented as `IsChannel.hsAdjoint_supportProj_mul_sqrt`, from the generic
    `mul_sqrt_eq_self_of_trace`.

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

Implemented in `Anamnesis/Comparison.lean`; `completion_equiv` is the implemented
name of the fiber identification, and `compare_eq_lift` is the implemented form
of the `Function.Pullback.lift` identity, holding by `rfl`.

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
def completion_equiv (d : Datum ιA ιB ιC) :
    Completion d ≃
      {ρ : Density (ιA × ιB × ιC) //
        marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau}

/-- `compare` is the Amalgam comparison map of the commuting square of marginalizations,
so its fibers are exactly `Function.Pullback.lift`'s fibers. -/
theorem compare_eq_lift :
    (compare : Density (ιA × ιB × ιC) → Datum ιA ιB ιC) =
      Function.Pullback.lift marginalAB marginalBC marginalB_eq
```

`Datum.sigma`, `Datum.tau`, and `Datum.overlap` below are readable aliases for
the pullback's `fst`, `snd`, and `comm`. There is one datum carrier; the closing
fiber identification reuses Amalgam's `fiberLiftEquiv`.

### Markov states and the recovery property (N3)

Implemented in `Anamnesis/Markov.lean`. `Markov` carries the signature displayed.
`markov_marginal_law` is implemented with the channel hypothesis dropped: the law
is naturality of `traceLeft` along an ampliation and holds for every linear `R`
satisfying the reconstruction equation, so only `h` is taken.
`markov_recover_of_marginalAB` is the companion, exhibiting `recover d` as a
Markov state from the conditional `AB` marginal law, with `petzChannel d` as the
witness.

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

Implemented as displayed. `vonNeumannEntropy`, `matLog`, `relEntropy`, `cmi` and
the eigenvalue bounds are in `Anamnesis/Entropy.lean`; `cmi_nonneg` and
`markov_iff_cmi_eq_zero` are in `Anamnesis/Bridge.lean`.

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

The N2 signatures below are implemented in `Anamnesis/Recovery.lean` as displayed,
with the ambient `[Nonempty]` instances unused throughout. `petzCandidate_gamma`
is the calibration of the support formula, alongside `petzChannel_gamma`, and
`ampliate_petzCandidate_sigma` and `ampliate_petzChannel_sigma` are the two halves
that `recover_eq_channel_apply` conjoins. `petzCandidate_isCompletelyPositive` and
`trace_petzCandidate` supply the complete positivity and the
`Tr (R_d^0 X) = Tr (P_B X)` identity that the channel proof consumes. The
`IsStarNormal` test is mathlib's, `Commute (star (Theta d)) (Theta d)`, which for
a matrix is `(Theta d)ᴴ * Theta d = Theta d * (Theta d)ᴴ`; it needs no local
definition, and the N3 theorems that consume it are implemented in
`Anamnesis/Completion.lean`.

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

Implemented in `Anamnesis/Recovery.lean` and `Anamnesis/Support.lean`.
`marginalBC_recover` is the implemented name of `traceA_recover`, and
`traceA_Theta_mul_conjTranspose` is its underlying matrix equation. The two
containment signatures carry explicit annotations on the identity factors,
`(1 : Matrix ιA ιA ℂ) ⊗ₖ supportProj (gammaIsHermitian d)` and
`supportProj (gammaIsHermitian d) ⊗ₖ (1 : Matrix ιC ιC ℂ)`, and are instances of
`supportProj_containment_left` and `supportProj_containment_right`, which are
proved for an arbitrary positive semidefinite matrix on a binary product index
whose partial trace is a given Hermitian matrix. The square-root versions are
`sqrt_sigma_support` and `sqrt_tau_support`, from the same generic
`sqrt_containment_left` and `sqrt_containment_right`, and the mirrored law
`traceC_conjTranspose_mul_Theta` of statement 7 under
[Singular supports](#singular-supports) is proved alongside them.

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

Implemented in `Anamnesis/Completion.lean`. Three names differ from the block
below. The conditional law is `marginalAB_recover_iff_isStarNormal`; the
existence criterion is `markovCompletion_nonempty_iff_isStarNormal`, with
`nonempty_unique_markovCompletion_iff` the unique-existence form and
`exists_markov_completion_iff` the pointwise form PROPOSAL section 5 displays;
and `markovCompletion_subsingleton` is an instance rather than a plain theorem.
`markovCompletion_val_eq_recover` is the underlying uniqueness statement, that
every Markov completion has `recover d` as its joint state.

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

Implemented in `Anamnesis/Completion.lean` as displayed, with `cmi_recover` the
vanishing conditional mutual information of the reconstruction that the gap
rests on.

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

The N1 signatures below are implemented in `Anamnesis/Classical.lean`, and
`diagonalEmbed` in `Anamnesis/Diagonal.lean`. `Dist.marginLeft` sums out the left
factor, matching `traceLeft` under C3, so the common `B` marginal of a datum is
`d.pAB.marginLeft = d.pBC.marginRight`.

The four N4 signatures at the end of the block are implemented in
`Anamnesis/Diagonal/Recovery.lean`, at arbitrary finite index types, with three
names differing from the plan: `recover_diagonalDatum` for `recover_diagonal`,
`condIndep_iff_markov_diagonalEmbed` for `condIndep_iff_markov_diagonal`, and
`isStarNormal_Theta_diagonalDatum` for `isStarNormal_theta_diagonal`. The scalar
entropy calibration `vonNeumannEntropy_diagonalEmbed`, listed in the
source-to-obligation map rather than in the original block, is stated below with
the others. The module also exports `gamma_diagonalDatum` and
`Theta_diagonalDatum`, which compute the overlap state and the recovery operator
of an embedded datum as diagonal matrices, and three consequences:
`markov_diagonalEmbed_glue`, `recover_compare_diagonalEmbed`, and
`cmi_diagonalEmbed_eq_zero_iff`.

```lean
/-- Conditional-independent gluing on the pullback datum, with the zero-mass branch
explicit. -/
def glue (d : ClassicalDatum ιA ιB ιC) : Dist (ιA × ιB × ιC)

theorem glue_apply (d : ClassicalDatum ιA ιB ιC) (a b c) :
    (glue d).val (a, b, c)
      = if 0 < d.pAB.marginLeft.val b then
          d.pAB.val (a, b) * d.pBC.val (b, c) / d.pAB.marginLeft.val b
        else 0

theorem glue_marginAB (d : ClassicalDatum ιA ιB ιC) : (glue d).marginAB = d.pAB
theorem glue_marginBC (d : ClassicalDatum ιA ιB ιC) : (glue d).marginBC = d.pBC

/-- Conditional independence, stated through the actual marginals of `p`. -/
def CondIndep (p : Dist (ιA × ιB × ιC)) : Prop :=
  ∀ a b c, p.val (a, b, c) * p.marginB.val b
    = p.marginAB.val (a, b) * p.marginBC.val (b, c)

theorem glue_condIndep (d : ClassicalDatum ιA ιB ιC) : CondIndep (glue d)

/-- Uniqueness among conditionally independent completions, including zero mass. -/
theorem condIndep_unique {p : Dist (ιA × ιB × ιC)} (hp : CondIndep p)
    (d : ClassicalDatum ιA ιB ιC) (h₁ : p.marginAB = d.pAB) (h₂ : p.marginBC = d.pBC) :
    p = glue d

/-- The classical comparison is surjective. Injectivity is a separate question. -/
theorem classical_compare_surjective :
    Function.Surjective (classicalCompare (ιA := ιA) (ιB := ιB) (ιC := ιC))

/-- One fixed product basis for all diagonal embeddings. -/
def diagonalEmbed (p : Dist ι) : Density ι

/-- The quantum reconstruction specializes to the classical formula, including the
zero-mass branch. Implemented as `recover_diagonalDatum`. -/
theorem recover_diagonal (d : ClassicalDatum ιA ιB ιC) :
    recover (diagonalDatum d) = diagonalEmbed (glue d)

/-- Classical conditional independence is operational Markovness of the embedding.
Implemented as `condIndep_iff_markov_diagonalEmbed`. -/
theorem condIndep_iff_markov_diagonal (p : Dist (ιA × ιB × ιC)) :
    CondIndep p ↔ Markov (diagonalEmbed p)

/-- Diagonal data always pass the algebraic test. Implemented as
`isStarNormal_Theta_diagonalDatum`. -/
theorem isStarNormal_theta_diagonal (d : ClassicalDatum ιA ιB ιC) :
    IsStarNormal (Theta (diagonalDatum d))

/-- The spectral entropy of a diagonal state is finite Shannon entropy, zeros included.
Implemented as `vonNeumannEntropy_diagonalEmbed`. -/
theorem vonNeumannEntropy_diagonalEmbed (p : Dist ι) :
    vonNeumannEntropy (diagonalEmbed p) = ∑ i, Real.negMulLog (p.val i)
```

### Transport (N4)

Implemented in `Anamnesis/Transport/Unitary.lean` and
`Anamnesis/Transport/Reindex.lean`; C10 tabulates the full pair of interfaces.
Two names differ from the block below, both because the implemented statement is
a biconditional and the name says so: `isStarNormal_Theta_conjDatum_iff` for
`isStarNormal_theta_conjDatum` and `markov_conjLocal_iff` for
`markov_conjLocal`. The relabelling half is stated for a joint relabelling
`reindexLocal eA eB eC`, built from `reindexDensity` on a single index and
`localEquiv`, so the implemented comparison square is `compare_reindexLocal`
rather than the `compare_reindex` written below. Neither module assumes
`Nonempty` on any index.

```lean
/-- Local unitary conjugation on the tripartite space. -/
def conjLocal (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (ρ : Density (ιA × ιB × ιC)) :
    Density (ιA × ιB × ιC)

/-- Local unitary conjugation of a datum, as `Function.Pullback.congr`. -/
def conjDatum (U : Matrix.unitaryGroup ιA ℂ) (V : Matrix.unitaryGroup ιB ℂ)
    (W : Matrix.unitaryGroup ιC ℂ) (d : Datum ιA ιB ιC) : Datum ιA ιB ιC

theorem compare_conjLocal (U V W) (ρ) :
    compare (conjLocal U V W ρ) = conjDatum U V W (compare ρ)

theorem Theta_conjDatum (U V W) (d : Datum ιA ιB ιC) :
    Theta (conjDatum U V W d)
      = (localUnitary U V W : Matrix _ _ ℂ) * Theta d * star (localUnitary U V W)

/-- Implemented as `isStarNormal_Theta_conjDatum_iff`. -/
theorem isStarNormal_theta_conjDatum (U V W) (d : Datum ιA ιB ιC) :
    IsStarNormal (Theta (conjDatum U V W d)) ↔ IsStarNormal (Theta d)

theorem recover_conjDatum (U V W) (d : Datum ιA ιB ιC) :
    recover (conjDatum U V W d) = conjLocal U V W (recover d)

/-- Implemented as `markov_conjLocal_iff`. -/
theorem markov_conjLocal (U V W) (ρ) : Markov (conjLocal U V W ρ) ↔ Markov ρ

theorem cmi_conjLocal (U V W) (ρ) : cmi (conjLocal U V W ρ) = cmi ρ

theorem vonNeumannEntropy_conjDensity (U : Matrix.unitaryGroup ι ℂ) (ρ : Density ι) :
    vonNeumannEntropy (conjDensity U ρ) = vonNeumannEntropy ρ

/-- Fiber transport, its Markov restriction, and naturality of the closing equivalence. -/
def completionCongr (U V W) (d : Datum ιA ιB ιC) :
    Completion d ≃ Completion (conjDatum U V W d)
def markovCompletionCongr (U V W) (d : Datum ιA ιB ιC) :
    MarkovCompletion d ≃ MarkovCompletion (conjDatum U V W d)
theorem markovEquiv_conjLocal (U V W) (ρ : {ρ : Density (ιA × ιB × ιC) // Markov ρ}) :
    (markovEquiv ⟨conjLocal U V W ρ.val, _⟩).val = conjDatum U V W (markovEquiv ρ).val

variable {ιA' ιB' ιC' : Type}
  [Fintype ιA'] [DecidableEq ιA'] [Nonempty ιA']
  [Fintype ιB'] [DecidableEq ιB'] [Nonempty ιB']
  [Fintype ιC'] [DecidableEq ιC'] [Nonempty ιC']

/-- Relabelling the coordinates changes nothing, so the matrix representation covers the
stated Hilbert-space generality. Implemented as `compare_reindexLocal`, with
`reindexLocal eA eB eC = reindexDensity (localEquiv eA eB eC)`. -/
theorem compare_reindex (eA : ιA ≃ ιA') (eB : ιB ≃ ιB') (eC : ιC ≃ ιC') (ρ) :
    compare (reindexDensity eA eB eC ρ) = reindexDatum eA eB eC (compare ρ)
```

### The four controls (N2 for Bell, N3 for W, N4 for the rest)

`pure_extension_factors` is implemented in `Anamnesis/Pure.lean`, which also
carries `IsPure`, `Density.ofVector`, `IsPure.mul_self`, and
`marginalBC_of_pure_extension`. Control 1 is implemented in
`Anamnesis/Models/Bell.lean`: `bellDatum` is noncomputable, and
`bell_completion_isEmpty` carries the signature shown, with
`not_surjective_compare` and `not_forall_overlap_completable` as its two
restatements through the production comparison. Control 2 is implemented in
`Anamnesis/Models/WState.lean` and `Anamnesis/Models/WStateFiber.lean`, with four
names differing from the block below: `compare_wState` for `w_compare`, the two
separate lemmas `Theta_mul_conjTranspose_wDatum_001` and
`conjTranspose_mul_Theta_wDatum_001` for `w_theta_diag`,
`not_isStarNormal_Theta_wDatum` for `w_not_normal`, and `wIndex001` for the
index. `w_control` and `w_markovCompletion_isEmpty` carry the signatures shown,
and `w_separation` conjoins the two halves of the separation.
`not_markov_wState` and `cmi_wState_ne_zero` record the same failure at the W
state itself.

Controls 3 and 4 are implemented in `Anamnesis/Models/FairBitsMarkov.lean` on
the existing fair-bit datum rather than on a fresh family, since its constant
`B` already sits inside the two-element index `Bool` and its overlap
`gamma_fairDatum = diag (1, 0)` is already rank-deficient. Every name in the two
blocks below therefore differs from the plan, and the index type is `Bool`
rather than `Fin 2`:

| Planned | Implemented |
| --- | --- |
| `rankDeficientDatum` | `Models.fairDatum`, from `Anamnesis/Models/FairBits.lean` |
| `rankDeficient_normal` | `Models.isStarNormal_Theta_fairDatum` |
| `rankDeficient_gamma_not_posDef` | `Models.gamma_fairDatum_not_posDef`, from `Anamnesis/Models/FairBitsRecovery.lean` |
| `rankDeficient_recover_marginals` | `Models.marginalAB_recover_fairDatum` and `Models.marginalBC_recover_fairDatum` |
| `rankDeficient_markov` | `Models.markov_recover_fairDatum` |
| `rankDeficient_unique` | `Models.fair_markovCompletion_unique` |
| `indepState`, `correlatedState` | `diagonalEmbed Models.indep`, `diagonalEmbed Models.corr` |
| `indep_ne_correlated` | `Models.diagonalEmbed_indep_ne_corr` |
| `same_datum` | `Models.compare_diagonal_indep_eq_corr` |
| `indep_markov` | `Models.markov_diagonalEmbed_indep` |
| `correlated_not_markov` | `Models.not_markov_diagonalEmbed_corr` |
| `recover_selects_indep` | `Models.recover_compare_diagonalEmbed_corr` |

`Models.recover_fairDatum` exhibits the recovered state as `diagonalEmbed indep`
and `Models.fair_control` conjoins the seven statements of control 3;
`Models.fair_selection` conjoins the five of control 4;
`Models.cmi_diagonalEmbed_corr_ne_zero` records the entropic form of
non-Markovness. `Models.fair_support_branch` keeps the support branch of the
recovery channel visible in the control itself, conjoining
`outsideInput_ne_zero`, `trace_outsideInput`, `petzCandidate_outsideInput` and
`petzChannel_outsideInput` from `Anamnesis/Models/FairBitsRecovery.lean`, which
separate the support formula from the full channel on a nonzero unit-trace input
outside `P_B`.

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
  not checked by the script; they are `petzCandidate_isCompletelyPositive` and
  `petzChannel_isChannel` in Lean. The script checks their trace behaviour and
  the specific action laws.
- Operational Markovness of any state below is likewise not computed. Where a
  subsection says a state is Markov, that is supplied in Lean by the criterion
  (`markov_recover`, `condIndep_iff_markov_diagonalEmbed`); the script checks
  the normality equation and the action laws that the criterion connects to it.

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
| `Anamnesis/State.lean` | `Density` | N1, implemented |
| `Anamnesis/Marginal.lean` | `traceLeft`, `traceRight` and the C3 laws, `trace_submatrix_equiv`, `traceA`, `traceC`, `marginalAB/BC/B` | N1, implemented |
| `Anamnesis/Extension.lean` | `extA/extB/extC`, their algebra laws, partial traces and trace pairings | N2, implemented |
| `Anamnesis/Comparison.lean` | `Datum`, `compare`, `Completion`, `completion_equiv` | N1, implemented |
| `Anamnesis/Classical.lean` | `Dist`, `glue`, `CondIndep`, uniqueness | N1, implemented |
| `Anamnesis/Diagonal.lean` | `diagonalEmbed`, `diagonalDatum`, and the marginal and comparison transport laws | N1, implemented |
| `Anamnesis/Diagonal/Recovery.lean` | `recover_diagonalDatum`, `isStarNormal_Theta_diagonalDatum`, `condIndep_iff_markov_diagonalEmbed`, `vonNeumannEntropy_diagonalEmbed` | N4, implemented |
| `Anamnesis/Quantum/Matrix.lean` | Scoped-instance preamble, `sqrt`, reindex helpers | N2, implemented |
| `Anamnesis/Channel.lean` | `ampliate`, `IsCompletelyPositive`, `IsChannel`, Kraus criterion, `conjMap`, `kroneckerOneMap`, `traceSupplement` | N2, implemented |
| `Anamnesis/Channel/CStarBridge.lean` | Bridge to `CompletelyPositiveMap`; leaf module | N2, implemented |
| `Anamnesis/Support.lean` | `invSqrt`, `supportProj`, `gamma`, support containments | N2, implemented |
| `Anamnesis/Recovery.lean` | `Theta`, `recover`, `petzCandidate`, `petzChannel`, unconditional laws | N2, implemented |
| `Anamnesis/Pure.lean` | `IsPure`, `Density.ofVector`, `pure_extension_factors` | N2, implemented |
| `Anamnesis/Spectral.lean` | `SuppLE` and its laws, Kronecker and reindexing laws of `supportProj`/`invSqrt`, `cfc_unitary_conj_diagonal` | N3, implemented |
| `Anamnesis/Adjoint.lean` | `hsInner`, `vec`, `vecOf`, `hsAdjoint`, Kadison–Schwarz, `petzMap` | N3, implemented |
| `Anamnesis/Entropy.lean` | `matLog`, `vonNeumannEntropy`, `relEntropy`, `cmi`, the eigenvalue bounds of C4, `overlapWeight` and the spectral pairing | N3, implemented |
| `Anamnesis/Entropy/Integral.lean` | `logKernel`, `integral_logKernel`, `resolventSum` and the vanishing-integral comparison | N3, implemented |
| `Anamnesis/Entropy/Product.lean` | `matLog_kronecker`, `marginalA`, `marginalC`, the four reference pairs, `cmi_eq_relEntropy_sub` and its mirror | N3, implemented |
| `Anamnesis/Markov.lean` | `Markov`, `markov_marginal_law`, ampliation bookkeeping, the partial traces as channels | N3, implemented |
| `Anamnesis/Petz/Resolvent.lean` | `posSemidef_inv_sub_inv`, `posSemidef_resolvent_jensen`, the defect witness | N3, implemented |
| `Anamnesis/Petz/Modular.lean` | `pinv`, `Delta`, `deltaFun`, `deltaProj`, `contraction`, `resolventForm_map_le`, `resolvent_transfer_of_eq` | N3, implemented |
| `Anamnesis/Petz/Transfer.lean` | Finite spectral separation, projection transfer, compressed multiplicativity, `petzMap_apply_eq_of_resolvent` | N3, implemented |
| `Anamnesis/Petz/Monotone.lean` | `relEntropy_eq_integral`, `relEntropy_map_le`, `petzMap_apply_eq_of_relEntropy_eq` | N3, implemented |
| `Anamnesis/Petz/Marginal.lean` | The adjoints of the tripartite partial traces and the two Petz-map specializations | N3, implemented |
| `Anamnesis/Bridge.lean` | `cmi_nonneg`, the entropy bridge, canonical recovery in both orders | N3, implemented |
| `Anamnesis/Completion.lean` | Conditional law, Markov fiber, `markovEquiv`, entropy gap | N3, implemented |
| `Anamnesis/Models/FairBits.lean` | The classical independent/correlated control and its diagonal transport | N1, implemented |
| `Anamnesis/Models/Bell.lean` | The Bell datum and its empty completion fiber | N2, implemented |
| `Anamnesis/Models/FairBitsRecovery.lean` | The singular-support boundary certificate | N2, implemented |
| `Anamnesis/Models/WState.lean` | The W datum, the exact `001` entries, failure of normality | N3, implemented |
| `Anamnesis/Models/WStateFiber.lean` | The empty Markov subfiber and the W separation | N3, implemented |
| `Anamnesis/Models/FairBitsMarkov.lean` | Controls 3 and 4 on the fair-bit datum: `fair_control`, `fair_support_branch`, `fair_selection` | N4, implemented |
| `Anamnesis/Transport/Unitary.lean` | C10 under local unitaries: `conjDensity`, `conjLocal`, `conjDatum`, the marginal and comparison squares, `Theta_conjDatum`, `recover_conjDatum`, the invariants, `completionCongr` | N4, implemented |
| `Anamnesis/Transport/Reindex.lean` | C10 under relabelling: `reindexDensity`, `reindexLocal`, `reindexDatum`, the same squares and invariants, `completionReindex` | N4, implemented |
| `Anamnesis/Status.lean` | Typed `example` manifest, imitating `Amalgam/Status.lean` | Every milestone, implemented |

The completion proof is split across two modules.
`Bridge.lean` carries strong subadditivity, the entropy bridge and canonical
recovery in both orders; `Completion.lean` carries the conditional law, the
Markov fiber, `markovEquiv` and the entropy gap, and imports `Bridge.lean`. The
eigenvalue bounds of C4 sit in `Entropy.lean` rather than `State.lean`, in the
`Density` namespace, next to their only consumer.

Preamble for every quantum module:

```lean
open Matrix
open scoped Kronecker MatrixOrder ComplexOrder
```

Use `Matrix.Norms.L2Operator` locally where the C\*-algebra interface or an
operator-norm statement needs it. The basic matrix CFC layer does not require
that scope. The entropy route must distinguish its operator norms from its
Hilbert–Schmidt vector norm, as specified under Representation.

### Obligation groups by milestone

| Obligation group | Modules | Milestone |
| --- | --- | --- |
| Density operators, partial traces, marginals, the comparison and its fiber | `State`, `Marginal`, `Comparison` | N1, implemented |
| Classical gluing, conditional independence, uniqueness, surjectivity | `Classical` | N1, implemented |
| Diagonal embedding and marginal laws; independent/correlated classical control | `Diagonal`, `Models/FairBits`, `Status` | N1, implemented |
| Channels, complete positivity, the Kraus criterion | `Channel`, `Channel/CStarBridge` | N2, implemented |
| Square roots, support projections, containments, the pseudo-inverse square root | `Quantum/Matrix`, `Support`, `Extension` | N2, implemented |
| `Theta`, `r_d`, the Petz candidate and its full extension, unconditional laws | `Recovery`, `Models/FairBitsRecovery` | N2, implemented |
| Bell obstruction and the pure-marginal extension lemma | `Pure`, `Models/Bell` | N2, implemented |
| Support inclusion, spectral splittings, the Hilbert–Schmidt adjoint and the Petz map | `Spectral`, `Adjoint` | N3, implemented |
| Entropy, relative entropy, the scalar integral, the product reference | `Entropy`, `Entropy/Integral`, `Entropy/Product` | N3, implemented |
| Operational Markovness and the partial traces as channels | `Markov` | N3, implemented |
| Monotonicity of relative entropy and canonical Petz recovery | `Petz/Resolvent`, `Petz/Modular`, `Petz/Transfer`, `Petz/Monotone` | N3, implemented |
| The partial-trace specialization in both tensor orders | `Petz/Marginal` | N3, implemented |
| Strong subadditivity and the entropy bridge | `Bridge` | N3, implemented |
| The conditional law, the criterion, both round trips, Markov-fiber uniqueness, the entropy gap | `Completion` | N3, implemented |
| W-state certificate and separation through the production API | `Models/WState`, `Models/WStateFiber` | N3, implemented |
| Diagonal recovery, the Markov specialization and the Shannon calibration | `Diagonal/Recovery` | N4, implemented |
| Controls 3 and 4 on the rank-deficient overlap | `Models/FairBitsMarkov` | N4, implemented |
| Transport under local unitaries and under relabelling | `Transport/Unitary`, `Transport/Reindex` | N4, implemented |

## Risks and open questions

### Risks

1. **Monotonicity of relative entropy: discharged.** It is
   `relEntropy_map_le` in `Anamnesis/Petz/Monotone.lean`, for every
   `IsChannel Phi` and every positive semidefinite pair with `SuppLE rho sigma`.
   Its equality case is `petzMap_apply_eq_of_relEntropy_eq` in the same module. The scalar
   integral representation is `integral_logKernel` in
   `Anamnesis/Entropy/Integral.lean`, the finite-sum interchange is
   `sum_mul_log_eq_integral`, the contraction is `contraction` in
   `Anamnesis/Petz/Modular.lean`, and the resolvent operator Jensen inequality
   is `posSemidef_resolvent_jensen` in `Anamnesis/Petz/Resolvent.lean`. Joint
   operator concavity of the parallel sum, the operator integral representation
   of `-log`, Choi, Stinespring and twirling appear nowhere in the sources.

2. **The 22-lemma chain: discharged.** Every lemma of route (c) names its
   implemented declaration above, and the chain closes at
   `petzMap_apply_eq_of_resolvent`. The two places the plan flagged behave as
   stated. Lemma 9's `phi_t(0) = 0` is load-bearing, and
   `exists_not_posSemidef_resolvent_jensen_of_no_defect` is the formal witness:
   for `x ↦ (x + t)⁻¹` the same inequality without the `1 - Vᴴ V` term fails at
   `V = 0`, `X = 0`. Lemma 20's `A`-leg cancellation is discharged by
   `extC_supportProj_containment`, the marginal support containment, and the
   mirrored `C`-leg by `extA_supportProj_containment`; neither cancels
   `rho_A^{1/2} rho_A^{-1/2}` to the identity.

3. **The forward direction of the criterion and of the section 6 conditional
   law: discharged.** Both are the two-orders corollary, with no direct-sum
   decomposition and no Koashi–Imoto. `isStarNormal_Theta_compare_of_cmi_eq_zero`
   in `Anamnesis/Bridge.lean` conjoins `recover_compare_of_cmi_eq_zero` and
   `conjTranspose_mul_Theta_compare_of_cmi_eq_zero`, the two specializations
   `petzMap_traceC_apply_marginalAB` and `petzMap_traceA_apply_marginalBC` of one
   theorem, and `marginalAB_recover_iff_isStarNormal` in
   `Anamnesis/Completion.lean` is the conditional law that follows.
   Markov-fiber uniqueness and the maximum-entropy equality case follow from the
   same place, as `markovCompletion_subsingleton` and
   `entropy_eq_recover_iff`.

4. **Secondary.** Distinguish ordinary matrix CFC from the normed
   C\*-algebra interface. `Matrix.IsHermitian.instContinuousFunctionalCalculus`
   is an ordinary instance and the basic `CFC.sqrt` API works with
   `MatrixOrder`; it does not require the operator-norm scope. The
   C\*-algebra and isometric CFC instances do require
   `Matrix.Norms.L2Operator`, and route (c) lemma 10 is the one place a
   mathlib declaration under that scope (`CStarAlgebra.inv_le_inv`) would
   otherwise be convenient; a local proof of resolvent antitonicity keeps the
   main chain out of that scope. DGMM eq. (17) drops a `p_j^{1/2}` factor, so
   its forward proof cannot be transcribed as written even if that route were
   taken; it is not. `PMF` and `klDiv` are `ℝ≥0∞`-valued and
   measure-theoretic, so the classical layer of PROPOSAL section 7 is cheaper
   with plain real-valued functions on a finite type, which is C8. The one
   piece of measure theory the route does use is
   `MeasureTheory.integral_eq_zero_iff_of_nonneg` in lemma 13, applied to an
   explicit rational function on `Set.Ioi 0`.

### Deferred proof details

1. **Relative entropy and singular supports: resolved, not deferred.** The
   entropy route uses the total real-valued trace expression `relEntropy`.
   Its finite Umegaki interpretation requires positive semidefinite arguments
   with `supp rho ⊆ supp sigma`; there is no `EReal` or `ℝ≥0∞` encoding and
   no explicit infinite value. The six pairs that need a finiteness proof are
   listed under *Supporting obligations*, and the support treatment that
   replaces every invertibility hypothesis in the sources is tabulated under
   route (c), *Where faithfulness is used in the sources, and what replaces
   it*. N3 implements this interface and discharges the support hypotheses
   in both tensor orders.

2. **Whether opening `Matrix.Norms.L2Operator` inside `Channel/CStarBridge.lean`
   creates a topology mismatch with the `ContinuousFunctionalCalculus` instance
   used elsewhere: resolved.** A term of `→CP` is constructed under `MatrixOrder`
   and `Matrix.Norms.L2Operator` together, in
   `IsCompletelyPositive.toCompletelyPositiveMap`, with no topology diamond, and
   the positivity bridge the API inventory listed as absent is proved locally as
   `cstarMatrix_nonneg_iff_posSemidef`, over the local
   `compStarAlgEquiv`. Two instances that proof needs on
   `CStarMatrix I I (Matrix J J ℂ)`,
   `NonUnitalContinuousFunctionalCalculus ℝ _ IsSelfAdjoint` and
   `NonnegSpectrumClass ℝ _`, are not found by instance search at the pinned
   revision and are supplied by name, as
   `IsSelfAdjoint.instNonUnitalContinuousFunctionalCalculus` and
   `CStarAlgebra.instNonnegSpectrumClass`. The bridge stays a leaf module
   imported only by `Status`, so no norm is fixed on matrices anywhere on the
   proof route.

3. **Whether the W-state certificate is cleanest through
   `Matrix.IsHermitian.cfc_eq` and explicit eigenvectors, or through
   `CFC.sqrt_eq_iff` and a guessed square root: resolved.** The certificate takes
   the second route. `sqrt_wMarginal` is proved by `sqrt_eq_of_mul_self` on the
   guessed root, whose entries are the `√3/3` and `√6/6` PROPOSAL section 7
   supplies, reducing the claim to one matrix multiplication in the closed family
   `wPair r s` plus a positivity check. The pseudo-inverse square root takes the
   diagonal route instead, `invSqrt_gamma_wDatum` through `invSqrt_diagonal`,
   because the overlap state is already diagonal. No eigenvector is computed.
