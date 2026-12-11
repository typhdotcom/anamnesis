# anamnesis

Anamnesis is a Lean 4 project about exact recovery from overlapping quantum
states. Its central question is:

> Given two finite-dimensional quantum states agreeing on their overlap,
> characterize exactly when they admit a Markov completion, construct that
> completion, and prove its uniqueness within the Markov class.

The answer distinguishes three things that are easy to conflate: overlap
agreement, existence of a joint state, and exact recovery through the overlap.

The comparison is `Anamnesis.compare`, which sends a joint state on
`ιA × ιB × ιC` to the pair of its actual `AB` and `BC` marginals together with
the equation saying their `B` marginals agree. That pair is `Anamnesis.Datum`,
and `Anamnesis.Completion d` is the fiber of the comparison over a datum `d`.
Overlap agreement is membership in `Datum`; existence of a joint state is
nonemptiness of `Completion d`, and the Bell datum shows the first does not
imply the second.

The reconstruction is `Anamnesis.recover`, the state
`Θ_d Θ_d^†` of the operator `Anamnesis.Theta`. Its `BC` marginal law holds for
every datum. The criterion `Anamnesis.marginalAB_recover_iff_isStarNormal` says
that it also carries the supplied `AB` observation exactly when `Theta d` is
normal, and `Anamnesis.markovCompletion_nonempty_iff_isStarNormal` says the same
test decides whether a Markov completion exists at all.
`Anamnesis.MarkovCompletion d` is unconditionally a subsingleton, so
`Anamnesis.markovEquiv` is an equivalence between Markov joint states and data
passing the test, with the actual comparison forward, the actual reconstruction
back, and both round trips proved: `Anamnesis.compare_recover` and
`Anamnesis.recover_compare`. For a datum passing the test,
`Anamnesis.entropy_gap` measures every element of the ordinary fiber against the
reconstruction by its conditional mutual information, which makes the
reconstruction the unique maximum-entropy element of that fiber.

Five controls separate the claimed distinctions, and
[the table below](#the-five-controls) names their certificates.

Two conventions are stated here because they change what the theorems mean.
The production `Theta`, `recover`, `petzCandidate`, and `petzChannel` include
singular overlaps: they are defined, and their laws proved, with no
invertibility, faithfulness, or full-support hypothesis on the datum. The
pseudo-inverse square root is the spectral `λ ↦ 1/√λ` on the positive part and
zero on the kernel, and the supplement that extends the support formula to a
channel on the whole input algebra is calibrated from the supplied `d.tau`.
Separately, `Anamnesis.relEntropy` is a
total trace expression, real for every pair of matrices; it is finite Umegaki
relative entropy only on positive semidefinite pairs with `Anamnesis.SuppLE`,
and the monotonicity and canonical-recovery theorems carry those hypotheses
explicitly.

The second convention is coordinates. Operators are matrices over finite index
types, in the fixed right-associated tensor order `ιA × (ιB × ιC)`, and the
transport laws below show that the core reconstruction statements are
independent of the orthonormal bases and index labels chosen for those factors.

## Where things are

| File | Role |
| --- | --- |
| `Anamnesis/State.lean` | `Density`, the structure of lawful states |
| `Anamnesis/Marginal.lean` | `traceLeft`, `traceRight`, the tripartite marginals, and the commuting square |
| `Anamnesis/Comparison.lean` | `Datum`, `compare`, `Completion`, and the fiber identification |
| `Anamnesis/Classical.lean` | `Dist`, `glue`, `CondIndep`, and the classical reconstruction theorem |
| `Anamnesis/Diagonal.lean` | `diagonalEmbed` and its commutation with every marginal and with `compare` |
| `Anamnesis/Diagonal/Recovery.lean` | The diagonal specialization: `recover`, the normality test, Markovness, and Shannon entropy on embedded distributions |
| `Anamnesis/Quantum/Matrix.lean` | `sqrt`, the positive semidefinite square root |
| `Anamnesis/Support.lean` | `supportProj`, `invSqrt`, the overlap state `gamma`, and the support containments |
| `Anamnesis/Extension.lean` | `extA`, `extB`, `extC` and their partial-trace and trace-pairing laws |
| `Anamnesis/Channel.lean` | `ampliate`, `IsCompletelyPositive`, `IsChannel`, the Kraus criterion, and the three building blocks |
| `Anamnesis/Channel/CStarBridge.lean` | The one-directional bridge to mathlib's `CompletelyPositiveMap`, a leaf module |
| `Anamnesis/Recovery.lean` | `Theta`, `recover`, `petzCandidate`, `petzChannel`, and the unconditional laws |
| `Anamnesis/Pure.lean` | `IsPure` and the pure-marginal extension theorem |
| `Anamnesis/Spectral.lean` | `SuppLE`, the Kronecker and reindexing laws of the spectral operators, and the functional calculus through a given unitary |
| `Anamnesis/Adjoint.lean` | `hsInner`, `hsAdjoint`, Kadison–Schwarz, and the Petz map `petzMap` |
| `Anamnesis/Entropy.lean` | `matLog`, `vonNeumannEntropy`, `relEntropy`, `cmi`, and the spectral weights |
| `Anamnesis/Entropy/Integral.lean` | The scalar integral of `x log x` and the resolvent sums it splits into |
| `Anamnesis/Entropy/Product.lean` | `matLog` of a Kronecker product and `cmi` as a monotonicity gap |
| `Anamnesis/Markov.lean` | `Markov`, its marginal law, and the partial traces as channels |
| `Anamnesis/Petz/Resolvent.lean` | The two resolvent operator inequalities and the necessity of the defect term |
| `Anamnesis/Petz/Modular.lean` | `Delta`, `contraction`, and monotonicity of the resolvent form |
| `Anamnesis/Petz/Transfer.lean` | Spectral separation, projection transfer, and the Petz fixed point |
| `Anamnesis/Petz/Monotone.lean` | `relEntropy_map_le` and `petzMap_apply_eq_of_relEntropy_eq` |
| `Anamnesis/Petz/Marginal.lean` | The Petz map of the two tripartite partial traces, in both orders |
| `Anamnesis/Bridge.lean` | Strong subadditivity and `Markov ρ ↔ cmi ρ = 0` |
| `Anamnesis/Completion.lean` | The conditional law, `MarkovCompletion`, `markovEquiv`, and the entropy gap |
| `Anamnesis/Transport/Unitary.lean` | `conjLocal`, `conjDatum`, and invariance of the comparison, criterion, reconstruction and fibers under local unitaries |
| `Anamnesis/Transport/Reindex.lean` | `reindexLocal`, `reindexDatum`, and the same laws for relabelling of the three index types |
| `Anamnesis/Models/FairBits.lean` | The independent/correlated control with a constant `B` in a two-element index |
| `Anamnesis/Models/FairBitsRecovery.lean` | The singular-support boundary certificate on the fair-bit datum |
| `Anamnesis/Models/FairBitsMarkov.lean` | Controls 3 and 4: reconstruction on the rank-deficient overlap, and selection of the Markov joint state |
| `Anamnesis/Models/Bell.lean` | The Bell datum: overlap agreement with an empty completion fiber |
| `Anamnesis/Models/WState.lean` | The W datum: the exact `1/4` and `1/6` entries and failure of normality |
| `Anamnesis/Models/WStateFiber.lean` | The W separation: a nonempty completion fiber and an empty Markov fiber |
| `Anamnesis/Models/Cat.lean` | The two-branch cat family: dephased reconstruction, binary-entropy `cmi`, and the GHZ member |
| `Anamnesis/Status.lean` | Typed manifest mirroring every load-bearing claim below |
| `scripts/witnesses.py` | Exact sympy arithmetic for the W-state certificate, the singular-support branch, and the cat family at `p = 1/3` and `p = 1/2` |

## Density operators and partial traces

A state on a finite index type is `Anamnesis.Density`, a structure carrying a
matrix `val : Matrix ι ι ℂ` together with two named laws, `posSemidef` and
`trace_eq_one`. The trace is mathlib's unnormalized `Matrix.trace`, so the
identity has trace `Fintype.card ι`. Equality of states is equality of matrices,
by the generated `@[ext]` lemma and `Density.val_injective`. The state, marginal
and reconstruction results include singular states without a full-rank
hypothesis on their state arguments. Every index type carries `[Fintype]` and
`[DecidableEq]`. `Density.uniform`, the maximally mixed state, additionally
needs `[Nonempty ι]`; on an empty index type every matrix has trace zero, so
`Density.instIsEmpty` says no density operator exists.

The two partial traces of a matrix on a binary product index `m × n` are
`Anamnesis.traceRight`, which sums out the right factor, and
`Anamnesis.traceLeft`, which sums out the left one. Both are proved once on the
binary product and then instantiated. Each has an entrywise computation lemma,
additivity and `ℂ`-homogeneity with a bundled `→ₗ[ℂ]` form (`traceRightₗ`,
`traceLeftₗ`), trace preservation (`trace_traceRight`, `trace_traceLeft`),
preservation of `Matrix.IsHermitian` and of `Matrix.PosSemidef`
(`traceRight_posSemidef`, `traceLeft_posSemidef`, both proved by writing the
partial trace as the sum of the diagonal blocks it collects), the Kronecker
product law, the identity-extension specialization, and the adjointness identity
that turns a marginal equation into a trace pairing (`trace_traceRight_mul`,
`trace_traceLeft_mul`). Positivity and trace preservation together give the
lawful-state versions `Anamnesis.traceRightDensity` and
`Anamnesis.traceLeftDensity`.

On the right-associated tripartite index `ιA × ιB × ιC` the same two maps give
the marginals. `Anamnesis.traceA` discards `A` and is `traceLeft` on the binary
split `ιA × (ιB × ιC)` definitionally, with no reindexing.
`Anamnesis.traceC` discards `C` and is `traceRight` after the associator, which
is confined to that one definition; `traceC_apply` computes it entrywise. The
lawful-state marginals are `Anamnesis.marginalAB`, `Anamnesis.marginalBC`, and
`Anamnesis.marginalB`.

The two routes to the `B` marginal agree. At matrix level this is
`Anamnesis.traceLeft_traceC`, and at state level `Anamnesis.marginalB_eq`, which
says `traceLeftDensity (marginalAB ρ) = traceRightDensity (marginalBC ρ)` for
every joint state `ρ`. That equation is the commutation datum of the comparison.

## The comparison and the completion fiber

Observation data is a state on `ιA × ιB`, a state on `ιB × ιC`, and the equation
saying their `B` marginals coincide. That is exactly a compatible pair for the
span of the two marginalization maps into `Density ιB`, so `Anamnesis.Datum` is
mathlib's `Function.Pullback` of `traceLeftDensity` and `traceRightDensity`,
with readable aliases `Datum.sigma`, `Datum.tau`, and `Datum.overlap` for the
pullback's `fst`, `snd`, and `comm`.

`Anamnesis.compare` is the comparison map of the commuting square, defined as
`Function.Pullback.lift marginalAB marginalBC marginalB_eq`. That identity is
`Anamnesis.compare_eq_lift`, and it holds by `rfl` rather than up to an
unfolding, so `Anamnesis.Completion d`, the subtype of joint states with
`compare ρ = d`, is literally a fiber of a lift and Amalgam's fiber API applies
verbatim.

`Anamnesis.completion_equiv` identifies `Completion d` with the subtype
`{ρ // marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau}`, so both actual marginal
equations appear literally in the identification. It leaves the underlying joint
state alone in both directions, by `completion_equiv_apply_coe` and
`completion_equiv_symm_apply_coe`. The pointwise criteria are
`Anamnesis.nonempty_completion_iff`, which says a datum has a completion exactly
when some joint state has both prescribed marginals, and
`Anamnesis.subsingleton_completion_iff`, which says completions are unique when
they exist exactly when any two joint states with both prescribed marginals
coincide. `nonempty_unique_completion_iff`, `surjective_compare_iff`, and
`injective_compare_iff` are the corresponding unique-existence and global forms.

The identification itself asserts nothing about which data have completions. The
Bell datum below has none, and the fair-bit datum below has more than one.

## Classical distributions, gluing, and conditional independence

A finite classical distribution is `Anamnesis.Dist`, a real-valued function on a
finite index type with explicit `nonneg` and `sum_eq_one` fields. The classical
layer assumes `[Fintype]` on each index and nothing else: neither `DecidableEq`
nor `Nonempty` is needed, since a distribution witnesses nonemptiness of its
index type through its own sum.

`Dist.marginLeft` sums out the left factor of a binary product and
`Dist.marginRight` sums out the right one, matching the orientation of
`traceLeft` and `traceRight`. The tripartite marginals are `Dist.marginAB`,
`Dist.marginBC`, and `Dist.marginB`, and the two ways of obtaining the `B`
marginal agree by `Dist.marginB_eq`. `Anamnesis.ClassicalDatum` is the
`Function.Pullback` of `marginLeft` and `marginRight`, with `pAB`, `pBC`, and
`overlap` as its aliases, and `Anamnesis.classicalCompare` is the induced
`Function.Pullback.lift`.

`Anamnesis.glue` is the conditionally independent completion of a classical
datum. Its defining formula is `Anamnesis.glue_apply`:

```lean
(glue d).val (a, b, c) =
  if 0 < d.pAB.marginLeft.val b then
    d.pAB.val (a, b) * d.pBC.val (b, c) / d.pAB.marginLeft.val b
  else 0
```

`glue_apply'` states the same formula with the branch taken on vanishing overlap
mass, and `glue_apply_of_pos` and `glue_apply_of_eq_zero` are the two branches
separately. No full-support hypothesis is used. At a zero-mass overlap value the
nonnegativity and the marginal sum of a distribution force the corresponding
joint masses to vanish, which is `Dist.eq_zero_of_marginLeft_eq_zero`,
`Dist.eq_zero_of_marginRight_eq_zero`, and `Dist.eq_zero_of_marginB_eq_zero`;
that is what makes the zero branch reproduce the supplied observations rather
than lose mass.

The glued distribution has the supplied observations, by `glue_marginAB` and
`glue_marginBC`, hence `classicalCompare_glue` and
`Anamnesis.classical_compare_surjective`: every compatible pair of classical
observations is realized by a joint distribution. Injectivity of
`classicalCompare` is not claimed; it is false, and the control below refutes
it.

`Anamnesis.CondIndep p` is conditional independence of `A` and `C` given `B`,
stated through the actual marginals of `p` and in the product form that needs no
division:

```lean
∀ a b c, p.val (a, b, c) * p.marginB.val b
  = p.marginAB.val (a, b) * p.marginBC.val (b, c)
```

`Anamnesis.glue_condIndep` says the gluing is conditionally independent.
`glue_compare_of_condIndep` says a conditionally independent distribution is the
gluing of its own observations, and `Anamnesis.condIndep_unique` is the same
statement against a supplied datum: a conditionally independent `p` with
`p.marginAB = d.pAB` and `p.marginBC = d.pBC` equals `glue d`. The zero-mass case
is forced, not assumed. The closing claim is
`Anamnesis.existsUnique_condIndep_completion`: every classical datum `d` admits
exactly one `p` with `classicalCompare p = d ∧ CondIndep p`. The same statements
appear in fiber vocabulary as `ClassicalCompletion`, `classicalCompletionEquiv`,
`nonempty_classicalCompletion`, and
`subsingleton_condIndep_classicalCompletion`.

## Diagonal observations

`Anamnesis.diagonalEmbed` sends a distribution to the state whose matrix is
diagonal with the distribution's values, in the standard basis of the index
type. That is the one fixed product basis for every diagonal embedding: on a
product index the standard basis is the product of the standard bases of the
factors, so the same definition serves the binary and tripartite layers with no
reindexing. The embedding is injective, by
`Anamnesis.diagonalEmbed_injective`, with `diagonalEmbed_inj` and
`diagonalEmbed_ne_iff` as the usable forms.

The embedding commutes with every marginalization map:
`traceLeftDensity_diagonalEmbed` and `traceRightDensity_diagonalEmbed` on a
binary product, and `Anamnesis.marginalAB_diagonalEmbed`,
`Anamnesis.marginalBC_diagonalEmbed`, and `marginalB_diagonalEmbed` on the
tripartite index. Consequently a classical datum embeds as a quantum datum,
`Anamnesis.diagonalDatum`, injectively, and the square of comparisons commutes:
`Anamnesis.compare_diagonalEmbed` says `compare (diagonalEmbed p)` equals
`diagonalDatum (classicalCompare p)`. The transport lemmas
`compare_diagonalEmbed_eq_iff`, `diagonalEmbed_ne_iff`, and
`completion_of_classical` carry classical marginal agreement, classical
distinctness, and classical completions to the quantum comparison and its
completion fiber.

## The fair-bit control

`Anamnesis.Models.indep` and `Anamnesis.Models.corr` are two distributions on
`Bool × Bool × Bool`. In both, `B` is constantly `false`; in the first, `A` and
`C` are independent fair bits, and in the second they are fair bits with
`A = C`. The constant value of `B` is realized inside the two-element index
`Bool`, so `true` carries no mass and the zero-mass branch of the classical
theory is actually exercised on this datum. That is
`Anamnesis.Models.marginB_indep_true`, which states
`indep.marginB.val true = 0`, alongside `marginB_indep_false` and
`marginB_corr_true`.

The two supply the same observations, by `marginAB_indep_eq_corr`,
`marginBC_indep_eq_corr`, and `classicalCompare_indep_eq_corr`, but are distinct
distributions, by `indep_ne_corr`, which differ at `(false, false, true)`. The
first is conditionally independent (`condIndep_indep`) and is the gluing of the
shared datum (`glue_compare_indep`); the second is not
(`not_condIndep_corr`). Hence `not_injective_classicalCompare`.

Embedding both diagonally transports the statement to the quantum comparison.
`Anamnesis.Models.compare_diagonal_indep_eq_corr` says the two diagonal states
supply the same quantum datum, and `diagonalEmbed_indep_ne_corr` says they are
distinct states, so `Anamnesis.Models.not_injective_compare` holds: `compare` is
not injective. The shared datum `fairDatum` is `compare (diagonalEmbed indep)`,
equal to `diagonalDatum (classicalCompare indep)` by `fairDatum_eq`. Its
completion fiber contains the two distinct elements `indepCompletion` and
`corrCompletion` (`indepCompletion_ne_corrCompletion`), which stay distinct
under `completion_equiv` (`completion_equiv_indepCompletion_ne`), so
`not_subsingleton_completion_fairDatum` holds.

## Square roots

`Anamnesis.sqrt` is mathlib's `CFC.sqrt` on `Matrix ι ι ℂ`. It is defined for
every matrix and is positive semidefinite and Hermitian with no hypothesis at
all, by `sqrt_posSemidef` and `sqrt_isHermitian`. On the positive cone it is the
square root: `Anamnesis.sqrt_mul_self` says `sqrt A * sqrt A = A` for positive
semidefinite `A`, and it is the only positive semidefinite matrix with that
property, by `Anamnesis.sqrt_eq_iff`, which states `sqrt A = B ↔ B * B = A` for
positive semidefinite `A` and `B`. No invertibility appears: `sqrt_zero` records
`sqrt 0 = 0`.

`Anamnesis.sqrt_eq_cfc` identifies the square root with `cfc Real.sqrt`, which is
the form the support lemmas rewrite with. `Anamnesis.sqrt_diagonal` computes it
entrywise on a diagonal matrix with nonnegative real entries, which is what the
concrete controls need. `sqrt_submatrix_equiv` commutes it with reindexing along
an equivalence, and `sqrt_kronecker` splits it across a Kronecker product.

## The support projection and the pseudo-inverse square root

For a Hermitian `A`, `Anamnesis.supportProj` and `Anamnesis.invSqrt` are the
generic continuous functional calculus of two real functions that vanish at `0`:

```lean
supportProj hA = cfc (fun x : ℝ => if x = 0 then 0 else 1) A
invSqrt hA = cfc (fun x : ℝ => if 0 < x then (Real.sqrt x)⁻¹ else 0) A
```

Both functions are discontinuous at `0`, which is not an obstacle. The real
spectrum of a matrix is finite, so every continuity side condition is discharged
by `Matrix.finite_real_spectrum.continuousOn`, and the generic `cfc` rewriting
API applies. The convention is zero on the kernel; only square roots of positive
eigenvalues are inverted. No full-rank hypothesis is needed, and the zero matrix is covered by
the same lemmas as every other singular matrix: `Anamnesis.supportProj_zero` and
`Anamnesis.invSqrt_zero` both give `0`. The nonzero singular case is covered
generically as well, by `Anamnesis.supportProj_diagonal` and
`Anamnesis.invSqrt_diagonal`, which compute both operators entrywise on a
nonnegative real diagonal matrix, keeping the zero entries at zero. The support
projection formula also applies to arbitrary real diagonal entries.

The support projection is Hermitian, positive semidefinite and idempotent, by
`supportProj_isHermitian`, `supportProj_posSemidef` and
`Anamnesis.supportProj_mul_self`, and it acts as an identity on the matrix it
comes from, by `Anamnesis.supportProj_mul` and `mul_supportProj`. For positive
semidefinite `A`, it also fixes the square root, by
`Anamnesis.supportProj_mul_sqrt` and `sqrt_mul_supportProj`. The pseudo-inverse
square root is Hermitian by `invSqrt_isHermitian`. For positive semidefinite
`A`, it inverts the matrix on its support by
`Anamnesis.invSqrt_mul_self_mul_invSqrt`, which says
`invSqrt hA * A * invSqrt hA = supportProj hA`, and pairs with the square root by
`Anamnesis.sqrt_mul_invSqrt`, which says `sqrt A * invSqrt hA = supportProj hA`.

## Support containments forced by the marginal equations

The support containments are derived from positivity and the trace pairing, not
assumed as extra fields of the datum. The engine is
`Anamnesis.posSemidef_eq_conj_of_trace`: if `M` is positive semidefinite, `Q` is
a Hermitian idempotent, and `Tr (Q M) = Tr M`, then `Q M Q = M`. The proof puts
`(1 - Q) M (1 - Q)` in the positive cone, computes its trace as zero, and applies
`Matrix.PosSemidef.trace_eq_zero_iff`.

Composed with the trace-pairing laws of the partial traces this gives the two
generic containments at arbitrary finite index types.
`Anamnesis.supportProj_containment_left` says a positive semidefinite `M` on
`m × n` with `traceLeft M = γ` satisfies
`(I ⊗ supportProj hγ) M (I ⊗ supportProj hγ) = M`, and
`Anamnesis.supportProj_containment_right` is the mirror statement for
`traceRight`. `Anamnesis.sqrt_containment_left` and
`Anamnesis.sqrt_containment_right` are the same statements for `sqrt M`.

`Anamnesis.gamma` is the overlap state of a datum, `traceRight d.tau.val` by
`gamma_eq_traceRight_tau`, and the datum's overlap agreement says it is equally
`traceLeft d.sigma.val`, by `Anamnesis.gamma_eq_traceLeft_sigma`. It is positive
semidefinite of unit trace, by `gamma_posSemidef` and `gamma_trace`, and
`gammaIsHermitian` is the Hermitianness the two spectral operators take as their
argument. `Anamnesis.invSqrt_gamma_invSqrt` says
`invSqrt (gammaIsHermitian d) * gamma d * invSqrt (gammaIsHermitian d)` is the
support projection, not the identity, which is what the singular case forces.

Applied to the datum, the two containments are `Anamnesis.sigma_support`,

```lean
(1 ⊗ₖ supportProj (gammaIsHermitian d)) * d.sigma.val
  * (1 ⊗ₖ supportProj (gammaIsHermitian d)) = d.sigma.val
```

and `Anamnesis.tau_support`, with the projection on the left factor, together
with the square-root versions `Anamnesis.sqrt_sigma_support` and
`Anamnesis.sqrt_tau_support`. These hold for every overlap-agreeing datum, with
no support hypothesis supplied.

## Identity extensions

`Anamnesis.extA`, `Anamnesis.extB` and `Anamnesis.extC` place an operator on one
part of the right-associated tripartite index `ιA × ιB × ιC` by tensoring with
identities on the others: `extA Y = 1 ⊗ₖ Y`, `extB X = 1 ⊗ₖ (X ⊗ₖ 1)`, and
`extC X = Matrix.reindex (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) (X ⊗ₖ 1)`.
`extA` and `extB` are reindex-free; only `extC` carries the associator, in the
same direction as `traceC`. All three equations hold by `rfl`.

Each is a unital algebra homomorphism preserving the conjugate transpose, by
`extA_one`, `extB_one`, `extC_one`, `Anamnesis.extA_mul`, `extB_mul`, `extC_mul`,
and `extA_conjTranspose`, `extB_conjTranspose`, `extC_conjTranspose`, so the
operator products of the recovery formula are literal matrix products on the
tripartite index. The two relations `Anamnesis.extB_eq_extA` and
`Anamnesis.extB_eq_extC` write the middle extension through either of the other
two, which is how the recovery proof moves a factor past a partial trace.

The partial-trace laws are `Anamnesis.traceA_extA_mul_mul_extA`, which says
`traceA (extA Y * M * extA Y') = Y * traceA M * Y'`, and
`Anamnesis.traceC_extC_mul_mul_extC`, its mirror on the other factor. The single
extensions compute as `Anamnesis.traceA_extC` and `Anamnesis.traceC_extA`, and
the trace pairings are `Anamnesis.trace_extA_mul` and
`Anamnesis.trace_extC_mul`.

## Complete positivity and channels

`Anamnesis.ampliate ιE Φ` applies a `ℂ`-linear map
`Φ : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix ιD ιD ℂ` entrywise to the `ιE × ιE` blocks of a
matrix indexed by `ιE × ιB`. That is `id_E ⊗ Φ`, and `Anamnesis.ampliate_apply`
is the computation law:

```lean
ampliate ιE Φ M (e, d) (e', d') = Φ (Matrix.of fun b b' => M (e, b) (e', b')) d d'
```

`Anamnesis.IsCompletelyPositive Φ` is positivity after tensoring with the
identity on every finite ancilla, stated at `Fin k` to avoid a universe
parameter, exactly as mathlib's `CompletelyPositiveMap` does:

```lean
∀ (k : ℕ) (M : Matrix (Fin k × ιB) (Fin k × ιB) ℂ),
  M.PosSemidef → (ampliate (Fin k) Φ M).PosSemidef
```

`Anamnesis.IsCompletelyPositive.ampliate_posSemidef` upgrades this to an
arbitrary finite ancilla type, so the meaning is not restricted to `Fin k`, and
`IsCompletelyPositive.posSemidef` specializes it to positivity of the map itself.
Complete positivity is closed under composition and addition, by
`IsCompletelyPositive.comp` and `IsCompletelyPositive.add`.

`Anamnesis.IsChannel` is a structure with two fields: `cp`, the complete
positivity above, and `tp`, trace preservation `∀ M, (Φ M).trace = M.trace` on
every input matrix, not only on states. Channels compose, by `IsChannel.comp`,
and carry states to states, by `IsChannel.posSemidef`.

`Anamnesis.isCompletelyPositive_of_kraus` is the sufficient criterion: a map
presented as a finite sum of conjugations `X ↦ ∑ i, K i * X * (K i)ᴴ` is
completely positive. The three building blocks the recovery map is assembled from
each have their own criterion and their ampliation in closed form: conjugation
`Anamnesis.conjMap K X = K * X * Kᴴ`, with `isCompletelyPositive_conjMap` and
`Anamnesis.ampliate_conjMap`; identity extension
`Anamnesis.kroneckerOneMap ιC X = X ⊗ₖ 1`, with
`isCompletelyPositive_kroneckerOneMap` and `Anamnesis.ampliate_kroneckerOneMap`;
and the trace supplement `Anamnesis.traceSupplement Q τ X = Tr (Q X) • τ`, with
`isCompletelyPositive_traceSupplement`, `Anamnesis.ampliate_traceSupplement` and
`trace_traceSupplement`.

The bridge to mathlib is one-directional and lives in a leaf module that only the
manifest imports, since it is the one place where a norm is fixed on matrices.
`Anamnesis.cstarMatrix_nonneg_iff_posSemidef` supplies the fact mathlib does not
have, that the abstract C\*-algebra order of `CStarMatrix I I (Matrix J J ℂ)` is
positive semidefiniteness of the matrix flattened by
`Anamnesis.cstarMatrixStarAlgEquiv`. With it,
`Anamnesis.IsCompletelyPositive.toCompletelyPositiveMap` produces a term of
`Matrix ιB ιB ℂ →CP Matrix ιD ιD ℂ` with the same underlying function, by
`toCompletelyPositiveMap_apply`. The recovery construction uses the finite matrix
interface and does not import the bridge.

## The recovery operation

`Anamnesis.Theta` is the recovery operator, with the identity extensions
making the tensor placements explicit and the factors in the right-associated
order:

```text
Theta d = (1 ⊗ sqrt τ) (1 ⊗ γ^{-1/2} ⊗ 1) (sqrt σ ⊗ 1)
```

which in Lean is
`extA (sqrt d.tau.val) * extB (invSqrt (gammaIsHermitian d)) * extC (sqrt d.sigma.val)`,
by `rfl`. `Anamnesis.recover` is the state whose underlying matrix is
`Theta d * (Theta d)ᴴ`, by `Anamnesis.recover_val`.

Four laws hold for every overlap-agreeing datum, with no test and no
invertibility. `Anamnesis.recover_posSemidef` and `Anamnesis.recover_trace` are
positivity and unit trace, so `recover d` is a lawful state.
`Anamnesis.marginalBC_recover` says `marginalBC (recover d) = d.tau`; it replaces
the step of the sources that cancels `γ^{-1/2} γ γ^{-1/2}` against the identity,
using `sqrt_tau_support` instead. `Anamnesis.traceC_conjTranspose_mul_Theta` is
the mirrored law `traceC ((Theta d)ᴴ * Theta d) = d.sigma.val`. The return type of
`recover` carries positivity and unit trace only; it does not contain either
prescribed marginal equation.

Two `ℂ`-linear maps `Matrix ιB ιB ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ` accompany
the operator. `Anamnesis.petzCandidate` is the support-defined Petz expression
`R_d^0`, computed by `Anamnesis.petzCandidate_apply`:

```text
R_d^0(X) = sqrt τ ((γ^{-1/2} X γ^{-1/2}) ⊗ I_C) sqrt τ
```

`Anamnesis.petzChannel` is its full-channel extension `R_d`, computed by
`Anamnesis.petzChannel_apply`:

```text
R_d(X) = R_d^0(X) + Tr ((I_B - P_B) X) • τ
```

`Anamnesis.petzCandidate_isCompletelyPositive` is complete positivity of the
candidate, obtained by composing the three building blocks.
`Anamnesis.trace_petzCandidate` is the trace identity on the whole input algebra,
`Tr (R_d^0 X) = Tr (P_B X)`, which is why the candidate cannot simply be declared
trace preserving there. `Anamnesis.petzChannel_isChannel` says the extension is
completely positive and trace preserving on the full algebra.
`Anamnesis.petzChannel_eq_candidate_of_support` says the two maps agree whenever
`X = P_B X P_B`, and `Anamnesis.petzChannel_gamma` and
`Anamnesis.petzCandidate_gamma` are the calibration `R_d(γ) = R_d^0(γ) = τ`.
Recovery does not infer `τ` from `σ`; both are supplied by the datum.

The reconstruction is the channel output. `Anamnesis.ampliate_petzCandidate_sigma`
says `ampliate ιA (petzCandidate d) d.sigma.val = (recover d).val`, and
`Anamnesis.ampliate_petzChannel_sigma` says the supplement contributes nothing on
`σ`, which `sigma_support` makes true. `Anamnesis.recover_eq_channel_apply` is the
pair of equalities

```text
ampliate ιA R_d σ = ampliate ιA R_d^0 σ = (recover d).val
```

## The singular-support boundary certificate

The fair-bit datum of the classical control has a rank-deficient overlap, so it
exercises the branch that separates the two maps.
`Anamnesis.Models.gamma_fairDatum` computes its overlap state as the diagonal
matrix `diag (1, 0)` in the `false, true` order of `Bool`, and
`Anamnesis.Models.supportProj_fairDatum` computes the support projection as the
same matrix, a proper subprojection of the identity.
`Anamnesis.Models.gamma_fairDatum_not_posDef` records that the overlap is not
positive definite.

`Anamnesis.Models.outsideInput` is the complementary projector, onto `true`. It is
positive semidefinite, nonzero, and of unit trace, by `outsideInput_posSemidef`,
`outsideInput_ne_zero` and `trace_outsideInput`, so it is a lawful input state,
and `Anamnesis.Models.supportProj_mul_outsideInput` says its support misses the
overlap support entirely. On it the support formula returns zero, by
`Anamnesis.Models.petzCandidate_outsideInput`, while the full channel returns the
supplied `τ`, by `Anamnesis.Models.petzChannel_outsideInput`. The supplement is
therefore not cosmetic.

## Purity and the pure-marginal extension theorem

`Anamnesis.IsPure σ` says the matrix of `σ` is the rank-one operator
`Matrix.vecMulVec ψ (star ψ)` of some vector. Unit trace forces that vector to be
a unit vector, so no normalization hypothesis is carried in the definition; that
is `IsPure.exists_unit_vector`. `Anamnesis.IsPure.mul_self` says a pure state is
idempotent, the projection onto the line it names. `Density.ofVector` builds the
state of a unit vector, and `isPure_ofVector` says it is pure.

`Anamnesis.pure_extension_factors` is the extension theorem: if `marginalAB ρ = σ`
and `σ` is pure, then there is a state `ω` on `C` with

```lean
ρ.val = Matrix.reindex (Equiv.prodAssoc ιA ιB ιC) (Equiv.prodAssoc ιA ιB ιC)
  (σ.val ⊗ₖ ω.val)
```

The factorization is the conclusion, not a hypothesis: only positivity and unit
trace of `ρ` and purity of its `AB` marginal are used. The proof shows `ρ` is
supported on the range of the projection `V Vᴴ` of the isometry `c ↦ ψ ⊗ eᶜ`, by
the same positivity-plus-trace argument that gives the support containments, and
reads `ω` off as `Vᴴ ρ V`. `Anamnesis.marginalBC_of_pure_extension` adds the `BC`
marginal of such an extension, `traceLeft σ.val ⊗ₖ ω.val`.

## The Bell obstruction

`Anamnesis.Models.bellState` is the maximally entangled two-qubit state
`|Φ⁺⟩⟨Φ⁺|` of the vector `(|00⟩ + |11⟩)/√2` on `Fin 2 × Fin 2`, with entries
given by `Anamnesis.Models.bellState_val_apply`: the value `1/2` exactly on the
entries indexed by two diagonal pairs. It is pure, by
`Anamnesis.Models.isPure_bellState`, and both of its marginals are the maximally
mixed state `(1/2) • 1`, by `Anamnesis.Models.traceLeft_bellState` and
`traceRight_bellState`.

`Anamnesis.Models.bellDatum` supplies the Bell state as both observations, by
`bellDatum_sigma` and `bellDatum_tau`; its overlap observation is the maximally
mixed state, by `Anamnesis.Models.bellDatum_overlap`. It is a datum of the
production `Datum` type, so the overlap agreement holds.

Its completion fiber is nevertheless empty. `Models.not_exists_bell_joint` refutes
both prescribed marginal equations at once: the `AB` marginal is pure, so
`pure_extension_factors` writes any joint state as `|Φ⁺⟩⟨Φ⁺| ⊗ ω`, whose `BC`
marginal is `((1/2) • 1) ⊗ ω`, and that vanishes at the entry where the Bell state
has value `1/2`. `Anamnesis.Models.bell_completion_isEmpty` states the conclusion
as `IsEmpty (Completion bellDatum)`, and
`Anamnesis.Models.not_surjective_compare` and
`Anamnesis.Models.not_forall_overlap_completable` restate it as the failure of
surjectivity of `compare` at `Fin 2` and as the failure of overlap agreement to
supply a joint state. No monogamy slogan is invoked.

## Operational Markovness

`Anamnesis.Markov ρ` says that some channel rebuilds `ρ` from its own `AB`
observation:

```lean
∃ R : Matrix ιB ιB ℂ →ₗ[ℂ] Matrix (ιB × ιC) (ιB × ιC) ℂ,
  IsChannel R ∧ ampliate ιA R (marginalAB ρ).val = ρ.val
```

The channel is existentially quantified and is not part of the data, and the
predicate carries no algebraic test. `Anamnesis.markov_marginal_law` is the law,
not a field: any `R` with `ampliate ιA R (marginalAB ρ).val = ρ.val` satisfies
`R (marginalB ρ).val = (marginalBC ρ).val`. It follows from
`Anamnesis.traceLeft_ampliate`, the naturality square
`Tr_E ∘ (id_E ⊗ Φ) = Φ ∘ Tr_E`. `Anamnesis.markov_recover_of_marginalAB` says a
datum whose reconstruction carries the supplied `AB` observation reconstructs to
a Markov state, witnessed by the full recovery channel `petzChannel d` of the
previous section.

The channel bookkeeping the entropy route consumes is proved here.
`Anamnesis.ampliate_kronecker` computes an ampliation on a product,
`Anamnesis.ampliate_ampliate` identifies a twice-ampliated map with a single
ampliation by the product ancilla, and
`Anamnesis.IsCompletelyPositive.ampliate` and `Anamnesis.IsChannel.ampliate`
carry complete positivity and the channel property along an ampliation by an
arbitrary finite ancilla.

The partial traces are channels. `Anamnesis.isChannel_traceRightₗ` and
`Anamnesis.isChannel_traceLeftₗ` are the binary statements, and
`Anamnesis.isChannel_traceAₗ` and `Anamnesis.isChannel_traceCₗ` the tripartite
ones, for the bundled `ℂ`-linear maps `Anamnesis.traceAₗ` and
`Anamnesis.traceCₗ`, which compute as `traceA` and `traceC` by
`traceAₗ_apply` and `traceCₗ_apply`. Complete positivity is proved by exhibiting
each ampliation as a partial trace of a reindexed matrix, not through a Kraus
decomposition.

## Entropy

`Anamnesis.vonNeumannEntropy` is spectral, with eigenvalues counted with
multiplicity, natural logarithms, and the convention `0 log 0 = 0`:

```lean
vonNeumannEntropy ρ = ∑ i, Real.negMulLog (ρ.isHermitian.eigenvalues i)
```

The convention is mathlib's `Real.negMulLog_zero` and needs no side agreement.
The eigenvalue bounds are `Anamnesis.Density.eigenvalues_nonneg` from positive
semidefiniteness, `Anamnesis.Density.sum_eigenvalues` from unit trace, and
`Anamnesis.Density.eigenvalues_le_one` from the two together; they give
`Anamnesis.vonNeumannEntropy_nonneg`. `Anamnesis.matLog` is the continuous
functional calculus of `Real.log`, so `log 0 = 0`, and
`Anamnesis.vonNeumannEntropy_eq_neg_trace` is the trace form
`S(ρ) = -Tr (ρ log ρ)`. A pure state has zero entropy, by
`Anamnesis.vonNeumannEntropy_of_isPure`, and reindexing preserves entropy,
by `Anamnesis.vonNeumannEntropy_submatrix_equiv`.

`Anamnesis.cmi` is conditional mutual information, built from the joint state
and its actual `AB`, `BC`, and `B` marginals:

```lean
cmi ρ = vonNeumannEntropy (marginalAB ρ) + vonNeumannEntropy (marginalBC ρ)
  - vonNeumannEntropy (marginalB ρ) - vonNeumannEntropy ρ
```

`Anamnesis.relEntropy ρ σ` is the trace expression
`(ρ * (matLog ρ - matLog σ)).trace.re`, a real number for every pair of
matrices. On positive semidefinite pairs with `SuppLE ρ σ`, it is finite
Umegaki relative entropy. There is no `EReal` or `ℝ≥0∞` encoding. Monotonicity
and canonical recovery require positivity and support inclusion explicitly;
algebraic identities can hold more generally. For example, `relEntropy_self`
vanishes on every equal pair of matrices.

The spectral pairing formula is proved through the transition weights
`Anamnesis.overlapWeight hρ hσ i j = |⟨u_i, v_j⟩|²` between the two eigenbases.
They are doubly stochastic, by `Anamnesis.sum_overlapWeight_left` and
`Anamnesis.sum_overlapWeight_right`; they diagonalize every trace pairing of two
functional calculi, by `Anamnesis.trace_cfc_mul_cfc`; and they vanish across a
support inclusion, by `Anamnesis.overlapWeight_eq_zero`, which needs
`ρ * supportProj hσ = ρ`. The consequence is
`Anamnesis.relEntropy_eq_sum`, for positive semidefinite `ρ` and `σ`:

```lean
relEntropy ρ σ = ∑ i, ∑ j, overlapWeight hρ hσ i j
  * (hρ.eigenvalues i * (Real.log (hρ.eigenvalues i) - Real.log (hσ.eigenvalues j)))
```

The identity itself is unconditional; support inclusion is what makes the
right-hand side the intended finite quantity, since it kills exactly the terms
where the second logarithm would be a logarithm of zero.

## Support inclusion

`Anamnesis.SuppLE ρ σ` is `supp ρ ⊆ supp σ` written as kernel inclusion, with no
reference to a subspace:

```lean
SuppLE ρ σ = ∀ v, σ *ᵥ v = 0 → ρ *ᵥ v = 0
```

For Hermitian `σ` it is the algebraic condition `ρ * supportProj hσ = ρ`, by
`Anamnesis.suppLE_iff_mul_supportProj`, and for Hermitian `ρ` the mirrored
`supportProj hσ * ρ = ρ` follows, by `Anamnesis.SuppLE.supportProj_mul`. It is
inclusion of the support projections in the Loewner order, by
`Anamnesis.SuppLE.supportProj_le`. `Anamnesis.SuppLE.exists_le_smul` upgrades it
to Loewner domination: for positive semidefinite `ρ` and `σ` there is a `c ≥ 0`
with `c • σ - ρ` positive semidefinite. That domination is what makes
`Anamnesis.SuppLE.map` true: support inclusion transfers along any linear map
sending positive semidefinite matrices to positive semidefinite matrices, which
is all a channel is used for here.

The two spectral operators split across a Kronecker product, by
`Anamnesis.supportProj_kronecker` and `Anamnesis.invSqrt_kronecker` for positive
semidefinite factors, and commute with reindexing along an equivalence, by
`Anamnesis.supportProj_submatrix_equiv` and
`Anamnesis.invSqrt_submatrix_equiv`. Support inclusion itself is stable under
both, by `Anamnesis.suppLE_kronecker` and `Anamnesis.suppLE_submatrix_equiv`.
`Anamnesis.suppLE_kronecker_marginals` places a positive semidefinite matrix on
a product inside the product of the supports of its two marginals; it is the
single lemma behind every reference-state support hypothesis below.

`Anamnesis.cfc_unitary_conj_diagonal` evaluates the continuous functional
calculus through an arbitrary unitary diagonalization rather than the canonical
one, by Lagrange interpolation on the finite real spectrum.
`Anamnesis.cfc_diagonal` and `Anamnesis.cfc_kronecker` are its two
specializations, and the second is what computes a function of a Kronecker
product on the product eigenbasis.

## Adjoints, Schwarz maps, and the Petz map

`Anamnesis.hsInner X Y = Tr (Xᴴ Y)` is the Hilbert–Schmidt pairing and
`Anamnesis.vec` is the vectorization `X ↦ fun (i, j) => X i j`, an isometry for
it. `Anamnesis.vecOf` is the matrix of a linear map on matrices in the standard
basis, and `Anamnesis.hsAdjoint Φ` is the Hilbert–Schmidt adjoint, characterized
by `Anamnesis.hsInner_hsAdjoint`, `⟨Φ† Y, X⟩ = ⟨Y, Φ X⟩`, unique with that
property by `Anamnesis.hsAdjoint_unique`, and represented by the conjugate
transpose of `vecOf` by `Anamnesis.vecOf_hsAdjoint`.

`Anamnesis.hsAdjoint_one_iff` says unitality of the adjoint is exactly trace
preservation of the map, so the adjoint of a channel is unital.
`Anamnesis.hsAdjoint_posSemidef` transfers positivity to the adjoint and
`Anamnesis.IsCompletelyPositive.hsAdjoint` transfers complete positivity, both
without extracting a Kraus family, by way of
`Anamnesis.ampliate_hsAdjoint`, `(id_E ⊗ Φ)† = id_E ⊗ Φ†`.
`Anamnesis.kadison_schwarz` is the inequality
`Ψ(Yᴴ Y) - Ψ(Y)ᴴ Ψ(Y) ≥ 0` for a unital 2-positive `Ψ`, and
`Anamnesis.IsChannel.hsAdjoint_schwarz` is its consequence for the adjoint of a
channel, with `Anamnesis.IsChannel.hsAdjoint_schwarz'` the mirrored order. The
adjoints of the two binary partial traces are the identity extensions, by
`Anamnesis.hsAdjoint_traceRightₗ` and `Anamnesis.hsAdjoint_traceLeftₗ_apply`.

`Anamnesis.petzMap Φ σ hΦσ` is the Petz map of `Φ` at the reference state `σ`,
computed by `Anamnesis.petzMap_apply`:

```text
Φ*_σ(Y) = σ^{1/2} Φ†(( Φσ)^{-1/2} Y (Φσ)^{-1/2}) σ^{1/2}
```

with the pseudo-inverse square root of the support layer, so no invertibility of
`Φ σ` is required. It is completely positive whenever `Φ` is, by
`Anamnesis.petzMap_isCompletelyPositive`, and it fixes every positive
semidefinite reference under a channel, by `Anamnesis.petzMap_map_self`. The one
ingredient of that fixed point is
`Anamnesis.IsChannel.hsAdjoint_supportProj_mul_sqrt`,
`Φ†((Φσ)^0) σ^{1/2} = σ^{1/2}`, which holds because `Φ` preserves the trace.

## Monotonicity of relative entropy and canonical recovery

The route is one inequality between two quadratic forms on the Hilbert–Schmidt
space, together with the case where it vanishes. `Anamnesis.Delta hσ ρ` is the
relative modular operator `Z ↦ ρ Z σ⁻¹`, which on the vectorized space is the
ordinary Kronecker matrix `ρ ⊗ₖ (pinv hσ)ᵀ` with `Anamnesis.pinv` the spectral
pseudo-inverse; it is positive semidefinite with no invertibility hypothesis, by
`Anamnesis.Delta_posSemidef`. `Anamnesis.contraction Φ σ hΦσ` is the matrix of
`X ↦ Φ†(X (Φσ)^{-1/2}) σ^{1/2}`. Trace preservation, not invertibility of
`Φ σ`, gives `Anamnesis.contraction_mulVec_vec_sqrt`,
`V (Φσ)^{1/2} = σ^{1/2}`, and
`Anamnesis.conjTranspose_contraction_mulVec_vec_sqrt`, `Vᴴ σ^{1/2} = (Φσ)^{1/2}`.
Kadison–Schwarz gives `Anamnesis.contraction_contractive`, `Vᴴ V ≤ 1`, and
`Anamnesis.posSemidef_Delta_sub_conj`, `Vᴴ Δ V ≤ Δ'`, for a pair with support
inclusion. `Anamnesis.posSemidef_resolvent_jensen` is the operator Jensen
inequality for the resolvent family `φ_t(x) = -x/(x + t)` at a contraction,

```text
t (Vᴴ X V + t)⁻¹ ≤ t Vᴴ (X + t)⁻¹ V + (1 - Vᴴ V),
```

proved from Cauchy–Schwarz for the form of a positive semidefinite matrix rather
than imported in general form. The additive defect is `φ_t(0) = 0` at work, and
it is load-bearing: `Anamnesis.exists_not_posSemidef_resolvent_jensen_of_no_defect`
is the formal witness that dropping it makes the inequality false for
`x ↦ (x + t)⁻¹`, which does not vanish at `0`.
`Anamnesis.posSemidef_inv_sub_inv` is antitonicity of the inverse, and the two
combine in `Anamnesis.posSemidef_resolvent_compare`.

`Anamnesis.integral_logKernel` is the scalar identity
`a (log a - log b) = ∫_0^∞ a (a - b) / ((1 + t)(a + b t)) dt` for `a, b ≥ 0` with
`a ≠ 0 → b ≠ 0`; the combined kernel is `O(t⁻²)` at infinity, whereas the two
pieces it is the difference of are only `O(t⁻¹)`, so they may not be integrated
apart. Summing it against the overlap weights and identifying the result with
the resolvent form `Anamnesis.resolventForm` gives
`Anamnesis.relEntropy_eq_integral`, a single ordinary scalar integral with no
operator-valued integral anywhere. Monotonicity of the resolvent form under a
channel is `Anamnesis.resolventForm_map_le`, and integrating it is
`Anamnesis.relEntropy_map_le`:

```lean
relEntropy (Φ ρ) (Φ σ) ≤ relEntropy ρ σ
```

for `IsChannel Φ`, positive semidefinite `ρ` and `σ`, and `SuppLE ρ σ`.

In the equality case the difference of the two integrands is nonnegative and has
zero integral, so `Anamnesis.resolventForm_eq_of_relEntropy_eq` recovers equality
of the resolvent forms at every `t > 0`, and
`Anamnesis.resolvent_transfer_of_relEntropy_eq` turns each of those scalar
equalities into the operator identity
`Vᴴ (Δ + t)⁻¹ σ^{1/2} = (Δ' + t)⁻¹ (Φσ)^{1/2}`. Because `Δ` and `Δ'` are
matrices their spectra are finite, so
`Anamnesis.eq_zero_of_forall_sum_inv_add_smul` separates that family into the
individual spectral projections; the contraction transfers each of them, the
square-root function on the finite spectral set gives
`Φ†((Φρ)^{1/2} (Φσ)^{-1/2}) σ^{1/2} = ρ^{1/2}`, and the Schwarz defect of the
compressed adjoint at that one element is annihilated by a trace identity. The
conclusion is `Anamnesis.petzMap_apply_eq_of_relEntropy_eq`:

```lean
relEntropy (Φ ρ) (Φ σ) = relEntropy ρ σ → petzMap Φ σ hΦσ (Φ ρ) = ρ
```

again for `IsChannel Φ`, positive semidefinite `ρ` and `σ`, and `SuppLE ρ σ`. No
invertibility, no limit of faithful states, no Kraus or Stinespring
decomposition, and no analytic continuation is used at any step.

## The partial-trace specialization

The adjoints of the two tripartite partial traces are the identity extensions,
by `Anamnesis.hsAdjoint_traceCₗ_apply`, `(Tr_C)† Y = extC Y`, and
`Anamnesis.hsAdjoint_traceAₗ_apply`, `(Tr_A)† Y = extA Y`.

At the reference state `ρ_A ⊗ ρ_BC` the Petz map of `Tr_C`, applied to the `AB`
marginal, is the reconstruction of the state's own datum:
`Anamnesis.petzMap_traceC_apply_marginalAB` says it equals `(recover (compare ρ)).val`,
that is `Θ_d Θ_dᴴ`. The reference splits as a Kronecker product, so its square
root and pseudo-inverse square root split by `sqrt_kronecker` and
`invSqrt_kronecker`, and the `A` leg cancels to the support projection `P_A`,
which acts as an identity on `extC (marginalAB ρ)` by
`Anamnesis.extC_supportProj_containment`. That containment, not a cancellation
of `ρ_A^{1/2} ρ_A^{-1/2}` to the identity, is what discharges a singular `ρ_A`.

`Anamnesis.petzMap_traceA_apply_marginalBC` is the mirrored order `C — B — A`:
at the reference state `ρ_AB ⊗ ρ_C` the Petz map of `Tr_A`, applied to the `BC`
marginal, is `(Theta (compare ρ))ᴴ * Theta (compare ρ)`, with the `C` leg
cancelling to `P_C` by `Anamnesis.extA_supportProj_containment`.

The two reference states are stable under the corresponding partial traces, by
`Anamnesis.traceC_marginalA_kronecker_marginalBC` and
`Anamnesis.traceA_reindex_marginalAB_kronecker_marginalC`, which is what makes
the images of the two pairs the pairs of the smaller order.

## Strong subadditivity and the entropic bridge

`Anamnesis.matLog_kronecker` computes `log (A ⊗ B)` as
`(log A ⊗ 1 + 1 ⊗ log B)` compressed to `supportProj hA ⊗ supportProj hB`, for
positive semidefinite `A` and `B`, and
`Anamnesis.trace_mul_matLog_kronecker` turns the resulting trace pairing into the
two marginal pairings for a state supported under the product. The consequence is
`Anamnesis.relEntropy_marginal_kronecker`, `S(ρ ‖ ρ_L ⊗ ρ_R) = S(ρ_L) + S(ρ_R) - S(ρ)`,
and applying it in the two tensor orders gives
`Anamnesis.cmi_eq_relEntropy_sub` and `Anamnesis.cmi_eq_relEntropy_sub'`: the
same number `cmi ρ` is the monotonicity gap of `Tr_C` at
`(ρ, ρ_A ⊗ ρ_BC)` and the monotonicity gap of `Tr_A` at `(ρ, ρ_AB ⊗ ρ_C)`. The
support hypotheses are `Anamnesis.suppLE_marginalA_kronecker_marginalBC`,
`Anamnesis.suppLE_marginalAB`,
`Anamnesis.suppLE_reindex_marginalAB_kronecker_marginalC` and
`Anamnesis.suppLE_marginalBC`, all instances of `suppLE_kronecker_marginals`.

`Anamnesis.cmi_nonneg` is strong subadditivity, `0 ≤ cmi ρ` for every joint
state. It is monotonicity of relative entropy under the channel `Tr_C` at that
pair, and nothing else: no Lieb concavity, no operator integral representation of
`-log`.

`Anamnesis.Markov.cmi_eq_zero` runs the same theorem along a witnessing recovery
channel in the opposite direction, using `IsChannel.ampliate` and the marginal
law, giving `cmi ρ ≤ 0`. The converse uses canonical Petz recovery. Vanishing
`cmi` is equality in monotonicity under `Tr_C`, so
`Anamnesis.recover_compare_of_cmi_eq_zero` gives `recover (compare ρ) = ρ`, and
equality under `Tr_A` gives the mirrored
`Anamnesis.conjTranspose_mul_Theta_compare_of_cmi_eq_zero`,
`(Theta (compare ρ))ᴴ * Theta (compare ρ) = ρ.val`. The two together are
`Anamnesis.isStarNormal_Theta_compare_of_cmi_eq_zero`, and the first alone gives
`Anamnesis.markov_of_cmi_eq_zero`, with `petzChannel (compare ρ)` as the witness.
The bridge is `Anamnesis.markov_iff_cmi_eq_zero`:

```lean
Markov ρ ↔ cmi ρ = 0
```

## The Markov completion criterion

`Anamnesis.marginalAB_recover_iff_isStarNormal` is the conditional `AB` marginal
law, for every overlap-agreeing datum:

```lean
marginalAB (recover d) = d.sigma ↔ IsStarNormal (Theta d)
```

The reverse direction is algebraic, from the unconditional
`traceC ((Theta d)ᴴ * Theta d) = d.sigma.val`. The forward direction uses both
canonical recovery orders: the hypothesis makes `recover d` a completion of `d`
and an operational Markov state, and the two orders then supply
`Theta_d Theta_dᴴ = recover d = Theta_dᴴ Theta_d`. A zero partial trace of an
arbitrary commutator does not imply normality, and none is used.

`Anamnesis.compare_recover` and `Anamnesis.recover_compare` are the two round
trips, `compare (recover d) = d` when `Theta d` is normal and
`recover (compare ρ) = ρ` when `ρ` is Markov, and `Anamnesis.markov_recover`
says a normal datum reconstructs to a Markov state.

`Anamnesis.MarkovCompletion d` is `{ρ : Completion d // Markov ρ.val}`, the
Markov subtype of the actual completion fiber. Every one of its elements is the
reconstruction, by `Anamnesis.markovCompletion_val_eq_recover`, so
`Anamnesis.markovCompletion_subsingleton` holds unconditionally: a datum has at
most one Markov completion, whether or not it has one. It has one exactly under
the normality test, by
`Anamnesis.markovCompletion_nonempty_iff_isStarNormal`, and exactly one by
`Anamnesis.nonempty_unique_markovCompletion_iff`.
`Anamnesis.exists_markov_completion_iff` is the pointwise form,

```lean
(∃ ρ, compare ρ = d ∧ Markov ρ) ↔ IsStarNormal (Theta d)
```

and `Anamnesis.markovEquiv` packages it as an equivalence between Markov joint
states and data with a normal recovery operator, whose forward map is the actual
comparison and whose inverse is the actual reconstruction, by
`markovEquiv_apply_coe` and `markovEquiv_symm_apply_coe`. Equality throughout is
equality of matrices.

Failure of the test says that no Markov completion exists. It says nothing about
the ordinary completion fiber, which the W datum below shows can be nonempty.

## The entropy gap

For a datum with `IsStarNormal (Theta d)` and any `ρ : Completion d`, that is
over the whole ordinary completion fiber and not only its Markov subtype, three
statements hold. `Anamnesis.entropy_gap` is the exact law

```lean
vonNeumannEntropy (recover d) - vonNeumannEntropy ρ.val = cmi ρ.val
```

`Anamnesis.entropy_le_recover` is the maximum property
`vonNeumannEntropy ρ.val ≤ vonNeumannEntropy (recover d)`, from the gap and
`cmi_nonneg`, and `Anamnesis.entropy_eq_recover_iff` is the equality case,
`vonNeumannEntropy ρ.val = vonNeumannEntropy (recover d) ↔ ρ.val = recover d`,
from the gap, the entropic bridge and Markov-fiber uniqueness. The gap itself
rests on `Anamnesis.cmi_recover`, `cmi (recover d) = 0`, and on the observation
that over a fixed fiber `cmi` depends on the joint state only through its own
entropy. No optimization algorithm appears.

## The W-state separation

`Anamnesis.Models.wState` is the three-qubit W state `|W⟩⟨W|` of the vector
`(|001⟩ + |010⟩ + |100⟩)/√3` on `Fin 2 × Fin 2 × Fin 2`, pure by
`Anamnesis.Models.isPure_wState`. Its two supplied observations are the same
two-qubit state, `Anamnesis.Models.wMarginal`, with value `1/3` at `(00, 00)` and
on the `01, 10` block and `0` elsewhere; that is
`Anamnesis.Models.marginalAB_wState` and `marginalBC_wState`. So
`Anamnesis.Models.wDatum` is a datum of the production `Datum` type and
`Anamnesis.Models.compare_wState` says `compare wState = wDatum`, hence
`Anamnesis.Models.nonempty_completion_wDatum`: the fiber contains the W state.

The certificate is read off the production definitions. The overlap state is
`Anamnesis.Models.gamma_wDatum`, `diag (2/3, 1/3)`; the production `sqrt` of the
common observation is `Anamnesis.Models.sqrt_wMarginal`, with `√3/3` at
`(00, 00)` and `√6/6` on the `01, 10` block; and the production `invSqrt` of the
overlap state is `Anamnesis.Models.invSqrt_gamma_wDatum`, `diag (√6/2, √3)`.
Substituting them into `Theta` gives the two exact entries,
`Anamnesis.Models.Theta_mul_conjTranspose_wDatum_001`:

```text
(Theta wDatum * (Theta wDatum)ᴴ) 001 001 = 1/4
```

and `Anamnesis.Models.conjTranspose_mul_Theta_wDatum_001`:

```text
((Theta wDatum)ᴴ * Theta wDatum) 001 001 = 1/6
```

The two disagree, so `Anamnesis.Models.not_isStarNormal_Theta_wDatum` holds.
With the criterion, `Anamnesis.Models.w_markovCompletion_isEmpty` empties the
Markov subfiber and `Anamnesis.Models.w_separation` states the separation,

```lean
Nonempty (Completion wDatum) ∧ IsEmpty (MarkovCompletion wDatum)
```

`Anamnesis.Models.not_markov_wState` and
`Anamnesis.Models.cmi_wState_ne_zero` are the same failure seen at the W state
itself.

## The diagonal specialization

On diagonal data the quantum theory reduces to the classical one, at arbitrary
finite indices and with the zero-mass branch included. The overlap state of an
embedded classical datum is diagonal, by `Anamnesis.gamma_diagonalDatum`, and so
is the recovery operator, by `Anamnesis.Theta_diagonalDatum`, whose entry at
`(a, b, c)` is

```text
√(p_BC(b,c)) · (if 0 < p_B(b) then (√(p_B(b)))⁻¹ else 0) · √(p_AB(a,b))
```

the gluing formula before squaring, with the same branch on vanishing overlap
mass that `glue_apply` takes.

Four theorems close the specialization.
`Anamnesis.recover_diagonalDatum` says the quantum reconstruction is the
embedded classical gluing,

```lean
recover (diagonalDatum d) = diagonalEmbed (glue d)
```

for every classical datum, so the singular branch of `invSqrt` reproduces the
zero-mass branch of `glue` rather than losing mass.
`Anamnesis.isStarNormal_Theta_diagonalDatum` says every embedded classical datum
passes the normality test, since a diagonal matrix commutes with its conjugate
transpose. `Anamnesis.condIndep_iff_markov_diagonalEmbed` is the bridge between
the classical and the operational predicate,

```lean
CondIndep p ↔ Markov (diagonalEmbed p)
```

for every joint distribution, with the actual marginals on both sides and no
full-support hypothesis; the forward direction runs through
`Anamnesis.markov_diagonalEmbed_glue` and `glue_compare_of_condIndep`, and the
reverse through `Markov.recover_compare`,
`Anamnesis.recover_compare_diagonalEmbed` and injectivity of the embedding.
`Anamnesis.vonNeumannEntropy_diagonalEmbed` is the scalar calibration

```lean
vonNeumannEntropy (diagonalEmbed p) = ∑ i, Real.negMulLog (p.val i)
```

which identifies the spectral definition with finite Shannon entropy, zeros
included: `Real.negMulLog_zero` is the same `0 log 0 = 0` convention on both
sides. Distribution entries are nonnegative by definition; no strict-positivity
hypothesis is required.
`Anamnesis.cmi_diagonalEmbed_eq_zero_iff` records the consequence that
conditional mutual information of a diagonal state vanishes exactly on
conditionally independent distributions.

## Transport under local unitaries

`Anamnesis.conjDensity U ρ` is `U ρ U*` for `U : Matrix.unitaryGroup ι ℂ`, a
state again with no hypothesis beyond unitarity, and
`Anamnesis.conjDensityEquiv` is the resulting equivalence of `Density ι` with
itself. `Anamnesis.pairUnitary` is the Kronecker product of two unitaries as a
unitary, `Anamnesis.localUnitary U V W` is `U ⊗ (V ⊗ W)` on the joint index by
`localUnitary_coe`, and `Anamnesis.conjLocal U V W` is conjugation of a joint
state by it. `Anamnesis.conjDatum U V W` is the matching action on data, sending
`σ` to `(U ⊗ V) σ (U ⊗ V)*` and `τ` to `(V ⊗ W) τ (V ⊗ W)*`; it is Amalgam's
`Function.Pullback.congr` of the three conjugations, by
`Anamnesis.conjDatum_eq_congr`, so the overlap equation is transported rather
than reproved.

The marginal squares commute. `Anamnesis.traceLeftDensity_conjDensity` and
`traceRightDensity_conjDensity` are the binary statements, and
`Anamnesis.marginalAB_conjLocal`, `marginalBC_conjLocal` and
`marginalB_conjLocal` the tripartite ones. The comparison square is
`Anamnesis.compare_conjLocal`,

```lean
compare (conjLocal U V W ρ) = conjDatum U V W (compare ρ)
```

obtained from Amalgam's `Function.Pullback.congr_lift`.

`Anamnesis.Theta_conjDatum` says the recovery operator transforms by the same
joint conjugation,
`Theta (conjDatum U V W d) = (U ⊗ V ⊗ W) (Theta d) (U ⊗ V ⊗ W)*`, which needs
`sqrt` and `invSqrt` to commute with unitary conjugation
(`Anamnesis.sqrt_conj` and `Anamnesis.invSqrt_conj`, both through
`Anamnesis.cfc_unitary_conj`). Hence
`Anamnesis.isStarNormal_Theta_conjDatum_iff` is the invariance of the test in
both directions,

```lean
IsStarNormal (Theta (conjDatum U V W d)) ↔ IsStarNormal (Theta d)
```

and `Anamnesis.recover_conjDatum` says
`recover (conjDatum U V W d) = conjLocal U V W (recover d)` for every datum,
including data failing the test.

The invariants follow. `Anamnesis.vonNeumannEntropy_conjDensity` is entropy
invariance, proved through `Anamnesis.charpoly_conj` and
`Matrix.IsHermitian.roots_charpoly_eq_eigenvalues` rather than by exhibiting an
eigenvector correspondence. `Anamnesis.cmi_conjLocal` applies it at the four
states of the definition, and `Anamnesis.markov_conjLocal_iff` is invariance of
the operational predicate, through the entropic bridge.

The fibers transport. `Anamnesis.completionCongr U V W d` is Amalgam's
`Function.Pullback.fiberLiftCongr`, an equivalence
`Completion d ≃ Completion (conjDatum U V W d)` whose action on underlying
states is `conjLocal U V W`, by `completionCongr_apply_coe`, which holds by
`rfl`. `Anamnesis.markovCompletionCongr` restricts it to the Markov subfibers,
and `Anamnesis.markovEquiv_conjLocal` is naturality of the closing equivalence:
transporting a Markov state and then comparing gives the transported datum.
`Anamnesis.conjLocal_conjLocal_inv` and `Anamnesis.conjDatum_conjDatum_inv`
supply the inverse action from the group inverse in `Matrix.unitaryGroup`.

## Transport under relabelling

`Anamnesis.reindexDensity e ρ` moves the entry at `(i, j)` to `(e i, e j)` along
an equivalence `e : ι ≃ κ` of finite index types, with
`Anamnesis.reindexDensityEquiv` the resulting equivalence of state types.
`Anamnesis.localEquiv eA eB eC` is `Equiv.prodCongr eA (Equiv.prodCongr eB eC)`
on the joint index, `Anamnesis.reindexLocal` the induced action on joint states,
and `Anamnesis.reindexDatum` the action on data, again Amalgam's
`Function.Pullback.congr`.

The same six squares commute:
`Anamnesis.traceLeftDensity_reindexDensity` and
`traceRightDensity_reindexDensity`, then
`Anamnesis.marginalAB_reindexLocal`, `marginalBC_reindexLocal`,
`marginalB_reindexLocal`, and the comparison square
`Anamnesis.compare_reindexLocal`,

```lean
compare (reindexLocal eA eB eC ρ) = reindexDatum eA eB eC (compare ρ)
```

`Anamnesis.gamma_reindexDatum` and `Anamnesis.Theta_reindexDatum` carry the
overlap state and the recovery operator through the relabelling, the second by
`sqrt_submatrix_equiv` and `Anamnesis.invSqrt_reindex_of_eq` together with the
reindexing laws `Anamnesis.reindex_extA`, `reindex_extB` and `reindex_extC` of
the three identity extensions. `Anamnesis.isStarNormal_Theta_reindexDatum_iff`
is invariance of the test in both directions, and
`Anamnesis.recover_reindexDatum` says
`recover (reindexDatum eA eB eC d) = reindexLocal eA eB eC (recover d)` for
every datum. `Anamnesis.vonNeumannEntropy_reindexDensity`,
`Anamnesis.cmi_reindexLocal` and `Anamnesis.markov_reindexLocal_iff` are the
three invariants, and `Anamnesis.completionReindex`,
`Anamnesis.markovCompletionReindex` and `Anamnesis.markovEquiv_reindexLocal` the
fiber transport, the Markov-fiber restriction, and naturality of the closing
equivalence. `Anamnesis.reindexDatum_symm_reindexDatum` supplies the inverse
action along `e.symm`.

Together these two sections say why matrices over finite index types cover the
Hilbert-space statement of the problem. A finite-dimensional complex Hilbert
space admits an orthonormal basis, and a choice of one identifies its operators
with matrices over a finite index type; any two orthonormal bases of the same
space are related by a unitary, and any two index types used to enumerate one
basis are related by an equivalence. Under these changes the datum, comparison
and reconstruction transport consistently; normality, operational Markovness
and conditional mutual information are invariant. The two completion fibers
transport by equivalences, and `markovEquiv` commutes with those actions. These
core reconstruction statements therefore describe the operators independently
of the coordinates used to write them, for the fixed subsystem decomposition
into `A`, `B` and `C`.

## The fair-bit controls

The fair-bit datum carries both remaining controls. Its overlap is
rank-deficient, `Anamnesis.Models.gamma_fairDatum` being `diag (1, 0)`, so the
constant value of `B` sits inside a two-element index and the support branch is
exercised rather than avoided.

Control 3 is reconstruction on that datum.
`Anamnesis.Models.recover_fairDatum` exhibits the recovered state as the
diagonal independent joint, `recover fairDatum = diagonalEmbed indep`;
`Anamnesis.Models.isStarNormal_Theta_fairDatum` says the datum passes the test
even though `Anamnesis.Models.gamma_fairDatum_not_posDef` says its overlap is
not positive definite. Both actual marginal laws hold, by
`Anamnesis.Models.marginalAB_recover_fairDatum` and
`marginalBC_recover_fairDatum`; the recovered state is operationally Markov, by
`Anamnesis.Models.markov_recover_fairDatum`; and it is the only Markov
completion, by `Anamnesis.Models.fair_markovCompletion_unique`, which proves
`Nonempty (Unique (MarkovCompletion fairDatum))`. `Anamnesis.Models.fair_control` conjoins
the seven.

The support branch stays visible in that account.
`Anamnesis.Models.fair_support_branch` conjoins the four facts that make the
supplement load-bearing on this very datum: `outsideInput` is nonzero, has unit
trace, is annihilated by the support formula
(`Models.petzCandidate_outsideInput`), and is sent to the supplied `τ` by the
full channel (`Models.petzChannel_outsideInput`).

Control 4 is the selection statement. The independent joint is Markov, by
`Anamnesis.Models.markov_diagonalEmbed_indep` through the diagonal bridge and
`condIndep_indep`; the correlated joint is not, by
`Anamnesis.Models.not_markov_diagonalEmbed_corr`, with
`Anamnesis.Models.cmi_diagonalEmbed_corr_ne_zero` the same failure in entropic
form. The two supply the same observations, by
`Models.compare_diagonal_indep_eq_corr`, and are distinct states, by
`Models.diagonalEmbed_indep_ne_corr`. Reconstruction from the correlated joint's
own observations returns the independent one, by
`Anamnesis.Models.recover_compare_diagonalEmbed_corr`, and
`Anamnesis.Models.fair_selection` conjoins the five. A unique Markov completion
is therefore not a claim to have identified the joint state that produced the
observations.

## The cat family

`Anamnesis.Models.catState p`, for `p : unitInterval`, is the pure three-qubit
state of `√p |000⟩ + √(1 - p) |111⟩` on `Bool × Bool × Bool`, with `false` the
first basis vector; it is pure by `Anamnesis.Models.isPure_catState`. Both of
its supplied observations are diagonal, and they are those of the dephased
mixture `Anamnesis.Models.catDist p`, weight `p` at `000` and `1 - p` at `111`:
`Anamnesis.Models.compare_catState` is

```lean
compare (catState p) = compare (diagonalEmbed (catDist p))
```

so the diagonal specialization carries the rest. The datum
`Anamnesis.Models.catDatum p` passes the normality test, by
`Anamnesis.Models.isStarNormal_Theta_catDatum`; its reconstruction is the
dephased mixture, by `Anamnesis.Models.recover_catDatum`; and that is its only
Markov completion, by `Anamnesis.Models.cat_markovCompletion_unique`. The
overlap state is `diag (p, 1 - p)`, of full rank for `0 < p < 1` and rank one at
the endpoints, which the same statements cover.

`Anamnesis.Models.cmi_catState` is `cmi (catState p) = Real.binEntropy p`, the
binary Shannon entropy in natural logarithm, since the cat is pure and its
`AB`, `BC` and `B` marginals all have spectrum `(p, 1 - p)`. Hence
`Anamnesis.Models.markov_catState_iff`: the cat is Markov exactly when `p = 0`
or `p = 1`, and `Anamnesis.Models.recover_catDatum_eq_iff` says reconstruction
returns it exactly then. For every `0 < p < 1` the reconstruction is a different
state, `Anamnesis.Models.recover_catDatum_ne`. Its overlap with the cat vector is
`Anamnesis.Models.catVector_recover_catVector`,

```text
⟨ψ_p| recover (catDatum p) |ψ_p⟩ = p² + (1 - p)²
```

with the trace-pairing form `Anamnesis.Models.trace_recover_mul_catState`.
`Anamnesis.Models.cat_selection` conjoins the comparison, normality,
reconstruction, Markovness of the reconstruction and non-Markovness of the cat,
their distinctness, the entropy, and the overlap, for `0 < p < 1`.

At `p = 1/2`, `Anamnesis.Models.ghzState` is the GHZ state, with amplitude
`1/√2` on `000` and `111` by `Anamnesis.Models.catVector_catHalf`.
`Anamnesis.Models.cmi_ghzState` gives `cmi ghzState = Real.log 2`,
`Anamnesis.Models.not_markov_ghzState` the failure of Markovness, and
`Anamnesis.Models.recover_ghz` the even mixture of `000` and `111` with overlap
`1/2`.

## The five controls

Each row is a compiled certificate through the production comparison and
recovery API.

| Control | Certificate |
| --- | --- |
| Overlap agreement without a joint state | `Models.bellDatum` is a term of the production `Datum` type, so the overlap equation holds, and `Models.bell_completion_isEmpty` is `IsEmpty (Completion bellDatum)`, implying `Models.not_surjective_compare` |
| Joint state without a Markov completion | `Models.w_separation` is `Nonempty (Completion wDatum) ∧ IsEmpty (MarkovCompletion wDatum)`, from `Models.compare_wState` and the exact `1/4` and `1/6` entries of `Models.Theta_mul_conjTranspose_wDatum_001` and `Models.conjTranspose_mul_Theta_wDatum_001` |
| Markov completion and exact reconstruction | `Models.fair_control` conjoins normality, the rank-deficient overlap, `recover fairDatum = diagonalEmbed indep`, both marginal laws, `Markov (recover fairDatum)`, and `Nonempty (Unique (MarkovCompletion fairDatum))`; `Models.fair_support_branch` keeps the support branch visible |
| Markov completion does not determine the actual joint state | `Models.fair_selection` conjoins distinctness of the two joints, equality of their comparison data, Markovness of the independent one, non-Markovness of the correlated one, and `recover (compare (diagonalEmbed corr)) = diagonalEmbed indep` |
| The same, for a pure joint state along a one-parameter family | `Models.cat_selection` conjoins, for `0 < p < 1`, `compare (catState p) = compare (diagonalEmbed (catDist p))`, normality, `recover (catDatum p) = diagonalEmbed (catDist p)`, Markovness of that reconstruction, non-Markovness of `catState p`, their distinctness, `cmi (catState p) = Real.binEntropy p`, and the overlap `p² + (1 - p)²` |

## What is not claimed

The scope is finite and exact. Approximate or noisy recovery, dynamics, a
classification of arbitrary quantum marginal fibers, complexity bounds,
uniqueness of a recovery channel, a general decision procedure for quantum
marginal problems are outside the declared question
rather than debt left behind by it. Nothing below is weakened to make room for
them.

`marginalAB (recover d) = d.sigma` is a conditional law, equivalent to normality
of `Theta d`, and holds for no other data. Where the test fails, `recover d` is
still a lawful state with the unconditional `BC` law, and it is not a completion
of `d`.

Uniqueness is proved for the completion and not for the channel. At most one
Markov completion of a datum exists, but the behavior of `petzChannel` outside
the support of the overlap is a stated choice of this development, fixed from
the supplied `τ_BC`, and nothing is claimed about which channels are forced. A
unique Markov completion need not be the actual joint state that produced the
observations.

The trace expression `relEntropy ρ σ` is total, but its finite Umegaki
interpretation requires positive semidefinite arguments and `SuppLE ρ σ`.
The monotonicity and canonical recovery theorems have those hypotheses;
the more general algebraic identities do not extend that interpretation.

The transport laws are stated for local unitaries and for relabelling of the
three index types. They do not classify states up to a change of the subsystem
decomposition, and no such classification is attempted.

The five controls are exact theorems about the named data. They do not claim
minimality of dimension, and the witness script certifies their arithmetic
only. No algorithm for maximizing entropy over quantum marginal
constraints is supplied, and no general quantum marginal decision procedure is
claimed.

## Sources

- **HJPW**: Hayden, Jozsa, Petz, Winter,
  [*Structure of states which satisfy strong subadditivity of quantum entropy
  with equality*](https://arxiv.org/abs/quant-ph/0304007). The classical
  comparison, the equality and recovery connection, and the structure of
  quantum Markov states; its Theorem 3 and Section V identify the Petz channel
  as the recovery map.
- **DGMM**: Di Giorgio, Mateus, Mera,
  [*Recoverability from direct quantum correlations*](https://arxiv.org/abs/1902.10087),
  Theorem 2. The normal-operator criterion on the two supplied marginals.
- **DGM**: Di Giorgio, Mateus,
  [*On the complexity of finding the maximum entropy compatible quantum
  state*](https://arxiv.org/abs/2005.13371), Section 4. A consolidated account
  of recovery and the criterion.
- **HMPB**: Hiai, Mosonyi, Petz, Bény,
  [*Quantum f-divergences and error correction*](https://arxiv.org/abs/1008.2529),
  Rev. Math. Phys. 23 (2011) 691–747. Monotonicity of relative entropy and its
  equality case: the proof here follows its Theorems 4.3 and 5.1 at
  `f(x) = x log x`, with every power and inverse taken on the support and no
  invertibility hypothesis.
- **Petz 2003**: Petz,
  [*Monotonicity of quantum relative entropy revisited*](https://arxiv.org/abs/quant-ph/0209053).
  The same argument under invertibility hypotheses.
- **Hansen–Pedersen**: the operator Jensen inequality for a contraction. Only
  the resolvent family is needed, and that case is proved here directly
  (`Anamnesis.posSemidef_resolvent_jensen`).

## Dependencies

| Component | Pin |
| --- | --- |
| Amalgam | `https://git.typh.com/typh/amalgam.git` at `164b1002aa7e09bf5444322213e9b2677968ca51` (v0.2.0) |
| mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, v4.37.0-rc1, inherited from Amalgam |
| Lean | `leanprover/lean4:v4.37.0-rc1` |

mathlib is inherited rather than chosen separately, so Anamnesis and Amalgam
elaborate against one revision.

## Building

The Nix devshell supplies `elan`, which provides the `lake` and `lean` proxies
for the toolchain named in `lean-toolchain`.

```nushell
nix develop
nu tasks.nu cache
nu tasks.nu build
```

`nu tasks.nu cache` runs `lake exe cache get`, which fetches prebuilt mathlib
artifacts for the pinned dependencies. Run it after changing `lean-toolchain` or
the mathlib revision, before building.

```nushell
nix flake check
uv run scripts/witnesses.py
```

`nix flake check` runs formatting, Nix linting, secret scanning, shell and
workflow checks, and the unfinished-work marker check. The witness script prints
one `PASS` line per named check, exits nonzero if any fails, and currently
reports 114 of 114 checks passing. Every check is exact: rational and radical
arithmetic compared symbolically, with no floating-point decision. The checks
are matrix and scalar identities about concrete data. Complete positivity, CPTP
status, and Markovness are proved in Lean and are not established there.
`nu tasks.nu` lists the shorthands for building, caching, formatting, and
running the flake checks.

## Status

`Anamnesis/Status.lean` restates every load-bearing mathematical claim above as
an `example` with an explicit type, 441 of them at this revision, at the
generality this README advertises:
arbitrary finite index types for the generic statements, and the concrete `Bool`
and `Fin 2` indices for the controls. Its section headings follow the headings
above.

What the manifest checks is exactly this: Lean elaborates each stated type
against the implementation, so an API change that invalidates an example breaks
the build. Lean does not read the prose. Whether each example is the claim the
surrounding sentence makes, and whether the examples cover every load-bearing
sentence, are review questions and are settled by inspection, not by the
compiler. It also certifies that the pinned Amalgam fiber
and pullback API is reachable, and that the seven mathlib modules named as
dependency reconnaissance exist at the pinned revision, through its imports of
positive semidefiniteness, the matrix spectrum, the Hermitian functional
calculus, Kronecker products, the matrix trace, completely positive maps, and
probability mass functions.

The manifest is imported only by the root `Anamnesis` aggregator, so a full build
checks it.

The finite exact scope is complete: the comparison and its fibers through real
partial traces, with the classical specialization; the Markov completion
criterion in arbitrary finite dimension, singular states included, with a CPTP
recovery operation and both round trips; the conditional-mutual-information
meaning of Markovness, completion uniqueness, and the entropy-gap law; and the
five controls, each separating its distinction through the same API.
