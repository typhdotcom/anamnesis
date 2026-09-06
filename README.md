# anamnesis

Anamnesis is a Lean 4 project about exact recovery from overlapping quantum
states. Its central question is:

> Given two finite-dimensional quantum states agreeing on their overlap,
> characterize exactly when they admit a Markov completion, construct that
> completion, and prove its uniqueness within the Markov class.

The answer must distinguish overlap agreement, existence of a joint state, and
exact recovery through the overlap. At this revision the repository holds the
proof plan, the exact witness arithmetic, and a Lake package proving the
marginal comparison, its completion fiber, the finite classical reconstruction
theorem, the diagonal connection between them, the support-correct recovery
operation with its unconditional laws and its full recovery channel, the
pure-marginal extension theorem, the Bell obstruction, the classical fair-bit
control, and the singular-support boundary certificate. Nothing about
Markovness or entropy is proved yet.

## Where things are

| File | Role |
| --- | --- |
| [PROPOSAL.md](PROPOSAL.md) | The enduring contract: objects, definitions, milestones, review discipline |
| [PLAN.md](PLAN.md) | The proof plan: conventions, API inventory, source-to-obligation map, proof route, planned signatures, witness calculations |
| `REVIEW.md` | The single active coordination artifact |
| `Anamnesis/State.lean` | `Density`, the structure of lawful states |
| `Anamnesis/Marginal.lean` | `traceLeft`, `traceRight`, the tripartite marginals, and the commuting square |
| `Anamnesis/Comparison.lean` | `Datum`, `compare`, `Completion`, and the fiber identification |
| `Anamnesis/Classical.lean` | `Dist`, `glue`, `CondIndep`, and the classical reconstruction theorem |
| `Anamnesis/Diagonal.lean` | `diagonalEmbed` and its commutation with every marginal and with `compare` |
| `Anamnesis/Quantum/Matrix.lean` | `sqrt`, the positive semidefinite square root |
| `Anamnesis/Support.lean` | `supportProj`, `invSqrt`, the overlap state `gamma`, and the support containments |
| `Anamnesis/Extension.lean` | `extA`, `extB`, `extC` and their partial-trace and trace-pairing laws |
| `Anamnesis/Channel.lean` | `ampliate`, `IsCompletelyPositive`, `IsChannel`, the Kraus criterion, and the three building blocks |
| `Anamnesis/Channel/CStarBridge.lean` | The one-directional bridge to mathlib's `CompletelyPositiveMap`, a leaf module |
| `Anamnesis/Recovery.lean` | `Theta`, `recover`, `petzCandidate`, `petzChannel`, and the unconditional laws |
| `Anamnesis/Pure.lean` | `IsPure` and the pure-marginal extension theorem |
| `Anamnesis/Models/FairBits.lean` | The independent/correlated control with a constant `B` in a two-element index |
| `Anamnesis/Models/FairBitsRecovery.lean` | The singular-support boundary certificate on the fair-bit datum |
| `Anamnesis/Models/Bell.lean` | The Bell datum: overlap agreement with an empty completion fiber |
| `Anamnesis/Status.lean` | Typed manifest mirroring every load-bearing claim below |
| `scripts/witnesses.py` | Exact sympy arithmetic for the W-state certificate and the singular-support branch |

## Density operators and partial traces

A state on a finite index type is `Anamnesis.Density`, a structure carrying a
matrix `val : Matrix ι ι ℂ` together with two named laws, `posSemidef` and
`trace_eq_one`. The trace is mathlib's unnormalized `Matrix.trace`, so the
identity has trace `Fintype.card ι`. Equality of states is equality of matrices,
by the generated `@[ext]` lemma and `Density.val_injective`. No invertibility,
faithfulness, or full-support hypothesis appears anywhere below, so singular
states are included throughout. Every index type carries `[Fintype]` and
`[DecidableEq]`. Only `Density.uniform`, the maximally mixed state, additionally
needs `[Nonempty ι]`; on an empty index type every matrix has trace zero, which
is `Density.instIsEmpty`.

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

`Anamnesis.Theta` is the operator of the proposal, with the identity extensions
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

## What is not claimed

The fair-bit control establishes exactly this: two distinct joint states with the
same observation datum, one of which is classically conditionally independent and
one of which is not. It does not say that either is a Markov state, or that any
reconstruction selects one of them.

The `AB` marginal of `recover d` is not proved. `marginalBC (recover d) = d.tau`
holds unconditionally, and `traceC ((Theta d)ᴴ * Theta d) = d.sigma.val` is its
mirror, but `marginalAB (recover d) = d.sigma` is a conditional law and is not
established here. Its equivalence with normality of `Theta d` is a later
obligation. Nothing above says that `recover d` is a completion of `d`.

Nothing in the repository defines or proves operational quantum Markovness, a
Markov criterion, von Neumann entropy, or conditional mutual information. No
uniqueness statement is proved: not uniqueness of a completion, and not
uniqueness of a recovery channel. The behavior of `petzChannel` outside the
support of the overlap is a stated choice of this development, fixed from the
supplied `τ_BC`, and nothing is claimed about which channels are forced. The
W-state control is not built. The equivalence between classical conditional
independence and Markovness of the diagonal embedding is a later obligation.

## Dependencies

| Component | Pin |
| --- | --- |
| Amalgam | `ssh://git@git.typh.com:2222/typh/amalgam.git` at `3c4d560721018ede2f9af7e01e91e95cfb076a1e` |
| mathlib | `0df444a360eaa60ab8c11dca51a86af692955474`, v4.33.1, inherited from Amalgam |
| Lean | `leanprover/lean4:v4.33.1` |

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
reports 94 of 94 checks passing. Every check is exact: rational and radical
arithmetic compared symbolically, with no floating-point decision. The checks
are matrix and scalar identities about concrete data. Complete positivity, CPTP
status, and Markovness are Lean obligations and are not established there.
`nu tasks.nu` lists the shorthands for building, caching, formatting, and
running the flake checks.

## Status

`Anamnesis/Status.lean` restates every load-bearing mathematical claim above as
an `example` with an explicit type, 223 of them at this revision, at the
generality this README advertises: arbitrary finite index types for the generic
statements, and the concrete `Bool` and `Fin 2` indices for the controls. Its
section headings match the headings above.
Renaming, weakening, or deleting a result breaks the manifest, which is what
makes stale prose detectable. It also certifies that the pinned Amalgam fiber
and pullback API is reachable, and that the seven mathlib modules named as
dependency reconnaissance exist at the pinned revision, through its imports of
positive semidefiniteness, the matrix spectrum, the Hermitian functional
calculus, Kronecker products, the matrix trace, completely positive maps, and
probability mass functions.

The manifest is imported only by the root `Anamnesis` aggregator, so a full build
checks it and a stale claim above breaks compilation. It grows as results are
proved.
