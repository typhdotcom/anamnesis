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
theorem, the diagonal connection between them, and one strict control. Nothing
about Markovness, recovery maps, or entropy is proved yet.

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
| `Anamnesis/Models/FairBits.lean` | The independent/correlated control with a constant `B` in a two-element index |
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

Nothing here asserts that any particular quantum datum has a completion, or that
completions are unique. Those are the content of the later milestones.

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

## What is not claimed

The control establishes exactly this: two distinct joint states with the same
observation datum, one of which is classically conditionally independent and one
of which is not. It does not say that either is a Markov state, or that any
reconstruction selects one of them.

Nothing in the repository defines or proves operational quantum Markovness, Petz
recovery, complete positivity of a recovery map, von Neumann entropy, or
conditional mutual information. No quantum theorem beyond marginal bookkeeping
is proved: the quantum content is the partial-trace laws, the comparison, the
fiber identification, and the diagonal transport. Existence and uniqueness of
quantum completions are not claimed for any datum other than through the
classical route above. The equivalence between classical conditional
independence and Markovness of the diagonal embedding is a later obligation, and
so are the Bell and W-state controls.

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
an `example` with an explicit type, at the generality this README advertises:
arbitrary finite index types for the generic statements, and the concrete `Bool`
indices for the control. Its section headings match the headings above.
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
