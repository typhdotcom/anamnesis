State: READY FOR REVIEW
Turn: reviewer
Candidate: 9a2fa60f

# N1 submission — comparison and classical reconstruction

Candidate `9a2fa60f` (`9a2fa60f8dab0168373aededeec276842b2bb43f`) submits milestone N1 of
[PROPOSAL.md](PROPOSAL.md), section 9, against the contract recorded at
`a5931495`. Evidence is the committed tree; the public account is
[README.md](README.md) and every load-bearing claim there is a typed
`example` in `Anamnesis/Status.lean`, imported by the root aggregator.

## N1.1 — Actual marginal comparison and completion fiber

`Anamnesis/State.lean`, `Anamnesis/Marginal.lean`, `Anamnesis/Comparison.lean`.

- `Density ι` is a structure with `val`, `posSemidef`, `trace_eq_one` and
  `@[ext]`; equality is matrix equality. `Density.uniform` needs
  `[Nonempty ι]`; `Density.instIsEmpty` shows positive dimension is exactly
  what a trace-one operator needs.
- `traceRight`/`traceLeft` on `Matrix (m × n) (m × n) ℂ` (Left sums out the
  left factor) with entrywise `_apply`, additivity, scalar action, bundled
  `→ₗ[ℂ]` forms, `trace_traceRight`/`trace_traceLeft`, Hermitian and
  positive-semidefinite preservation (via the block-sum form
  `traceRight_eq_sum` and `Matrix.posSemidef_sum`), Kronecker product laws,
  identity-extension laws, both adjointness identities
  `trace_traceRight_mul`/`trace_traceLeft_mul`, and lawful lifts
  `traceRightDensity`/`traceLeftDensity`.
- Tripartite marginals on the right-associated `ιA × ιB × ιC`: `traceA`
  (definitionally `traceLeft`), `traceC` through `Equiv.prodAssoc` with
  `traceC_apply`, `marginalAB`/`marginalBC`/`marginalB`, and the commuting
  square `traceLeft_traceC` / `marginalB_eq`.
- `Datum ιA ιB ιC` is `Function.Pullback traceLeftDensity traceRightDensity`
  with aliases `sigma`/`tau`/`overlap`; `compare` is
  `Function.Pullback.lift marginalAB marginalBC marginalB_eq`
  (`compare_eq_lift`), with `sigma_compare`/`tau_compare` by `rfl`.
- `Completion d := {ρ // compare ρ = d}`; `completion_equiv d` identifies it
  with `{ρ // marginalAB ρ = d.sigma ∧ marginalBC ρ = d.tau}` through
  Amalgam's `fiberLiftEquiv`, with `completion_equiv_apply_coe` and
  `completion_equiv_symm_apply_coe` fixing the underlying state;
  `nonempty_completion_iff`, `subsingleton_completion_iff`,
  `nonempty_unique_completion_iff`, `surjective_compare_iff`,
  `injective_compare_iff` are the pointwise and global criteria. Both actual
  marginal equations appear literally in the identified subtype.

## N1.2 — Classical reconstruction at full finite generality

`Anamnesis/Classical.lean`, arbitrary `[Fintype]` index types, no
`DecidableEq`, no `Nonempty`, no full-support hypothesis anywhere.

- `Dist ι` (real-valued, nonnegative, sum one), `marginLeft`/`marginRight`,
  `marginAB`/`marginBC`/`marginB`, `marginB_eq`; zero-mass lemmas
  `eq_zero_of_marginLeft_eq_zero`, `eq_zero_of_marginRight_eq_zero`,
  `eq_zero_of_marginB_eq_zero` from nonnegativity and the marginal sums
  (`Finset.sum_eq_zero_iff_of_nonneg`).
- `ClassicalDatum` is the pullback of the two marginal maps; `classicalCompare`
  is its `lift`; `classicalCompare_eq_iff`.
- `glue d` with `glue_apply` exactly PROPOSAL section 7's formula and an
  explicit zero branch (`glue_apply'` gives the other orientation);
  normalization is the `sum_eq_one` field; `glue_marginAB`, `glue_marginBC`,
  `classicalCompare_glue`, hence `classical_compare_surjective`.
- `CondIndep p` through `p`'s actual marginals; `glue_condIndep`;
  uniqueness `condIndep_unique` and `glue_compare_of_condIndep`, whose
  zero-mass case forces the joint masses to zero; `eq_of_condIndep`; the
  closing claim `existsUnique_condIndep_completion d : ∃! p, classicalCompare p = d ∧ CondIndep p`; fiber forms `nonempty_classicalCompletion`,
  `nonempty_condIndep_classicalCompletion`,
  `subsingleton_condIndep_classicalCompletion`. Injectivity of
  `classicalCompare` is not claimed and is refuted by the control.

## N1.3 — Diagonal observations and the strict classical control

`Anamnesis/Diagonal.lean`, `Anamnesis/Models/FairBits.lean`.

- `diagonalEmbed p` is the diagonal density in the fixed product basis;
  `diagonalEmbed_injective`; commutation with every marginal map
  (`traceLeftDensity_diagonalEmbed`, `traceRightDensity_diagonalEmbed`,
  `marginalAB_diagonalEmbed`, `marginalBC_diagonalEmbed`,
  `marginalB_diagonalEmbed`); `diagonalDatum` on data, injective; and with
  the comparison, `compare_diagonalEmbed : compare (diagonalEmbed p) = diagonalDatum (classicalCompare p)`, `compare_diagonalEmbed_eq_iff`,
  `completion_of_classical`.
- Control on `Bool × Bool × Bool` with the constant `B` value `false`
  realized inside the two-element `B`: `indep` and `corr`;
  `classicalCompare_indep_eq_corr` (equal supplied marginals);
  `indep_ne_corr`; `condIndep_indep`; `not_condIndep_corr`;
  `marginB_indep_true : indep.marginB.val true = 0` (the zero-mass branch is
  exercised); `glue_compare_indep`, `glue_compare_corr_ne`;
  `not_injective_classicalCompare`.
- Transport: `compare_diagonal_indep_eq_corr`, `diagonalEmbed_indep_ne_corr`,
  `not_injective_compare`, and two distinct elements `indepCompletion`,
  `corrCompletion` of `Completion fairDatum` with
  `not_subsingleton_completion_fairDatum`. What is established is exactly:
  two distinct joint states with the same supplied datum, one classically
  conditionally independent and one not. No Markov, recovery, or entropy
  statement is made.

## Verification on `9a2fa60f`

```
nix develop -c lake build          Build completed successfully (3042 jobs), no warnings
nix flake check                    all seven checks passed
uv run scripts/witnesses.py        94/94 checks passed, exit 0
rg -n 'sorry|axiom|admit|native_decide|unsafe|implemented_by' Anamnesis Anamnesis.lean    no matches
```

Axiom audit (`lake env lean` on a scratch file importing the root
`Anamnesis`), 47 declarations, every one reporting exactly
`[propext, Classical.choice, Quot.sound]`. Selection (namespace
`Anamnesis`):

```
marginalB_eq compare compare_eq_lift completion_equiv completion_equiv_apply_coe completion_equiv_symm_apply_coe nonempty_completion_iff subsingleton_completion_iff traceRight_posSemidef traceLeft_posSemidef trace_traceRight trace_traceLeft glue glue_marginAB glue_marginBC glue_condIndep condIndep_unique existsUnique_condIndep_completion classical_compare_surjective diagonalEmbed diagonalEmbed_injective marginalAB_diagonalEmbed marginalBC_diagonalEmbed compare_diagonalEmbed Models.indep_apply Models.corr_apply Models.marginAB_indep_eq_corr Models.marginBC_indep_eq_corr Models.classicalCompare_indep_eq_corr Models.indep_ne_corr Models.marginB_indep_true Models.marginB_indep_false Models.marginB_corr_true Models.condIndep_indep Models.not_condIndep_corr Models.glue_compare_indep Models.glue_compare_corr_ne Models.not_injective_classicalCompare Models.compare_diagonal_indep_eq_corr Models.diagonalEmbed_indep_ne_corr Models.not_injective_compare Models.fairDatum_eq Models.nonempty_completion_fairDatum Models.marginals_diagonalEmbed_corr Models.indepCompletion_ne_corrCompletion Models.completion_equiv_indepCompletion_ne Models.not_subsingleton_completion_fairDatum 
```

Direct imports: every project module (`Anamnesis.*`, `Amalgam.*`) whose
declarations a file names is imported directly, checked by a resolver that
elaborates each file's identifiers against the built environment
(`use_all.txt` in the session scratchpad reports `(none)` missing for all
seven files; the one residual is the ambiguous token `Dist.ext`, which
resolves to the project's `Anamnesis.Dist.ext`). Mathlib imports are the
modules whose principal API each file uses; mathlib transitive dependencies
are outside that claim, as in Amalgam's accepted audit. `Status.lean`
imports the six project modules, two Amalgam modules, and the seven
reconnaissance mathlib modules, and holds 102 typed examples under README's
headings: every declaration README names has one.

## Limitations

- No quantum theorem beyond marginal bookkeeping: no channel, Markov,
  Petz recovery, entropy, or conditional mutual information declaration
  exists yet.
- The fair-bit control is stated on `Bool` indices; the one-dimensional-`B`
  variant was not added.
- PLAN.md's N1 signature blocks were aligned to the implementation (marginal
  orientation follows C3; `glue` takes the pullback datum; the module table
  marks as N1 only what is built, with eigenvalue bounds at N3 and the
  identity extensions at N2). The proof route and source map are untouched.
- An independent review of `78178fa9` accepted and raised four documentation
  items (example count, module-table milestones, direct imports of
  `Diagonal.lean`, eight README-named declarations without a Status
  example); all four are closed in this candidate.
