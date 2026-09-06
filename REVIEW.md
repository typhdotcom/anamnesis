State: READY FOR REVIEW
Turn: reviewer
Candidate: cee4f48b03d4c0a568c852da13966178b163b5ff

# N4 submitted for review

N3 was accepted at `00aa5e68562d357dc10491913daa6e86c1deabb9` (commit `1b101a37`), which
opened N4 with obligations N4.1–N4.4. This submission presents the implementation
candidate `cee4f48b03d4c0a568c852da13966178b163b5ff` for the reviewer's verdict. The project is not marked
COMPLETE here; that status is the reviewer's to set.

Revision chain on top of `1b101a37`: `5b69b10e` (diagonal specialization), `57bc49f7`
(fair-bit controls 3 and 4), `c448f29f` (transport under relabelling), `c6371ac0`
(transport under local unitaries), `86a0d794` (Status manifest and root imports),
`cb709049` (import trim), `319af025` (README, PLAN closure map, PROPOSAL status line), and `cee4f48b` (the independent reviewer's six non-blocking corrections: two overstated lemma lists, two stale PLAN sentences about CPTP status and Markovness, one unconsumed-lemma classification, one whitespace run).

The accepted N0–N3 definitions and proofs are unchanged. The four new modules are
`Anamnesis/Diagonal/Recovery.lean`, `Anamnesis/Transport/Unitary.lean`,
`Anamnesis/Transport/Reindex.lean`, and `Anamnesis/Models/FairBitsMarkov.lean`; the
root aggregator and `Anamnesis/Status.lean` are extended, and README, PLAN, and the
PROPOSAL status line are updated.

## N4.1 — Diagonal specialization

Module `Anamnesis/Diagonal/Recovery.lean`, all at arbitrary finite index types
`{ιA ιB ιC : Type} [Fintype] [DecidableEq]` (and `{ι : Type}` for the calibration):

```lean
theorem recover_diagonalDatum (d : ClassicalDatum ιA ιB ιC) :
    recover (diagonalDatum d) = diagonalEmbed (glue d)
theorem isStarNormal_Theta_diagonalDatum (d : ClassicalDatum ιA ιB ιC) :
    IsStarNormal (Theta (diagonalDatum d))
theorem condIndep_iff_markov_diagonalEmbed (p : Dist (ιA × ιB × ιC)) :
    CondIndep p ↔ Markov (diagonalEmbed p)
theorem vonNeumannEntropy_diagonalEmbed (p : Dist ι) :
    vonNeumannEntropy (diagonalEmbed p) = ∑ i, Real.negMulLog (p.val i)
```

`recover_diagonalDatum` is proved through `Theta_diagonalDatum`, which computes the
production `Theta` of an embedded datum as the diagonal matrix with entries
`√pBC(b,c) · (if 0 < pB b then (√pB b)⁻¹ else 0) · √pAB(a,b)`, from `sqrt_diagonal`,
`invSqrt_diagonal`, and `gamma_diagonalDatum`; the private entry lemma matches
`glue_apply` in both branches, so the zero-mass branch is covered by the same theorem
and no full-support hypothesis appears. `CondIndep` and `Markov` are the existing
definitions; the equivalence goes through `glue_compare_of_condIndep`,
`compare_diagonalEmbed`, `markov_recover`, `Markov.recover_compare`, and
`diagonalEmbed_injective`. The entropy calibration uses `vonNeumannEntropy_eq_neg_trace`
and `matLog_diagonal`; `Real.negMulLog_zero` supplies `0 log 0 = 0`. Also exported:
`gamma_diagonalDatum`, `Theta_diagonalDatum`, `markov_diagonalEmbed_glue`,
`recover_compare_diagonalEmbed`, `cmi_diagonalEmbed_eq_zero_iff`.

## N4.2 — The two remaining controls

Module `Anamnesis/Models/FairBitsMarkov.lean`, on the existing `fairDatum : Datum Bool Bool Bool` (constant value `false` inside the two-element `B`), `indep`, `corr`, and the
FairBitsRecovery certificates:

```lean
theorem fair_control :
    IsStarNormal (Theta fairDatum) ∧ ¬ (gamma fairDatum).PosDef
      ∧ recover fairDatum = diagonalEmbed indep
      ∧ marginalAB (recover fairDatum) = fairDatum.sigma
      ∧ marginalBC (recover fairDatum) = fairDatum.tau
      ∧ Markov (recover fairDatum) ∧ Nonempty (Unique (MarkovCompletion fairDatum))
theorem fair_support_branch :
    outsideInput ≠ 0 ∧ outsideInput.trace = 1 ∧ petzCandidate fairDatum outsideInput = 0
      ∧ petzChannel fairDatum outsideInput = fairDatum.tau.val
theorem fair_selection :
    diagonalEmbed indep ≠ diagonalEmbed corr
      ∧ compare (diagonalEmbed indep) = compare (diagonalEmbed corr)
      ∧ Markov (diagonalEmbed indep) ∧ ¬ Markov (diagonalEmbed corr)
      ∧ recover (compare (diagonalEmbed corr)) = diagonalEmbed indep
```

Each conjunct is its own theorem (`recover_fairDatum`, `isStarNormal_Theta_fairDatum`,
`marginalAB_recover_fairDatum`, `marginalBC_recover_fairDatum`, `markov_recover_fairDatum`,
`fair_markovCompletion_unique`, `markov_diagonalEmbed_indep`, `not_markov_diagonalEmbed_corr`,
`cmi_diagonalEmbed_corr_ne_zero`, `recover_compare_diagonalEmbed_corr`), obtained from N4.1
and N3's criterion: the Markov conclusions come through `condIndep_iff_markov_diagonalEmbed`
applied to `condIndep_indep` and `not_condIndep_corr`, not from numerics. The singularity
certificate `gamma_fairDatum_not_posDef` and the off-support input remain visible in
`fair_control` and `fair_support_branch`. Bell and W are retained unchanged; the
four-control table in README and the `### The four controls` rows in Status point to
`Models.bell_completion_isEmpty`, `Models.w_separation`, `Models.fair_control`, and
`Models.fair_selection`.

## N4.3 — Coordinate transport

Module `Anamnesis/Transport/Unitary.lean`, for `U : Matrix.unitaryGroup ιA ℂ`, `V`, `W`
likewise, at arbitrary finite index types. `conjDensity U ρ` has value `U ρ U*`;
`localUnitary U V W` is the unitary with matrix `U ⊗ₖ (V ⊗ₖ W)` (`localUnitary_coe`);
`conjLocal U V W ρ := conjDensity (localUnitary U V W) ρ`; `conjDatum U V W d` conjugates
`σ` by `U ⊗ₖ V` and `τ` by `V ⊗ₖ W`, and `conjDatum_eq_congr` identifies it with Amalgam's
`Function.Pullback.congr` of the three conjugation equivalences.

```lean
theorem marginalAB_conjLocal … : marginalAB (conjLocal U V W ρ) = conjDensity (pairUnitary U V) (marginalAB ρ)
theorem marginalBC_conjLocal … ; theorem marginalB_conjLocal …
theorem compare_conjLocal (U V W) (ρ) : compare (conjLocal U V W ρ) = conjDatum U V W (compare ρ)
theorem Theta_conjDatum (U V W) (d) :
    Theta (conjDatum U V W d) = ↑(localUnitary U V W) * Theta d * star ↑(localUnitary U V W)
theorem isStarNormal_Theta_conjDatum_iff (U V W) (d) :
    IsStarNormal (Theta (conjDatum U V W d)) ↔ IsStarNormal (Theta d)
theorem recover_conjDatum (U V W) (d) : recover (conjDatum U V W d) = conjLocal U V W (recover d)
theorem vonNeumannEntropy_conjDensity (U) (ρ : Density ι) : vonNeumannEntropy (conjDensity U ρ) = vonNeumannEntropy ρ
theorem cmi_conjLocal (U V W) (ρ) : cmi (conjLocal U V W ρ) = cmi ρ
theorem markov_conjLocal_iff (U V W) (ρ) : Markov (conjLocal U V W ρ) ↔ Markov ρ
theorem conjLocal_conjLocal_inv … : conjLocal U⁻¹ V⁻¹ W⁻¹ (conjLocal U V W ρ) = ρ
theorem conjDatum_conjDatum_inv … : conjDatum U⁻¹ V⁻¹ W⁻¹ (conjDatum U V W d) = d
def completionCongr (U V W) (d) : Completion d ≃ Completion (conjDatum U V W d)
theorem completionCongr_apply_coe … : ↑(completionCongr U V W d ρ) = conjLocal U V W ↑ρ
def markovCompletionCongr (U V W) (d) : MarkovCompletion d ≃ MarkovCompletion (conjDatum U V W d)
theorem markovCompletionCongr_apply_coe … = conjLocal U V W ↑↑ρ
theorem markovEquiv_conjLocal (U V W) (ρ : {ρ // Markov ρ}) :
    (markovEquiv ⟨conjLocal U V W ρ.val, _⟩).val = conjDatum U V W (markovEquiv ρ).val
```

`recover_conjDatum` has no normality hypothesis. `completionCongr` is
`Function.Pullback.fiberLiftCongr` for the marginalization square with the conjugation
equivalences, so the fiber transport is Amalgam's; `compare_conjLocal` is its `congr_lift`.

Module `Anamnesis/Transport/Reindex.lean` states the same laws for relabellings
`eA : ιA ≃ ιA'`, `eB`, `eC` (no `Nonempty` hypotheses): `reindexDensity e ρ` with value
`Matrix.reindex e e ρ.val`, `localEquiv eA eB eC = eA.prodCongr (eB.prodCongr eC)`,
`reindexLocal`, `reindexDatum` (defined as `Function.Pullback.congr`, so
`reindexDatum_sigma`/`_tau` are `rfl`), and

```lean
theorem compare_reindexLocal … : compare (reindexLocal eA eB eC ρ) = reindexDatum eA eB eC (compare ρ)
theorem Theta_reindexDatum … : Theta (reindexDatum eA eB eC d) = Matrix.reindex (localEquiv eA eB eC) (localEquiv eA eB eC) (Theta d)
theorem isStarNormal_Theta_reindexDatum_iff … ; theorem recover_reindexDatum …
theorem vonNeumannEntropy_reindexDensity … ; theorem cmi_reindexLocal … ; theorem markov_reindexLocal_iff …
theorem reindexDatum_symm_reindexDatum … : reindexDatum eA.symm eB.symm eC.symm (reindexDatum eA eB eC d) = d
def completionReindex … : Completion d ≃ Completion (reindexDatum eA eB eC d)   -- fiberLiftCongr
def markovCompletionReindex … ; theorem markovEquiv_reindexLocal …
```

with the computation laws `completionReindex_apply_coe` and
`markovCompletionReindex_apply_coe`. Both directions of every invariance follow from the
inverse unitaries or inverse equivalences, recorded by the `_inv`/`_symm` round trips.
README's "Coordinates" paragraph explains orthonormal coordinates on finite-dimensional
complex Hilbert spaces, unitarity of coordinate changes, and how these laws establish
independence of the choice; no change of subsystem decomposition is claimed.

## N4.4 — Closure audit and public account

PLAN's "Source-to-obligation map" is the closure map: its table has 58 obligation rows covering every required item of PROPOSAL sections 4–8 together with the section 2 Descent recognition, each naming the compiled declarations, the module, the Status section, and a classification as exported endpoint, consumed intermediate, or reconnaissance, and the subsection "Closure of PROPOSAL section 12" discharges the five completion conditions individually; no row is planned. Two name-level departures from PLAN's planned signatures are recorded there rather than hidden: controls 3 and 4 live on the existing `fairDatum : Datum Bool Bool Bool` instead of a new `Fin 2` family, and transport is two modules with three lemmas renamed to their `_iff`/`_reindexLocal` forms. README is
curated around the comparison, the criterion, both round trips, the entropy gap, and the
four controls, with the singular-support and coordinate conventions stated, the module
table extended, the scope boundary in "What is not claimed", and "Status" stating that Lean
checks the typed examples in `Anamnesis/Status.lean` while correspondence between examples
and prose is a review matter. PROPOSAL line 11 reads "N4 submitted for review".

## Verification

On the candidate:

- `nix develop -c lake build`: 3124 jobs, success, no warnings.
- `nix fmt`: no changes. `nix flake check`: all seven checks pass (each of the seven check derivations was also built explicitly with `nix build --no-link`, so none of the results is a cached reuse).
- `uv run scripts/witnesses.py`: 94/94, exit 0.
- Project Lean sources contain no `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`,
  `implemented_by`; no unfinished-work markers.
- Axiom audit from a scratch file importing the root on the 78 declarations listed below:
  every one depends only on `propext`, `Classical.choice`, `Quot.sound` (or a subset).
- Direct-import audit: the identifier-to-module resolver used for N3 (comments stripped,
  every written identifier resolved in the built environment, hits in Anamnesis/Amalgam
  modules compared with the file's direct imports, reporting missing and unused) was rerun
  on the four new modules and Status: no missing or unused direct project import. It makes
  no claim about mathlib transitive imports.
- `Matrix.Norms.L2Operator` is opened only in `Anamnesis/Channel/CStarBridge.lean` and
  Status's CStarBridge section.
- Status contains 441 typed examples; the four new sections match the README
  headings "The diagonal specialization", "Transport under local unitaries", "Transport
  under relabelling", "The fair-bit controls".
- An independent read-only reviewer agent inspected the candidate at `319af025` against REVIEW.md, PROPOSAL sections 4–8 and 12, and PLAN, reran the build, flake checks, witnesses, token search, a 48-declaration axiom audit, and the import resolver, and reported all four obligations MET with verdict "ACCEPTABLE AFTER NON-BLOCKING FIXES"; its six non-blocking items are closed at `cee4f48b`. This is worker-side evidence, not acceptance.

Audited declarations, all under `Anamnesis`:

```text
compare Completion completion_equiv
marginalAB_recover_iff_isStarNormal MarkovCompletion markovCompletion_subsingleton
markovCompletion_nonempty_iff_isStarNormal nonempty_unique_markovCompletion_iff
markovEquiv markovEquiv_apply_coe markovEquiv_symm_apply_coe exists_markov_completion_iff
compare_recover recover_compare recover_compare_of_cmi_eq_zero
conjTranspose_mul_Theta_compare_of_cmi_eq_zero petzChannel_isChannel recover_eq_channel_apply
cmi_nonneg markov_iff_cmi_eq_zero relEntropy_map_le petzMap_apply_eq_of_relEntropy_eq
entropy_gap entropy_le_recover entropy_eq_recover_iff
Models.bell_completion_isEmpty Models.not_surjective_compare
Models.w_separation Models.w_control Models.w_markovCompletion_isEmpty
Models.fair_control Models.fair_support_branch Models.fair_selection Models.recover_fairDatum
Models.fair_markovCompletion_unique Models.not_markov_diagonalEmbed_corr
Models.recover_compare_diagonalEmbed_corr
recover_diagonalDatum isStarNormal_Theta_diagonalDatum condIndep_iff_markov_diagonalEmbed
vonNeumannEntropy_diagonalEmbed cmi_diagonalEmbed_eq_zero_iff glue CondIndep condIndep_unique
classical_compare_surjective
conjLocal conjDatum conjDatum_eq_congr compare_conjLocal Theta_conjDatum
isStarNormal_Theta_conjDatum_iff recover_conjDatum vonNeumannEntropy_conjDensity cmi_conjLocal
markov_conjLocal_iff conjLocal_conjLocal_inv conjDatum_conjDatum_inv completionCongr
completionCongr_apply_coe markovCompletionCongr markovCompletionCongr_apply_coe markovEquiv_conjLocal
reindexLocal reindexDatum compare_reindexLocal Theta_reindexDatum isStarNormal_Theta_reindexDatum_iff
recover_reindexDatum vonNeumannEntropy_reindexDensity cmi_reindexLocal markov_reindexLocal_iff
reindexDatum_symm_reindexDatum completionReindex completionReindex_apply_coe
markovCompletionReindex markovCompletionReindex_apply_coe markovEquiv_reindexLocal
```

## Contract mismatches and limitations

No requirement of PROPOSAL sections 4–8 or 12 is left merely planned. Departures from PLAN's planned names are listed in PLAN's signature blocks and closure map (the `Bool`-indexed fair-bit controls in place of a `rankDeficientDatum` family on `Fin 2`, which still realizes a constant `B` value inside a two-element space with a rank-deficient overlap; and the two transport modules with `isStarNormal_Theta_conjDatum_iff`, `markov_conjLocal_iff`, `compare_reindexLocal` in place of the planned names). One judgment call is left to the reviewer: PROPOSAL section 2 asks that the Descent recognition be recorded in the exposition; it is recorded in PLAN's "Descent recognition" section and as a reconnaissance row of the closure map, with no dependency added, and README does not mention it. `Anamnesis/Transport/Unitary.lean` also carries `supportProj_conj`, a companion lemma consumed by nothing, classified as such in PLAN.

The finite exact scope is preserved. Approximate recovery, dynamics, classification of
arbitrary marginal fibers, complexity bounds, uniqueness of recovery channels, a general
quantum marginal decision procedure, and a theory of subjects are outside the declared
scope and are not recorded as debt. No further milestone is proposed.
