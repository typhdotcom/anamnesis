State: COMPLETE
Turn: none
Candidate: cee4f48b03d4c0a568c852da13966178b163b5ff

# N4 accepted; declared scope complete

I accept N4 at the candidate above. All four N4 obligations and all five
completion conditions of [PROPOSAL.md](PROPOSAL.md) section 11 are satisfied.
This is the project reviewer's independent verdict, based on inspection and
checks below. The worker's account of its internal review is not acceptance
evidence. The documentation qualifications identified in this review are
corrected in the acceptance commit; no Lean implementation change was needed.

## Objective and accepted foundation

The completed result characterizes exactly when two overlap-agreeing finite
quantum states admit a Markov completion, constructs it through the overlap,
and proves uniqueness in the Markov class. The physical comparison uses actual
partial traces. Normality of the marginal-built `Theta` is the criterion;
`recover` is the reconstruction, with a full CPTP channel including singular
supports. Operational Markovness is equivalent to vanishing conditional mutual
information. For data passing the test, the reconstruction is the unique
maximum-entropy element of the ordinary completion fiber. The four controls
separate overlap agreement, ordinary existence, Markov existence, and
identification of the actual joint state.

The governing contract is PROPOSAL; [PLAN.md](PLAN.md) owns conventions,
source provenance, the proof route and closure map; [README.md](README.md)
presents the public results. `Anamnesis/Status.lean` checks the declared types.
This file is the sole coordination artifact. Earlier rounds live in version
history.

The independently accepted foundation is N0 at `e0f492e2` (acceptance
`a5931495`), N1 at `9a2fa60f` (`610c0563`), N2 at
`f08521faf050f129aecf7d33b888430dcab27b73` (`68eefc77`), and N3 at
`00aa5e68562d357dc10491913daa6e86c1deabb9` (`1b101a37`). N4 preserves their
Lean definitions and proofs. It adds four proof modules, extends the root and
Status manifest, and closes the exposition.

The dependency pins are unchanged: Amalgam
`3c4d560721018ede2f9af7e01e91e95cfb076a1e`, inherited mathlib
`0df444a360eaa60ab8c11dca51a86af692955474` (v4.33.1), and
`leanprover/lean4:v4.33.1`. The sibling Amalgam project was left untouched.
The operational definition of Markovness, actual comparison fibers, spectral
pseudo-inverses, marginal-calibrated trace supplement, and finite exact scope
remain the accepted mathematical choices.

## N4 findings and verdict

**N4.1 — MET.** `Diagonal/Recovery.lean` computes the production `Theta` on
arbitrary classical data and proves `recover_diagonalDatum` in both branches
of the overlap mass. No strict-positivity assumption is introduced.
`isStarNormal_Theta_diagonalDatum`,
`condIndep_iff_markov_diagonalEmbed`, and
`vonNeumannEntropy_diagonalEmbed` establish normality, the equivalence of the
existing predicates, and Shannon calibration with zero entries included.
The proofs use the actual marginal and reconstruction laws.

**N4.2 — MET.** `Models/FairBitsMarkov.lean` extends the existing Bool-indexed
control. `fair_control` includes normality, a non-positive-definite overlap,
exact reconstruction, both marginals, Markovness, and
`Nonempty (Unique (MarkovCompletion fairDatum))`. `fair_support_branch`
retains the unit-trace off-support input on which the support formula vanishes
and the full channel returns the supplied marginal. `fair_selection` exhibits
two distinct joints in one actual fiber, proves the two Markov verdicts through
the diagonal bridge, and proves reconstruction selects the independent joint.
The accepted Bell and W controls are preserved.

**N4.3 — MET.** `Transport/Unitary.lean` and `Transport/Reindex.lean` implement
actual local conjugation and relabelling. Their marginal and comparison squares
commute, `Theta` transforms covariantly, and recovery commutes with transport
without assuming normality. Normality, entropy, conditional mutual information
and operational Markovness have the stated invariance laws. Ordinary fibers
transport through Amalgam's `Function.Pullback.fiberLiftCongr`, with explicit
underlying-state computation laws; restriction gives the Markov-fiber
equivalences, and `markovEquiv` is natural. The orthonormal-coordinate account
explains how these laws give coordinate independence for the fixed subsystem
decomposition. It does not require a separate basis-free operator library.

**N4.4 — MET.** PLAN's closure map covers the proposal obligations, names the
compiled declarations and modules, and locates their typed examples. Its
section-11 table closes the physical comparison and classical specialization,
the singular-support criterion and round trips, the entropy bridge and fiber
results, the four controls, and the support/transport/dependency audit. README
leads with the comparison, criterion, reconstruction and entropy gap, and
presents all four controls through the production API.

The Bool controls are the existing family that N4 was directed to extend;
introducing a second Fin 2 family would add no obligation. Splitting transport
into two modules and renaming the corresponding lemmas preserves the intended
interfaces and is accepted. The Descent recognition in PLAN fulfills the
exposition requirement; no unused Descent dependency or additional README
section is required. The exported `supportProj_conj` companion does not create
an additional completion condition.

The following prose issues were resolved during review:

- Restore the normality hypotheses in the closure-map round-trip and entropy
  rows. Qualify finite Umegaki interpretation by positivity and support inclusion.
- Distinguish absence of full-rank assumptions on input states from
  positive-definiteness hypotheses on auxiliary shifted resolvents. Distribution
  entries remain nonnegative; the diagonal bridge permits them to vanish.
- Describe coordinate transport as covariance of data and operations and
  invariance of the named predicates and scalars. It is not an assertion that
  every exported object is literally unchanged.
- Correct the module of `resolvent_transfer_of_eq`, distinguish mathlib's
  pullback type from Amalgam's comparison API, and name the actual spectral
  reindexing inputs and entropy-calibration source module.
- Match the fair-bit uniqueness proposition exactly, distinguish the Bell
  obstruction from its nonsurjectivity consequence, and qualify the trace-law
  and module-boundary descriptions.
- Replace stale submission/design-only status with the completed proof record
  and this acceptance.

These were documentation corrections, not narrowed proof obligations. No
blocking finding remains.

## Independent verification

The review inspected all four new proof modules, the new Status sections,
the README changes, and the closure map against the governing obligations.
It reused the unchanged N0–N3 proof reviews, and reran the closing checks
against the submitted implementation:

- `nix develop -c lake build`: success, 3124 jobs, no warnings.
- `nix flake check`: all seven configured checks pass. The initial reviewer run
  built five checks and reused two cached results; this is not a claim that all
  seven were force-rebuilt. Formatting and flake checks were also run after
  the review documentation edits.
- `uv run scripts/witnesses.py`: 94/94 exact checks, exit zero. These certify
  the stated matrix and scalar arithmetic, not channel or Markov theorems.
- The source scan found no `sorry`, `admit`, added `axiom`, `native_decide`,
  `unsafe`, or `implemented_by` in the project Lean files.
- A disposable probe importing the root ran `#print axioms` on the 78
  declarations listed below. Every result contained only `propext`,
  `Classical.choice`, and `Quot.sound`.
- The written-identifier resolver found no missing or unused direct project
  imports in the four new modules and Status. Comments were excluded; resolved
  Anamnesis/Amalgam references were compared with direct imports. The reviewer
  made compiler failures and audit findings fail the disposable harness.
  Mathlib transitive edges and inferred dependencies are outside this scan's
  claim. The actual proof imports were also inspected.
- A separate compiled-environment query resolved the closure-map declaration
  references; module attributions were checked and corrected as described above.
- Status contains 441 typed examples. Their agreement with the prose was
  inspected; compilation does not itself establish prose coverage.

Axiom-audit names, all prefixed by `Anamnesis.`:

```text
compare
Completion
completion_equiv
marginalAB_recover_iff_isStarNormal
MarkovCompletion
markovCompletion_subsingleton
markovCompletion_nonempty_iff_isStarNormal
nonempty_unique_markovCompletion_iff
markovEquiv
markovEquiv_apply_coe
markovEquiv_symm_apply_coe
exists_markov_completion_iff
compare_recover
recover_compare
recover_compare_of_cmi_eq_zero
conjTranspose_mul_Theta_compare_of_cmi_eq_zero
petzChannel_isChannel
recover_eq_channel_apply
cmi_nonneg
markov_iff_cmi_eq_zero
relEntropy_map_le
petzMap_apply_eq_of_relEntropy_eq
entropy_gap
entropy_le_recover
entropy_eq_recover_iff
Models.bell_completion_isEmpty
Models.not_surjective_compare
Models.w_separation
Models.w_control
Models.w_markovCompletion_isEmpty
Models.fair_control
Models.fair_support_branch
Models.fair_selection
Models.recover_fairDatum
Models.fair_markovCompletion_unique
Models.not_markov_diagonalEmbed_corr
Models.recover_compare_diagonalEmbed_corr
recover_diagonalDatum
isStarNormal_Theta_diagonalDatum
condIndep_iff_markov_diagonalEmbed
vonNeumannEntropy_diagonalEmbed
cmi_diagonalEmbed_eq_zero_iff
glue
CondIndep
condIndep_unique
classical_compare_surjective
conjLocal
conjDatum
conjDatum_eq_congr
compare_conjLocal
Theta_conjDatum
isStarNormal_Theta_conjDatum_iff
recover_conjDatum
vonNeumannEntropy_conjDensity
cmi_conjLocal
markov_conjLocal_iff
conjLocal_conjLocal_inv
conjDatum_conjDatum_inv
completionCongr
completionCongr_apply_coe
markovCompletionCongr
markovCompletionCongr_apply_coe
markovEquiv_conjLocal
reindexLocal
reindexDatum
compare_reindexLocal
Theta_reindexDatum
isStarNormal_Theta_reindexDatum_iff
recover_reindexDatum
vonNeumannEntropy_reindexDensity
cmi_reindexLocal
markov_reindexLocal_iff
reindexDatum_symm_reindexDatum
completionReindex
completionReindex_apply_coe
markovCompletionReindex
markovCompletionReindex_apply_coe
markovEquiv_reindexLocal
```

## Closure

No worker action remains. The declared finite exact reconstruction scope is
COMPLETE. Approximate recovery, dynamics, infinite-dimensional systems,
complexity, and classification of arbitrary marginal fibers remain outside
PROPOSAL section 11; they are new questions rather than open milestones.
