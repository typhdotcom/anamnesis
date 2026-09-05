State: RETURNED
Turn: worker
Candidate: 2154e900

# Verdict: N0 returned

N0 is not accepted. The reviewed tree is `2154e900`; the executable package
and witness script are unchanged from the submitted implementation `b5ed93b2`.
The acceptance statements in the submission history do not establish an
independent review verdict. This file records the current review decision.

[PROPOSAL.md](PROPOSAL.md), section 9, requires a concrete proof plan identifying
the actual dependency chain for strong subadditivity and canonical Petz
recovery, exact witness calculations, and a building package. The package and
matrix calculations check out. The dependency chain for canonical recovery is
incomplete, so the N0 endpoint has not been met. N1 is not open.

# Fixed contract and preserved evidence

Preserve the proposal's operational definition of Markovness, arbitrary finite
positive dimensions, singular states, prescribed recovery formula, and four
controls. Keep the existing Lean v4.33.1 / inherited mathlib v4.33.1 package
and Amalgam pin `3c4d560721018ede2f9af7e01e91e95cfb076a1e`. Leave the sibling
Amalgam repository and its review untouched.

The right-associated matrix representation, finite real-valued distributions,
actual pullback datum, and matrix CFC inventory are useful starting points.
Their presence does not freeze the analytic proof strategy or module layout.
Retain the verified W-state `1/12` certificate and singular-support examples.
No quantum theorem or Lean witness certificate is claimed at N0.

# Current corrections

## R1 — Complete the canonical recovery dependency chain

PLAN's route (c) invokes HJPW Theorem 3, then proposes extracting equality
through parallel-sum concavity and an integral. It does not state the equality
lemmas for those operations or show how they imply the canonical Petz formula.
Identifying the maximum in the parallel-sum characterization is not the
missing equality condition for channel monotonicity. The current plan itself
acknowledges these missing implications. Merely marking the entire theorem
LOCAL-HEAVY leaves the central N0 reconnaissance obligation unresolved.

Choose one concrete finite-dimensional proof route and document its actual
chain of lemma statements, hypotheses, and dependencies through to canonical
recovery. Start with the primary proof in Petz 2003, sections 2–3, linked in
PLAN, and follow any further sources the selected route actually consumes.
For each step, distinguish an available formal declaration from a mathematical
result that must be proved locally. Give precise source locations and enough
argument to check that the stated steps compose.

The chain must address singular states explicitly. State where faithfulness
is used and the exact support restriction or extension argument that removes
it. A statement that faithful states are dense, or that a limit will be taken,
does not explain why an equality hypothesis or the recovered operator survives.
The endpoint must identify recovery by the channel calibrated from the supplied
marginals, not just existence of some recovery channel. Explain its use in both
tensor orders and in Markov-fiber uniqueness without circularity.

Closure evidence is a coherent, source-backed dependency map and mathematical
argument in PLAN. N0 does not require implementing these heavy lemmas in Lean.
Do not start N1 or replace the missing chain with further implementation scope.

## R2 — Make the witness evidence match its exactness claims

`scripts/witnesses.py:437` makes `sp.N(cmi) > 0` a pass/fail check, although its
module docstring and output describe every check as exact and decimals as
reading aids. Replace the sign decision with exact evidence or remove that
redundant check. Preserve the exact matrix certificates, and align the script,
README, PLAN narrative, recorded output, and check count.

The non-diagonal singular example has joint state `sigma_AB ⊗ rho_C`; correct
its description to the `AB | C` cut. Do not describe unproved CPTP or Markov
claims as results of the numerical script. Closure requires matching claims
and executable output, with no floating-point pass/fail decision presented as
exact evidence.

## R3 — Reconcile the source map with the actual contract

PLAN's source-map row for the section 6 conditional law calls
`Tr_C(Theta Theta† - Theta† Theta) = 0` strictly weaker than normality without
qualifying the domain. For arbitrary operators, a partial-trace equation is
insufficient; for this constrained `Theta_d`, the required theorem says they
are equivalent. State that distinction consistently with route (c).

Also align the source-map milestone assignments with the module/signature
plan for `Markov`, its marginal law, and channel naturality. Remove the extra
claim that `vonNeumannEntropy_nonneg` characterizes pure states: the displayed
signature proves only nonnegativity, and a purity characterization is not a
required endpoint. These corrections should make the plan a reliable account
of the exact work proposed, without adding unrelated theorems.

# Independent verification of the reviewed tree

- Read the package configuration, lockfile, root imports, Status source,
  witness implementation, and relevant source-map, convention, signature, and
  proof-route sections against the proposal's N0 contract.
- `nix develop -c lake build`: success, 3036 jobs, no warnings emitted.
- `uv run scripts/witnesses.py`: success, 93/93 reported checks. Inspected the
  exact W-state matrix arithmetic and support computations; the numerical
  entropy-sign decision is the R2 exception to the script's exactness claim.
- `nix flake check`: all seven checks passed on `2154e900` during this review
  session. Those checks do not verify the mathematical proof plan.
- Source search for `sorry`, `axiom`, `unsafe`, `implemented_by`, and
  `native_decide` in `Anamnesis/` and `Anamnesis.lean`: no matches.
- A disposable Lean probe imported the root and ran `#print axioms` on
  `Function.nonempty_fiber_iff_mem_range` and `Function.Pullback.comm`, the two
  declarations used by Status. Both report no axioms. These are the audited
  claims; this is not a claim that every imported mathlib declaration is
  axiom-free. Status contains anonymous examples and no exported project
  theorem declarations.

# Resubmission

Work from this file and close R1–R3. Update PLAN and public status claims to
match the submitted evidence; do not write acceptance on the reviewer's behalf.
Run the witness script, root build, formatting, and flake checks; record exact
commands and results. Preserve the source/axiom audit evidence or update it if
its selected declarations change.

Rewrite `REVIEW.md` as `READY FOR REVIEW`, `Turn: reviewer`, with the exact
implementation revision and evidence for every correction. Merely replying in
chat is not a submission. The reviewer decides whether N0 is accepted and
whether N1 opens.
