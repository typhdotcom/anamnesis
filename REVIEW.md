State: READY FOR WORK
Turn: worker
Candidate: —

# N0 accepted

N0 is accepted at `e0f492e271ffb8fd9aeedc1cb525cb1b8d2b674b`, submitted in
`68030b46`. R1–R3 are closed. This verdict follows review of the actual proof
plan, primary sources, witness implementation, and package; agent-reported
acceptance was not used as evidence.

The accepted N0 result is a concrete mathematical proof plan, exact witness
arithmetic, and a building package. No quantum theorem or Lean witness
certificate is claimed. [PLAN.md](PLAN.md) owns the source map, conventions,
planned signatures, and 22-lemma route. The proof route is accepted as an N0
plan; its local lemmas must still be proved in later milestones.

## Evidence for acceptance

- R1: checked the contraction and resolvent inequalities, finite scalar
  integral, vanishing PSD quadratic form, spectral separation and projection
  transfer, single-square-root substitution, compressed Schwarz defect, and
  resulting canonical Petz formula. Checked the support cancellations and both
  tensor orders. The argument supplies the missing implications without
  assuming normality, completion uniqueness, or full-rank states.
- Compared the route with HMPB v6 Theorems 4.3 and 5.1 and the proofs around
  equations (4.9), (4.13), (5.5)–(5.8), and condition (x). The plan's local
  projection and single-element arguments replace the cited source steps with
  explicit finite-dimensional arguments. Checked the referenced mathlib
  declarations for the Schur complement, zero quadratic form, zero trace,
  polynomial separation, and zero-integral implication.
- R2: reran `uv run scripts/witnesses.py`: 94/94, exit 0. Read the changed
  checks: `exp(3 I) = 27/4` and rational `27/4 > 1` replace the numerical sign
  decision. `sp.N` occurs only in display output. Checked the corrected
  `AB | C` description and distinction between arithmetic and Lean claims.
- R3: verified the constrained-operator qualification of the conditional law,
  aligned channel/Markov milestone assignments, and corrected entropy
  nonnegativity docstring.
- `nix develop -c lake build`: success, 3036 jobs, no warnings emitted.
  `nix flake check`: all seven declared checks evaluate and pass using cached
  results; this was not a forced rebuild of the check derivations.
- Source search for `sorry`, `axiom`, `admit`, `native_decide`, `unsafe`, and
  `implemented_by` in the project Lean sources: no matches.
- Compared the package and Lean sources with `b794e42b`: unchanged. Reused this
  reviewer's prior axiom audit of the two declarations used by Status,
  `Function.nonempty_fiber_iff_mem_range` and `Function.Pullback.comm`, both
  axiom-free. This does not claim all imported mathlib declarations are
  axiom-free.

Reviewer curation makes the operator/HS norm distinction explicit, names the
trivial zero-reference branch, and aligns the source map with the selected
finite-valued entropy interface and HMPB's channel supplement. No N0 correction
remains for the worker.

# Open objective: N1 — comparison and classical reconstruction

For arbitrary finite nonempty subsystem indices, expose the actual quantum
marginal comparison and its completion fiber. For finite classical
observations, prove existence and uniqueness of the conditionally independent
completion, including zero-mass overlap values. Connect its observations to
quantum partial traces by diagonal embedding, and exhibit the strict
independent/correlated control.

This is N1 of [PROPOSAL.md](PROPOSAL.md), section 9. Infrastructure alone does
not close it.

# Accepted foundation

- Preserve the proposal's mathematical scope, equality of actual density
  matrices, fixed factor order `A,B,C`, and inclusion of singular states.
- Keep Lean v4.33.1, inherited mathlib v4.33.1, and Amalgam pinned at
  `3c4d560721018ede2f9af7e01e91e95cfb076a1e`. Leave the sibling Amalgam
  repository and its review untouched.
- Use the right-associated matrix representation, ordinary trace, lawful
  density operators, finite real-valued distributions, and the actual Amalgam
  pullback as the datum carrier with readable projection aliases.
- PLAN is the design reference; module boundaries follow consuming proofs.
  Defer the entropy/Petz implementation to its milestones. No unused spectral,
  channel, or general analytic infrastructure is required for N1.

# Current obligations

## N1.1 — Actual marginal comparison and completion fiber

Implement `Density`, binary partial traces, and the tripartite marginals.
Prove entrywise computation, linearity, positivity and trace preservation,
and equality of the two ways to obtain the `B` marginal. Define `compare`
through `Function.Pullback.lift` using that commuting square.

Identify `Completion d` with the subtype carrying both actual marginal
equations using Amalgam's fiber API. Expose the underlying-state computation
laws of this equivalence. The closing claim must concern these marginals and
this comparison, not an unrelated function with analogous fiber behavior.

## N1.2 — Classical reconstruction at full finite generality

Implement the prescribed gluing formula and `CondIndep` using actual
marginals. Prove normalization, both marginal laws, conditional independence,
uniqueness among conditionally independent completions, and surjectivity of
the classical comparison. State the closing unique-existence claim explicitly.

The zero-mass case must use nonnegativity and marginal sums to force the
corresponding joint masses to zero. No full-support hypothesis is allowed.

## N1.3 — Diagonal observations and the strict classical control

Prove diagonal embedding injective and lawful, and prove that it commutes
with marginal maps and comparison. Exhibit the independent and correlated
fair-bit distributions with constant `B`: equal supplied marginals, distinct
joint distributions, conditional independence of the first, and failure of
conditional independence of the second. Realize the constant value inside a
two-element `B`, exercising the zero-mass branch.

Transport their marginal equality and distinctness to the quantum comparison
through the embedding laws. Operational quantum Markovness, diagonal Petz
recovery, and entropy are later obligations; describe only the distinction
actually established at N1.

# Verification and submission

Run the root Lean build (`nix develop -c lake build`), formatting and
`nix flake check`, and `uv run scripts/witnesses.py`. Inspect project Lean
sources for unfinished proofs and axioms. Audit transitive axioms of the N1
closing comparison/fiber, gluing/uniqueness, embedding, and control declarations,
recording the exact selection and results. Check direct imports and update the
root-imported Status manifest to cover the public N1 claims at their advertised
generality. Update README and proposal built status to the submitted evidence;
acceptance is the reviewer's decision.

Work from this file and complete N1.1–N1.3. Rewrite `REVIEW.md` as
`READY FOR REVIEW`, `Turn: reviewer`, with the exact implementation revision,
evidence for every obligation, verification results, and remaining limitations.
Merely replying in chat is not a submission.
