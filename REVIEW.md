State: READY FOR WORK
Turn: worker
Candidate: —

# Objective: N1 — the comparison and classical reconstruction

For arbitrary finite nonempty subsystem indices, expose the actual quantum
marginal comparison and its completion fiber. For classical distributions,
prove that every overlap-agreeing pair has exactly one conditionally
independent completion, including zero-mass overlap values. Exhibit distinct
independent and correlated distributions with the same observations, and
connect these observations to quantum partial traces by diagonal embedding.

This is N1 of [PROPOSAL.md](PROPOSAL.md), section 9. The closing result is a
comparison and reconstruction theorem, not an inventory of matrix lemmas.

# Accepted foundation

N0 remains accepted at implementation revision `b5ed93b2` (submission
`05c8b4ac`, acceptance `03355b82`). Its package, API reconnaissance, and exact
matrix witness calculations establish the N0 endpoint; they do not establish
quantum theorems or a completed proof of Petz equality. Prior build and witness
verification is recorded in that acceptance revision and is reused here.

- [PROPOSAL.md](PROPOSAL.md) owns the mathematical contract, including singular
  states, operational Markovness, the four controls, and equality of actual
  density matrices. [PLAN.md](PLAN.md) is a revisable design reference.
- Preserve the Lean v4.33.1 / inherited mathlib v4.33.1 package and the Amalgam
  pin at `3c4d560721018ede2f9af7e01e91e95cfb076a1e`. Leave the sibling Amalgam
  repository and its COMPLETE review untouched.
- Use right-associated `A × (B × C)`, ordinary trace, positive semidefinite
  trace-one matrices, and finite real-valued distributions. Use the actual
  Amalgam pullback as the datum carrier, with readable projection aliases.
- Preserve capabilities and representations; the proposed file layout is not
  a requirement to build unused infrastructure.

# Current obligations

## N1.1 — Lawful states and the actual comparison

Implement `Density`, binary partial traces, and the tripartite marginals.
Prove entrywise computation, linearity, positivity and trace preservation,
and equality of the two ways to obtain the `B` marginal. Define `compare`
through `Function.Pullback.lift` using that commuting square.

Identify `Completion d` with the subtype carrying both actual marginal
equations, using Amalgam's fiber API. Expose the underlying-state computation
laws of this equivalence. An unrelated function or a second observation
carrier without its identification does not close this obligation.

## N1.2 — Classical reconstruction at full finite generality

Implement the prescribed gluing formula and `CondIndep` using actual
marginals. Prove normalization, both marginal laws, conditional independence,
uniqueness among conditionally independent completions, and surjectivity of
the classical comparison. The zero-mass branch must use nonnegativity and
marginal sums to force the corresponding joint masses to zero; no full-support
hypothesis is allowed. State the closing unique-existence claim explicitly.

## N1.3 — Diagonal observations and the strict classical control

Prove that diagonal embedding is injective, sends distributions to density
operators, and commutes with the marginal maps and comparison. Exhibit the
independent and correlated fair-bit distributions with constant `B`: prove
equal supplied marginals, distinct joint distributions, conditional
independence of the first, and failure of conditional independence of the
second. Realize the constant value inside a two-element `B` so the zero-mass
branch is exercised. Transport their marginal equality and distinctness to
the quantum comparison through the embedding laws.

Operational quantum Markovness, diagonal Petz recovery, and entropy are later
obligations. The N1 README must state the classical distinction actually
proved without claiming those later properties.

## N1.4 — Correct the witness script's exactness claim

`scripts/witnesses.py:437` uses `sp.N(cmi) > 0`, although the script describes
every check as exact and decimals as display-only. Replace that diagnostic
with exact evidence for the sign, or remove the redundant sign check and
adjust the reported count. Keep numerical display separate from pass/fail
decisions. The exact W-state `1/12` certificate is unaffected; this does not
reopen its accepted arithmetic. Update README and PLAN descriptions/output
to match the final script, including its description of the `AB | C` product
in the non-diagonal singular example.

# Direction beyond N1

The entropy proof route is provisional. PLAN now points directly to Petz 2003
sections 2–3; before N3 infrastructure work, the reviewer and worker must
resolve its precise equality lemmas and singular-support extension. The
parallel-sum outline does not yet provide those equality implications, and
Choi, Stinespring, and twirling are not mandatory prerequisites. This is a
later proof obligation, not a second active task for the N1 worker.

Canonical recovery in both tensor orders remains the intended route to the
normality criterion and Markov-fiber uniqueness. No direct-sum structure
theorem is presently required. CFC basics do not require the operator-norm
scope; reserve that scope for declarations whose hypotheses actually need it.

# Verification and submission

Run the root Lean build (`nix develop -c lake build`), formatting and
`nix flake check`, and `uv run scripts/witnesses.py`. Inspect every project
module for unfinished proofs and axioms. Audit the transitive axioms of the
N1 closing comparison/fiber, gluing/uniqueness, embedding, and control
declarations, recording their exact names and results. Check direct imports
and ensure the root-imported Status manifest covers the public N1 claims at
their advertised generality. Update README and proposal built status to the
evidence submitted; acceptance is the reviewer's decision.

Work from this file and complete the current round. Rewrite `REVIEW.md` as
`READY FOR REVIEW`, `Turn: reviewer`, with the exact implementation revision,
evidence for N1.1–N1.4, verification results, and any remaining limitations.
Merely replying in chat is not a submission.
