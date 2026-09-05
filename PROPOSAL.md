# Anamnesis

*Exact recovery from overlapping states*

## Status and purpose

This is the founding proposal for a new Lean 4 project, `anamnesis`, with
namespace `Anamnesis`. It specifies work to implement and prove. No Anamnesis
implementation, verification, or acceptance is claimed here.

The central question is:

> Given two finite-dimensional quantum states agreeing on their overlap,
> characterize exactly when they admit a Markov completion, construct that
> completion, and prove its uniqueness within the Markov class.

The answer must distinguish overlap agreement, existence of a joint state,
and exact recovery through the overlap. A distinguished completion does not
by itself identify the actual state that produced the observations.

This is a formalization and synthesis of established recovery theory. Its
value is an explicit, checked reconstruction contract with strict controls
and a connection to the comparison-and-fiber language of Amalgam. Do not
present the underlying quantum Markov theorems as new discoveries.

## 1. The stake

An observation discards information. Two observations can agree about their
shared part while failing to describe any common whole. Even when a whole
exists, the observations may leave many possible wholes.

Anamnesis asks when additional structure permits an exact return. Recovery
must be an actual operation, with its inputs and laws visible. The primary
datum consists of both supplied marginals. The recovery map may depend on
that datum; it must not depend on an unknown joint state supplied secretly
as an extra parameter.

The finite classical case is a calibration. Consistent distributions on
`AB` and `BC` admit a joint distribution obtained by conditional-independent
gluing. Quantum states introduce a sharper separation: consistent overlap
data can fail to have any joint state, or can have joint states while having
no Markov completion.

The project's information quantity is conditional mutual information. Its
place in the theory is earned by an equivalence with an operational recovery
property, rather than by naming it a measure of some further phenomenon.

## 2. Lineage and how to find the existing work

The local lineage is:

```text
/home/typh/dev/diaspora
/home/typh/dev/gardenpath
/home/typh/dev/meno
/home/typh/dev/theaetetus
/home/typh/dev/descent
/home/typh/dev/amalgam
```

These are sibling directories of `/home/typh/dev/anamnesis`; their contents
are not part of this repository.

The earlier projects explore graph obstruction, shared descriptions,
information loss, partition functions, and reconstruction from defects.
They are useful context and possible theorem sources. They do not impose
their physical interpretations or module structures on Anamnesis.

### Amalgam: the immediate mathematical foundation

Read `/home/typh/dev/amalgam/README.md`, then the relevant source files below.
Its `PROPOSAL.md`, Section 31, records its completed scope; its `REVIEW.md`
is COMPLETE and must remain so while this new program is developed.

Amalgam's accepted final implementation candidate is
`24078ce203c75ecce15754c9c8fd8c21ed085e75`; its acceptance and closure were
recorded in commit `3c4d5607`. At that snapshot it uses Lean 4.33.1 and
mathlib v4.33.1 and has an Apache-2.0 license. Inspect the actual dependency
metadata when configuring the new project.

| Source relative to the Amalgam root | What to reuse or understand |
| --- | --- |
| `Amalgam/Core/Fiber.lean` | Fibers as `{x // f x = y}`; `Nonempty` for existence, `Subsingleton` for uniqueness; `Function.nonempty_fiber_iff_mem_range`, `Function.injective_iff_subsingleton_fiber`, and `Equiv.fiberCongr` |
| `Amalgam/Core/Comparison.lean` | mathlib's `Function.Pullback`; `Function.Pullback.lift`, its projection laws and universal property; `fiberLiftEquiv` and the existence/uniqueness criteria |
| `Amalgam/Core/Reduction.lean` | Observation quotients and the exact binary lifting criterion, if an actual comparison in Anamnesis consumes them |
| `Amalgam/System/Restriction.lean` | Restriction systems, compatible families, commuting observations, and naturality |
| `Amalgam/System/ZigzagClassification.lean` | The completed general information-boundary result; useful context, not a quantum marginal theorem |
| `Amalgam/Status.lean` | A model of a root-imported manifest that states public claims as exact typed examples |

The immediate physical instance uses the Core comparison API: global density
operators map to a pullback of marginalization maps. It does not require
forcing the quantum problem into Amalgam's five-context zigzag construction.
That construction varies fine restriction systems and classifies attainable
image sets. Here the subsystem spaces and marginalization operations are
fixed, and the varying object is the joint density operator.

Prefer a pinned dependency on Amalgam and import the specific modules used.
The sibling checkout can support development; record a reproducible package
source and revision before claiming a reproducible build. Do not assume a
remote URL exists. Do not import the root `Amalgam` module merely for one
lemma: it also imports models and the Status manifest. Search the selected
mathlib revision before duplicating any generic result.

### Descent: a useful recognition, not an inherited sign theorem

`/home/typh/dev/descent/Descent/Core/Defect.lean` defines

```text
Descent.defect K a b = K a + K b - K (a ⊓ b) - K (a ⊔ b).
```

For the square with bottom `B`, sides `AB`, `BC`, and top `ABC`, assigning
the marginal entropies to `K` makes that expression conditional mutual
information. This is a direct algebraic recognition. Its nonnegativity and
recovery meaning require quantum-state theorems. Descent's finite Gibbs
realization results are about a different realization class.

Record this connection in the exposition. Add a dependency or bridge module
only if it is actually consumed; no general lattice-defect development is
needed to prove the reconstruction theorem.

## 3. Prior mathematics and proof sources

Read the primary statements and proofs, including their support conventions.
Do not use an abstract, a citation, or numerical agreement as a Lean proof.

1. Hayden, Jozsa, Petz, and Winter,
   [*Structure of states which satisfy strong subadditivity of quantum entropy
   with equality*](https://arxiv.org/abs/quant-ph/0304007), especially Sections
   II, IV, and V. This supplies the classical comparison, equality/recovery
   connection, and structural characterization of quantum Markov states.
2. Di Giorgio, Mateus, and Mera,
   [*Recoverability from direct quantum correlations*](https://arxiv.org/abs/1902.10087),
   especially Theorem 2. This is the direct source for the normal-operator
   criterion on the two supplied marginals.
3. Di Giorgio and Mateus,
   [*On the complexity of finding the maximum entropy compatible quantum
   state*](https://arxiv.org/abs/2005.13371), Section 4, Lemmas 4.1–4.2.
   This gives a useful consolidated account of recovery and the criterion.
   Its computational-complexity and tree-reconstruction programs are outside
   this proposal's endpoint.

Some presentations simplify formulas under invertibility assumptions.
Anamnesis must state and prove the support treatment needed by its own
contract. Density of faithful states alone does not settle a theorem whose
inverse or logarithm becomes singular at the boundary.

A source map in the project should identify which results are already in
mathlib, which are imported from another formal library, and which must be
proved locally. Preserve attribution in the corresponding modules.

## 4. The fixed objects and observation datum

Work with three arbitrary finite-dimensional complex Hilbert spaces
`H_A`, `H_B`, `H_C`, each of positive dimension. One-dimensional factors are
allowed. The first implementation may use matrices indexed by arbitrary
finite nonempty types; qubits alone do not meet the theorem's generality.

Write `D(H)` for positive semidefinite operators of trace one. Singular
density operators, pure states, and rank-deficient marginals are included.
State equality means equality of density operators in the fixed spaces.
No quotient by spectra, eigenvalue lists, or unitary orbits is the target.

Let

\[
P = {(\\sigma\_{AB},\\tau\_{BC}) :
\\operatorname{Tr}_A\\sigma_{AB}=\\operatorname{Tr}_C\\tau_{BC}}.
\]

This is the pullback of the two maps into `D(H_B)`. Call membership
**overlap agreement**. Avoid using one word, such as "compatible", for both
this equation and the existence of a joint state.

The comparison is

\[
\\Phi : D(H_A\\otimes H_B\\otimes H_C)\\longrightarrow P,
\\qquad
\\Phi(\\rho)=(\\operatorname{Tr}\_C\\rho,\\operatorname{Tr}\_A\\rho).
\]

For `d : P`, the ordinary completion fiber is

\[
\\operatorname{Completion}(d)={\\rho:\\Phi(\\rho)=d}.
\]

Define this through the actual partial traces and identify it with the
generic comparison fiber. In particular, the two marginal equations must
appear in the closing fiber identification.

Use a fixed tensor-factor order `A,B,C`. Tensor associators, swaps, identity
extensions, and partial traces must have explicit computation laws. Operator
products below act on the common tripartite space by identity extension;
they are not products of matrices of incompatible sizes.

## 5. Recoverability and the central theorem

Define `Markov rho` operationally: there exists a completely positive,
trace-preserving linear map `R : B(H_B) → B(H_B ⊗ H_C)` such that

\[
\\rho=(\\mathrm{id}_A\\otimes R)(\\rho_{AB}).
\]

Here `rho_AB` is the actual marginal of `rho`. Prove the resulting
`R(rho_B) = rho_BC` law. The requirement is exact recovery on this state;
it is not an assertion that tracing out `C` after `R` is the identity on
every possible input on `B`.

Define entropy with the convention `0 log 0 = 0`, using natural logarithms.
The required entropic bridge is

\[
\\operatorname{Markov}(\\rho)
\\quad\\Longleftrightarrow\\quad
I\_\\rho(A:C\\mid B)
=S(\\rho\_{AB})+S(\\rho\_{BC})-S(\\rho_B)-S(\\rho)=0.
\]

This is the finite-dimensional recovery/equality result of
[Hayden–Jozsa–Petz–Winter](https://arxiv.org/abs/quant-ph/0304007).
Strong subadditivity and the necessary equality theory must be imported as
proved results or established. Defining `Markov` by the desired normality
test and then calling the test a recovery theorem would not meet this contract.

For `d = (sigma_AB, tau_BC) : P`, set `gamma_B` to the common marginal.
Use the inverse square root on its support, zero on its kernel. With tensor
identities suppressed, define

\[
\\Theta_d=\\tau\_{BC}^{1/2}\\gamma_B^{-1/2}\\sigma\_{AB}^{1/2},
\\qquad r_d=\\Theta_d\\Theta_d^\*.
\]

The prescribed algebraic test is normality,
`Theta_d * Theta_d† = Theta_d† * Theta_d`. The central completion statement is

\[
\\bigl(\\exists\\rho,\\ \\Phi(\\rho)=d\\ \\land\\ \\operatorname{Markov}(\\rho)\\bigr)
\\quad\\Longleftrightarrow\\quad
\\Theta_d\\Theta_d^*=\\Theta_d^*\\Theta_d.
\]

When the test holds, the completion is `r_d` and is unique among Markov
completions. This is the marginal criterion of
[Di Giorgio–Mateus–Mera, Theorem 2](https://arxiv.org/abs/1902.10087).

Package the result as an equivalence between the subtype of Markov joint
states and the subtype of overlap-agreeing data satisfying the algebraic
test. Its forward function must be the original comparison, and its inverse
must be the displayed reconstruction. Prove both round trips:

```text
compare (recover d) = d
recover (compare rho) = rho                 -- for Markov rho
```

Also expose the pointwise fiber theorem: the Markov completion fiber is
always a subsingleton and is nonempty exactly under the test. Normality
failing says that no Markov completion exists; it does not say the ordinary
completion fiber is empty.

For a datum admitting recovery, the entropy bridge yields the exact law

\[
S(r_d)-S(\\rho)=I\_\\rho(A:C\\mid B)
\\quad\\text{for every }\\rho\\in\\operatorname{Completion}(d).
\]

Prove this consequence and the resulting unique maximum-entropy property
within that fiber. No general algorithm for maximizing entropy over arbitrary
quantum marginal constraints is required. This interpretation of the
completion is also discussed in
[Di Giorgio–Mateus, Section 4](https://arxiv.org/html/2005.13371v1).

## 6. The recovery operation and singular supports

The proof must construct a channel as well as a density operator. For the
datum above, the support-defined Petz expression is

\[
R_d^0(X)=\\tau\_{BC}^{1/2}
\\bigl((\\gamma_B^{-1/2}X\\gamma_B^{-1/2})\\otimes I_C\\bigr)
\\tau\_{BC}^{1/2}.
\]

Let `P_B` be the support projection of `gamma_B`. Prove the support
containments supplied by the two marginal equations. Prove complete
positivity and the trace identity for `R_d^0`; on the full input algebra its
trace is `Tr(P_B X)`, so it cannot simply be declared trace-preserving there.

Use a stated full-channel extension, for example

\[
R_d(X)=R_d^0(X)+\\operatorname{Tr}((I_B-P_B)X),\\tau\_{BC}.
\]

Prove it is CPTP and agrees with the support formula on the relevant inputs.
The supplement is fixed from the supplied datum. Its behavior outside the
support does not change the recovered joint state; do not claim uniqueness
of the entire channel from uniqueness of the completion.

Separate unconditional laws from conditional ones. For every overlap-agreeing
datum, establish positivity, normalization, and the `BC` marginal of the
candidate output. Preservation of the supplied `AB` marginal is a further
condition, to be related exactly to the main criterion. Giving a formula a
return type that already contains both marginal equations is not a proof.

The map is calibrated from `tau_BC` and `gamma_B`. Every explanation of
"recovery from AB" must keep this supplied information visible. Recovery
does not infer `tau_BC` from `sigma_AB` alone. These support and calibration
conventions implement the support-qualified Petz formula in
[the equality theorem, Section IV](https://arxiv.org/abs/quant-ph/0304007).

## 7. Classical calibration and strict controls

For finite nonempty sample spaces and probability distributions `p_AB`,
`p_BC` with common `p_B`, construct

\[
p\_\*(a,b,c)=
\\begin{cases}
p\_{AB}(a,b)p\_{BC}(b,c)/p_B(b),&p_B(b)>0,\\
0,&p_B(b)=0.
\\end{cases}
\]

Prove normalization, both marginal equations, conditional independence,
and uniqueness among conditionally independent completions, including the
zero-mass case. Embed distributions as diagonal density operators and prove
that the quantum construction specializes to this classical formula. The
classical comparison is surjective; injectivity is a separate question.

Maintain four controls through the production comparison and recovery API:

| Control | Required certificate |
| --- | --- |
| Overlap agreement without a joint state | Two Bell-pair marginals on `AB` and `BC` have the same maximally mixed `B` marginal, but the ordinary completion fiber is empty |
| Joint state without a Markov completion | Explicit marginal data with an exhibited joint state and an empty Markov completion fiber |
| Markov completion and exact reconstruction | Explicit data passing the test, with the recovered state, both marginal laws, Markovness, and uniqueness in that class |
| Markov completion does not determine the actual joint state | Two distinct states with the same marginal datum, one Markov and one non-Markov; reconstruction selects the former |

For the first control, establish the pure-marginal extension lemma: any
extension of a pure `AB` state factors as that state tensored with a state
on `C`. Apply it to Bell pairs rather than invoke a slogan about monogamy.

For the second, investigate the three-qubit W state
`(|001> + |010> + |100>)/sqrt(3)` and its `AB`, `BC` marginals first. It
supplies an immediate candidate joint state; nonexistence of a Markov
completion must still receive an exact certificate through the criterion or
proved structural theory. Positive conditional mutual information of the W
state alone would not exclude a different Markov completion with its marginals.
Settle this control during reconnaissance and commit the verified witness.

For the fourth, use a constant `B` and two fair bits `A,C`: the independent
distribution and the distribution with `A=C` have equal supplied marginals.
Embed both diagonally. This can also supply the third control. Include a
rank-deficient overlap example even if the basic constant-`B` example is
represented by a one-dimensional space: realize a constant value inside a
two-dimensional `B` space to exercise the support branch.

No minimal dimension claim is needed. Numerical experiments can locate or
check examples; the distinguishing statements must be exact Lean theorems.

## 8. Formalization choices and dependency reconnaissance

Begin by reading the new project's local instructions and this proposal.
Inspect Amalgam's specific interfaces and the pinned mathlib sources before
choosing representations. The initial baseline is the Lean/mathlib pair used
by the accepted Amalgam snapshot. Coordinate any version change rather than
assuming two independently chosen mathlib revisions will compose.

Useful existing files in that mathlib checkout include:

```text
Mathlib/LinearAlgebra/Matrix/PosDef.lean
Mathlib/LinearAlgebra/Matrix/Trace.lean
Mathlib/LinearAlgebra/Matrix/Kronecker.lean
Mathlib/Analysis/Matrix/Spectrum.lean
Mathlib/Analysis/Matrix/HermitianFunctionalCalculus.lean
Mathlib/Analysis/CStarAlgebra/CompletelyPositiveMap.lean
Mathlib/Probability/ProbabilityMassFunction/Basic.lean
```

These are reconnaissance pointers, not a claim that mathlib already contains
density matrices, all required partial-trace laws, entropy equality theory,
or the closing theorem. Search by declarations as well as filenames. Reuse
the CP-map interface where it fits; if a finite-matrix channel representation
is preferable, prove its complete-positivity meaning and provide the needed
bridge instead of defining "channel" as an arbitrary function on states.

Keep the quantum matrix algebra and the classical probability layer small
enough to be consumed by this theorem. Generic mathematics should have
generic names and hypotheses; witness-specific calculations belong in Models.
Do not create a broad quantum SDK, a general category of physical theories,
or an arity ladder as prerequisites.

A suggested dependency shape is:

```text
State / Marginal / Channel
          |
          +--> Comparison --> Classical calibration and controls
          |
Support / Entropy / Recovery
          |
       Markov --> Completion classification --> final controls
          |
        Status (imported only by the root aggregator)
```

Actual module boundaries should follow proofs that consume them. The full
Hayden–Jozsa–Petz–Winter direct-sum decomposition may be used as a proof
route; separately exporting its entire theory is not an additional endpoint.
Entropy equality is substantive theorem work. If missing from dependencies,
record and discharge that obligation rather than assuming it in a structure
field or silently reducing the scope to a syntactic Petz fixed-point test.

Matrix coordinates are a representation choice. Include the transport laws
needed to show that local unitary changes of basis preserve the comparison,
the criterion, and reconstruction. No classification up to arbitrary changes
of subsystem decomposition is requested.

## 9. Milestones

Each milestone has one closing claim and must identify its exact theorem
statements before implementation. Exploratory scripts support the claim;
they do not replace it. The stages below serve the one reconstruction target.

### N0 — Establish the proof route and concrete contract

Produce a source-to-obligation map, a mathlib/Amalgam API inventory, the chosen
state/channel/support conventions, and the theorem signatures for the final
equivalence. Settle the candidate for the second strict control and test
singular examples. Identify the actual dependency chain for the entropy
equality theorem. Set up a reproducible Lake package and the single review
artifact. An API inventory is an outcome of this stage, not final completion.

### N1 — The comparison and classical reconstruction

Implement lawful states and marginalization sufficient to expose the actual
comparison fiber. Establish the finite classical gluing theorem, its
conditional uniqueness, and the independent/correlated control. Prove the
diagonal connection as the quantum infrastructure becomes available. The
closing claim names the actual marginals, not an abstract function with the
same cardinal behavior.

### N2 — Support-correct quantum recovery

Establish the matrix/channel/support laws, the Petz candidate and full CPTP
extension, and their unconditional properties. Prove the Bell obstruction
through the production API. The closing claim supplies an actual operation
with precisely stated preservation laws, including singular supports.

### N3 — Exact Markov completion

Prove the operational/entropic bridge, the algebraic necessary-and-sufficient
criterion, and the equivalence with both round trips. Establish uniqueness
within the Markov fiber and the entropy-gap consequence. Close the ordinary-
completion/non-Markov-completion separation through the chosen exact witness.
No general quantum marginal decision algorithm is part of this milestone.

### N4 — Closure and interpretation

Complete all four controls, diagonal specialization, and required transport
laws. Audit the public mathematical account against typed Status examples.
Map every obligation of this proposal to its compiled evidence. Record the
scope boundary and close the program if no required theorem remains.

Do not create further milestones solely because related recovery results
exist. A newly discovered obstruction to this contract must be addressed
explicitly in review, not hidden by weakening the definitions.

## 10. Verification and review discipline

The new repository has exactly one active coordination artifact, root
`REVIEW.md`. This proposal owns the enduring contract; README describes what
is built; `Anamnesis/Status.lean` mirrors every load-bearing factual README
claim as a typed example at the advertised generality.

The review artifact starts with:

```text
State: READY FOR WORK | READY FOR REVIEW | RETURNED | COMPLETE
Turn: worker | reviewer | none
Candidate: <exact implementation revision or —>
```

Use one value per line. Workers submit the exact candidate and evidence for
each current obligation; reviewers inspect the real objects and either
return bounded corrections or accept unconditionally. Chat summaries do not
replace the submission artifact. Acceptance updates this proposal's built
status and opens only the next necessary objective, or records completion.

Required checks are the root Lean build, the project's format and flake
checks, source searches for unfinished proofs and new axioms, and an axiom
audit with its selection stated exactly. Standard Lean axioms such as
`propext`, `Quot.sound`, and `Classical.choice` are permitted and must be
reported accurately; neither `sorry` nor new project axioms close a milestone.
Mathematical constructions may be noncomputable without being unproved.

Audit direct project imports against actual use, including new modules.
Distinguish public declarations from generated and internal constants when
reporting counts. State support, dimension, positivity, and channel
hypotheses in the public descriptions. A full-rank intermediate lemma does
not certify a singular-state claim.

Keep physics and computational claims equally disciplined: an explicit
formula is not automatically a polynomial-time algorithm, a numerical
tolerance test is not exact normality, and a named recovery operation is
not a unique channel unless that stronger statement is proved.

## 11. Role in the larger consciousness investigation

The motivating investigation concerns how overlapping perspectives can
constrain or recover a shared world. Anamnesis provides a physical instance
of that question, with density operators, marginalization, and admissible
operations specified independently of their eventual interpretation.

A later consciousness model must say what represents a perspective, what
information it has access to, what the overlap represents, and whether its
reconstruction target is a physical state, an inferred state, or experienced
content. Those semantic commitments are not established by a quantum
Markov theorem alone.

Keep three boundaries visible in explanations of the result:

- The recovery channel uses supplied information about the other marginal.
- A unique Markov completion need not be the actual joint state.
- Exact recoverability and irreducible joint information are different
  properties; their roles in a theory of experience require an argument.

The name Anamnesis gives the program its question about recovery. It does
not assume that every forgotten distinction can be restored.

## 12. Completion and the research horizon

The declared scope is complete when:

1. The physical comparison and its fibers are identified through real
   partial traces, with the classical specialization checked.
2. The exact Markov completion criterion holds for arbitrary finite
   dimensions, including singular states, with an actual CPTP recovery
   operation and both round trips.
3. Markovness has its proved conditional-mutual-information meaning, and
   completion uniqueness and the entropy-gap law are established.
4. The four controls separate every claimed distinction through the same API.
5. The support and transport conventions, public claims, dependencies, and
   proof assumptions pass the closure audit.

This program does not classify all states in every quantum marginal fiber.
Approximate recovery, noisy tomography, many-body trees or cycles, dynamics,
infinite-dimensional systems, computational complexity, and a substantive
theory of subjects require new questions. They do not become automatic debt
of the finite exact reconstruction theorem.

The final result should let a reader answer three questions without changing
the meaning of any word halfway through:

> Do these perspectives agree? Can they belong to one state? Can that state
> be recovered exactly through their overlap, under the declared class?
