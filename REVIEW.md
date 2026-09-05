State: READY FOR REVIEW
Turn: reviewer
Candidate: b5ed93b2

# N0 submission — proof route and concrete contract

Candidate `b5ed93b2` submits milestone N0 of [PROPOSAL.md](PROPOSAL.md),
section 9. The closing claim: the concrete proof plan and the exact witness
calculations are recorded, and the initial package builds. No quantum theorem
and no Lean witness certificate is claimed.

## Evidence per obligation

| N0 obligation | Where | Evidence |
| --- | --- | --- |
| Source-to-obligation map | `PLAN.md`, "Source-to-obligation map" | 37 obligations from PROPOSAL sections 4–7, each with paper, theorem or equation number, stated hypotheses, status, milestone |
| mathlib/Amalgam API inventory | `PLAN.md`, "API inventory" | Every name verified by `rg` or a compiled probe in the pinned mathlib checkout; confirmed-absent list included |
| State/channel/support conventions | `PLAN.md`, "Conventions" C1–C10 | Index association, partial traces, density structure, `cfc`-based `invSqrt` and `supportProj`, local complete-positivity predicate with Kraus sufficient condition |
| Theorem signatures for the final equivalence | `PLAN.md`, "Planned signatures" | Lean-syntax documentation only; no axiom, no placeholder proof in the package |
| Exact W-state certificate and singular examples | `scripts/witnesses.py`; `PLAN.md`, "Exact witness calculations" | 93 exact sympy checks; `⟨001\|ΘΘ*\|001⟩ = 1/4`, `⟨001\|Θ*Θ\|001⟩ = 1/6`; Bell, constant-`B`, rank-deficient `B`, zero-mass classical gluing |
| SSA and canonical Petz dependency chain | `PLAN.md`, "Proof route" (a)–(c) | Each lemma marked AVAILABLE / LOCAL / LOCAL-HEAVY; SSA via parallel-sum joint concavity; Petz equality via the equality case of the same convexity; two-orders argument replaces the direct-sum structure theorem |
| Reproducible Lake package | `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Amalgam pinned by git at `3c4d560721018ede2f9af7e01e91e95cfb076a1e`; mathlib inherited at `0df444a3` (v4.33.1); Lean v4.33.1 |
| Single review artifact | this file | — |

## Findings the reviewer should weigh

- The converse of the section 6 conditional law
  (`Tr_C(r_d) = σ_AB → Θ normal`) is not in Di Giorgio–Mateus–Mera; it rests
  on the Petz equality theorem applied in both tensor orders. The proposal's
  statement stands; its proof cost moves to N3.
- The Hayden–Jozsa–Petz–Winter direct-sum structure theorem and Koashi–Imoto
  are off the critical path.
- Every quantum obligation is LOCAL or LOCAL-HEAVY; the pinned mathlib has no
  partial trace, channel, entropy, or SSA vocabulary.

## Closure of the returned round

The review of `75c6f63b` returned R1 (blocking) and R2–R5. All five are
applied in this candidate and nothing else changed:

- R1: proof route (a) step 3 now states the Anderson–Duffin characterization
  `L : T = max { Y : [[L − Y, −Y], [−Y, T − Y]] ≥ 0 }`, with the Schur
  complement on the `L − Y` corner.
- R2: step 5 states `T (L + sT)⁻¹ T = (1/s²)(sT − L : sT)` and notes that it
  equals `T² (L + sT)⁻¹` on the commuting pair actually used.
- R3: `Anamnesis/Status.lean` imports `Mathlib.LinearAlgebra.Matrix.Trace`;
  README says seven reconnaissance modules.
- R4: step 2 names both marginal sums of the doubly stochastic `p_ij`.
- R5: the planned signatures bind `ι` and `ιA' ιB' ιC'` in ambient blocks.

## Checks run

- `nix develop -c lake build`: success, 3036 jobs, zero Lean warnings.
- `nix flake check`: all seven checks pass.
- `rg -n 'sorry|axiom' Anamnesis Anamnesis.lean`: no matches.
- `uv run scripts/witnesses.py`: 93/93, exit 0.
