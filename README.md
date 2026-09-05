# anamnesis

Anamnesis is a Lean 4 project about exact recovery from overlapping quantum
states. Its central question is:

> Given two finite-dimensional quantum states agreeing on their overlap,
> characterize exactly when they admit a Markov completion, construct that
> completion, and prove its uniqueness within the Markov class.

The answer must distinguish overlap agreement, existence of a joint state, and
exact recovery through the overlap. No theorem of that program is claimed yet.
At this revision the repository holds the proof plan, the exact witness
arithmetic, and a Lake package that builds against pinned dependencies.

## Where things are

| File | Role |
| --- | --- |
| [PROPOSAL.md](PROPOSAL.md) | The enduring contract: objects, definitions, milestones, review discipline |
| [PLAN.md](PLAN.md) | The proof plan: conventions, API inventory, source-to-obligation map, proof route, planned signatures, witness calculations |
| `REVIEW.md` | The single active coordination artifact |
| `Anamnesis/Status.lean` | Typed manifest mirroring every load-bearing claim below |
| `scripts/witnesses.py` | Exact sympy arithmetic for the W-state certificate and the singular-support branch |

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

`Anamnesis/Status.lean` certifies exactly two things at this revision, and the
project claims nothing further: Amalgam's fiber and pullback API is reachable at
the pinned revision, through examples using `Function.nonempty_fiber_iff_mem_range`
and `Function.Pullback.comm`; and the seven mathlib modules named as dependency
reconnaissance exist there, through the manifest's imports of positive
semidefiniteness, the matrix spectrum, the Hermitian functional calculus,
Kronecker products, the matrix trace, completely positive maps, and probability
mass functions.

The manifest is imported only by the root `Anamnesis` aggregator, so a full build
checks it and a stale claim above breaks compilation. It grows as results are
proved.
