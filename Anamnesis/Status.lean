import Amalgam.Core.Comparison
import Amalgam.Core.Fiber
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Status manifest

Every load-bearing mathematical claim `README.md` makes is restated here as an `example` with an
explicit type. Renaming, weakening, or deleting a result breaks this file, which is what makes
stale prose detectable. Generic claims are mirrored at the generality the README advertises.

No library module imports this file; only the root `Anamnesis` aggregator does, so the manifest
compiles with every build.

At this revision the project claims no theorem of its own. What the file certifies is the
foundation the proposal names: the pinned Amalgam comparison and fiber API is reachable, and the
mathlib modules listed as dependency reconnaissance exist at the pinned revision. The imports
above are the evidence; the examples below check that the Amalgam names are usable, not merely
that its files parse. Both sections grow as results are proved.
-/

universe uX uY uL uR uB

namespace Anamnesis.Status

/-! ## Amalgam fibers -/

section Fiber

variable {X : Type uX} {Y : Type uY}

/-- A fiber is nonempty exactly over a reached value. -/
example (f : X → Y) (y : Y) : Nonempty {x // f x = y} ↔ y ∈ Set.range f :=
  Function.nonempty_fiber_iff_mem_range f y

end Fiber

/-! ## Amalgam comparison -/

section Comparison

variable {L : Type uL} {R : Type uR} {B : Type uB} {p : L → B} {q : R → B}

/-- The two local views of a compatible pair agree on the overlap. -/
example (c : p.Pullback q) : p c.fst = q c.snd :=
  Function.Pullback.comm c

end Comparison

end Anamnesis.Status
