import WoodinMouse.CriticalPoint
import WoodinMouse.Extender
import WoodinMouse.ComparisonKernel

/-!
# Woodin-Mouse: 2LTT Strict Layer Root Module
Entry point for the discrete combinatorial scaffolding of the minimal toy-mouse
runtime. Coordinates elementary embeddings, Kummer-ratcheted extender proposals,
and the verified finite co-iteration comparison state machine.

* `WoodinMouse.CriticalPoint`    : Locks critical point κ, Kunen's boundary, and embedding composition.
* `WoodinMouse.Extender`         : Encodes self-modifications with Kummer binary carry ratchets.
* `WoodinMouse.ComparisonKernel` : Verifies single/multi-step safety invariants and finite convergence.
-/
