import WoodinMouse.CriticalPoint
import WoodinMouse.Extender
import WoodinMouse.ComparisonKernel
import WoodinMouse.SnakeAudit
import WoodinMouse.Premouse
import WoodinMouse.RedTeam

/-!
# Woodin-Mouse v2.0: Proof-Carrying Code & Snake Lemma Micro-Kernel Root
Conservatively unifies the v1.0 2LTT Strict Layer (`CriticalPoint`, `Extender`,
`ComparisonKernel`) with the v2.0 Proof-Carrying Code (PCC) and Homological
Snake Lemma Gatekeeper (`SnakeAudit`, `Premouse`, `RedTeam`).

* `WoodinMouse.CriticalPoint`    : Locks critical point κ, Kunen's boundary, and embedding composition.
* `WoodinMouse.Extender`         : Encodes self-modifications with Kummer binary carry ratchets.
* `WoodinMouse.ComparisonKernel` : Verifies step transitions, traces, and step-indexed inverse horizon.
* `WoodinMouse.SnakeAudit`       : Two-row short exact sequence & diagram-chasing `δ : ker → coker`.
* `WoodinMouse.Premouse`         : Stage 1 structured parser, `PCCWitness`, and `VerifiedMouse` promotion.
* `WoodinMouse.RedTeam`          : Uninhabited-witness impossibility proofs for adversarial exploits.
-/
