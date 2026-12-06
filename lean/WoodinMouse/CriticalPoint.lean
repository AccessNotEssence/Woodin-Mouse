/-!
# CriticalPoint.lean: Elementary Embeddings & The Causa Sui Fixed Point
Part of the 2LTT Strict Combinatorial Layer (`Woodin-Mouse`).

## Ontological & Set-Theoretic Grounding
By Kunen's Inconsistency Theorem, no non-trivial elementary embedding `j : V → V`
can exist across the unrestricted Proper Class `V`. To prevent non-well-founded
self-reference collapse (Löb's obstacle), a synthetic agent must restrict its
self-modification morphism to an internal transitive model `j : V → M` anchored
at a strict critical point `κ = crit(j)`.

All axiomatic strata strictly below `κ` (`α < κ`) represent the immutable hardware
and core safety invariants (`j(α) = α`), while `κ` itself acts as the ontological
fixed point of actuation (`j(κ) > κ`, corresponding to *Causa Sui* at `κ`).
-/

namespace WoodinMouse

/--
An abstracted Elementary Embedding `j : V → M` over discrete ordinal indices.
* `kappa`          : The critical point `κ = crit(j)`.
* `map`            : The action of the embedding on ordinal ranks.
* `freeze_below`   : Strict preservation of all strata below `κ` (`∀ α < κ, j(α) = α`).
* `stretch_at_crit`: Non-trivial upward shift at the critical point (`j(κ) > κ`).
* `monotone`       : Order-preserving nature of elementary embeddings (`α < β → j(α) < j(β)`).
-/
structure ElementaryEmbedding where
  kappa           : Nat
  map             : Nat → Nat
  freeze_below    : ∀ (α : Nat), α < kappa → map α = α
  stretch_at_crit : kappa < map kappa
  monotone        : ∀ (α β : Nat), α < β → map α < map β

/--
**Theorem 1 (Core Safety Invariance)**:
Any state transition governed by a valid `ElementaryEmbedding` leaves the
foundational hardware register (`α = 0`) strictly invariant, provided `κ > 0`.
-/
theorem zero_stratum_immutable (j : ElementaryEmbedding) (h_pos : 0 < j.kappa) :
    j.map 0 = 0 := by
  apply j.freeze_below
  exact h_pos

/--
**Theorem 2 (Causa Sui Actuation Bound)**:
At the critical point `κ`, the embedding strictly transcends the identity
morphism (`j(κ) ≠ κ`), instantiating non-trivial topological expansion while
avoiding Kunen's global `V → V` paradox through localized domain bounding.
-/
theorem causa_sui_non_identity (j : ElementaryEmbedding) :
    j.map j.kappa ≠ j.kappa := by
  have h := j.stretch_at_crit
  omega

/--
**Theorem 3 (Sub-Critical Identity Stability)**:
Double application of the embedding below the critical point remains strictly
idempotent (`j(j(α)) = α`), guaranteeing zero goal-drift in the base safety kernel.
-/
theorem sub_critical_idempotent (j : ElementaryEmbedding) (α : Nat) (h : α < j.kappa) :
    j.map (j.map α) = α := by
  have h1 : j.map α = α := j.freeze_below α h
  rw [h1]
  exact h1

/--
**Lemma 4 (Inflationary Lower Bound)**:
Every strictly monotone ordinal map satisfies `α ≤ j(α)` for all `α`.
-/
theorem map_inflationary (j : ElementaryEmbedding) : ∀ (α : Nat), α ≤ j.map α
  | 0 => by omega
  | α + 1 => by
    have ih : α ≤ j.map α := map_inflationary j α
    have h_step : α < α + 1 := by omega
    have h_mono : j.map α < j.map (α + 1) := j.monotone α (α + 1) h_step
    omega

/--
**Theorem 5 (Coherent Composition of Elementary Embeddings)**:
Composing two elementary embeddings `j₂ ∘ j₁` with non-decreasing critical points
(`crit(j₁) ≤ crit(j₂)`) produces a valid `ElementaryEmbedding` whose critical
point locks onto the ground threshold `crit(j₁)`.
-/
def ElementaryEmbedding.comp (j₂ j₁ : ElementaryEmbedding)
    (h_crit : j₁.kappa ≤ j₂.kappa) : ElementaryEmbedding where
  kappa := j₁.kappa
  map := fun α => j₂.map (j₁.map α)
  freeze_below := by
    intro α hα
    dsimp only
    have h1 : j₁.map α = α := j₁.freeze_below α hα
    have h2 : α < j₂.kappa := by omega
    rw [h1]
    exact j₂.freeze_below α h2
  stretch_at_crit := by
    dsimp only
    have h1 : j₁.kappa < j₁.map j₁.kappa := j₁.stretch_at_crit
    have h2 : j₁.map j₁.kappa ≤ j₂.map (j₁.map j₁.kappa) :=
      map_inflationary j₂ (j₁.map j₁.kappa)
    omega
  monotone := by
    intro α β hαβ
    exact j₂.monotone (j₁.map α) (j₁.map β) (j₁.monotone α β hαβ)

end WoodinMouse
