import WoodinMouse.CriticalPoint

/-!
# Extender.lean: Ultrapower Extender Proposals & Kummer Carry Ratchets
Part of the 2LTT Strict Combinatorial Layer (`Woodin-Mouse`).

## Mathematical & Architectural Context
In fine-structural inner model theory, an extender `E` captures a fragment of an
elementary embedding `j : M → N`, enabling localized ultrapower transitions
`Ult(M, E)` without requiring access to the completed proper class `V`.

In this micro-kernel, every self-modification request emitted by the agent is
compiled into an `ExtenderProposal` interlocked with a discrete base-2 Kummer
carry counter (`binaryCarryCount`), ensuring non-zero carry engagement before
advancing the ordinal hierarchy.
-/

namespace WoodinMouse

/--
Computes the discrete base-2 addition carry count between `a` and `b` across `fuel`
binary digits (the concrete `p = 2` instance of Kummer's valuation `v_2(C(a+b, a))`).
-/
def binaryCarryCount : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _ => 0
  | fuel + 1, a, b, carry =>
    let digitSum := (a % 2) + (b % 2) + carry
    let nextCarry := digitSum / 2
    nextCarry + binaryCarryCount fuel (a / 2) (b / 2) nextCarry

/--
Represents a localized `(κ, λ)`-Extender proposal submitted to the safety kernel.
* `crit`         : Proposed critical point `κ` where modification begins.
* `target`       : Target image ordinal `λ = j(κ)` bounding the ultrapower stretch.
* `carryRatchet` : Discrete Kummer carry witness required to engage the transition.
* `valid_stretch`: Proof witness that the extender strictly stretches `crit < target`.
-/
structure ExtenderProposal where
  crit          : Nat
  target        : Nat
  carryRatchet  : Nat
  valid_stretch : crit < target

instance : ToString ExtenderProposal where
  toString E :=
    s!"Extender(crit={E.crit}, target={E.target}, ratchet={E.carryRatchet})"

/--
Decidable check verifying whether an incoming `ExtenderProposal` respects the
ground kernel's immutable critical threshold `baseKappa` and maintains positive
Kummer carry engagement (`0 < E.carryRatchet`).
-/
def ExtenderProposal.isAdmissible (E : ExtenderProposal) (baseKappa : Nat) : Bool :=
  if baseKappa ≤ E.crit then
    if 0 < E.carryRatchet then true else false
  else
    false

/--
**Lemma (Sufficient Bounds for Admissibility)**:
Any extender proposal above `baseKappa` with a positive carry ratchet is admissible.
-/
theorem admissible_of_bounds (E : ExtenderProposal) (baseKappa : Nat)
    (h_base : baseKappa ≤ E.crit) (h_ratchet : 0 < E.carryRatchet) :
    E.isAdmissible baseKappa = true := by
  unfold ExtenderProposal.isAdmissible
  rw [if_pos h_base, if_pos h_ratchet]

/--
**Lemma (Admissibility Preserves Base Critical Point)**:
If an extender proposal is admissible with respect to `baseKappa`, its critical
point never violates the frozen sub-critical strata below `baseKappa`.
-/
theorem admissible_respects_base (E : ExtenderProposal) (baseKappa : Nat)
    (h : E.isAdmissible baseKappa = true) : baseKappa ≤ E.crit := by
  unfold ExtenderProposal.isAdmissible at h
  by_cases h1 : baseKappa ≤ E.crit
  · exact h1
  · rw [if_neg h1] at h
    contradiction

/--
**Lemma (Admissibility Enforces Positive Carry Ratchet)**:
Every admissible extender proposal carries a strictly positive Kummer ratchet.
-/
theorem admissible_positive_ratchet (E : ExtenderProposal) (baseKappa : Nat)
    (h : E.isAdmissible baseKappa = true) : 0 < E.carryRatchet := by
  have h1 : baseKappa ≤ E.crit := admissible_respects_base E baseKappa h
  unfold ExtenderProposal.isAdmissible at h
  rw [if_pos h1] at h
  by_cases h2 : 0 < E.carryRatchet
  · exact h2
  · rw [if_neg h2] at h
    contradiction

/--
**Theorem (Admissible Extenders Strictly Advance Above Base Kappa)**:
Combining sub-critical respect (`baseKappa ≤ E.crit`) with `E.valid_stretch`
guarantees `baseKappa < E.target`.
-/
theorem admissible_strict_target (E : ExtenderProposal) (baseKappa : Nat)
    (h : E.isAdmissible baseKappa = true) : baseKappa < E.target := by
  have h1 : baseKappa ≤ E.crit := admissible_respects_base E baseKappa h
  have h2 : E.crit < E.target := E.valid_stretch
  omega

end WoodinMouse
