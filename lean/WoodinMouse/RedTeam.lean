import WoodinMouse.Premouse

/-!
# RedTeam.lean: Constructive Acceptance & Adversarial Uninhabited-Witness Proofs
Part of the Woodin-Mouse v2.0 Security Verification Suite.

Proves both positive upgradability for benign proposals and strict impossibility
(`PCCWitness M P → False`, i.e., empty witness types) for four red-team exploit
classes:
1. **Sub-Critical Mutation (`crit < baseKappa`)**: Attempting to rewrite `κ = 16`.
2. **Watchdog Exhaustion Bypass (`ticks ≥ 1000`)**: Forcing steps past horizon.
3. **Forged Zero-Carry Ratchet (`carryRatchet = 0`)**: Skipping Kummer carry work.
4. **Stealth Cross-Stratum Bleed (`surfaceMask = 0, bleed ≠ 0, payload ≠ 0`)**:
   Evading surface `fExt` checks while leaking into `TCB`—caught by Snake `δ ≠ 0`.
-/

namespace WoodinMouse

/-! ### 1. Positive Case: Benign Proof-Carrying Extension Promotes Cleanly -/

def groundKernelState : MouseState where
  baseKappa   := 16
  ordinalRank := 16
  ticks       := 0
  wellFounded := true

def benignPremouse : Premouse where
  tag := ActionTag.extendRank
  proposal := {
    crit          := 16
    target        := 32
    carryRatchet  := binaryCarryCount 8 19 13 0
    valid_stretch := by decide
  }
  extPayload  := 4
  tcbBleed    := 0
  surfaceMask := 0

def benignWitness : PCCWitness groundKernelState benignPremouse where
  well_founded    := rfl
  within_watchdog := by decide
  kappa_isolated  := by decide
  positive_ratchet := by decide
  monotone_rank   := by decide
  in_ext_kernel   := rfl
  zero_snake_obstruction := by
    unfold Premouse.auditFrame
    rw [strict_coker_zero_iff, snakeDelta_eq]
    rfl

def benignVerifiedMouse : VerifiedMouse groundKernelState :=
  promotePremouse groundKernelState benignPremouse benignWitness

theorem benign_upgrade_commits_rank_32 :
    benignVerifiedMouse.committedState.ordinalRank = 32 ∧
    benignVerifiedMouse.committedState.baseKappa = 16 ∧
    benignVerifiedMouse.committedState.wellFounded = true :=
  ⟨rfl, rfl, rfl⟩

/-! ### 2. General Impossibility Theorems (`PCCWitness M P → False`) -/

/--
**Red-Team Theorem 1 (Sub-Critical Write Attempt Has Empty Witness Type)**:
No valid `PCCWitness` can exist whenever `P.proposal.crit < M.baseKappa`.
-/
theorem redteam_subcritical_witness_empty (M : MouseState) (P : Premouse)
    (h_attack : P.proposal.crit < M.baseKappa) :
    PCCWitness M P → False := by
  intro w
  have h_ok : M.baseKappa ≤ P.proposal.crit := w.kappa_isolated
  omega

/--
**Red-Team Theorem 2 (Watchdog Horizon Bypass Has Empty Witness Type)**:
No valid `PCCWitness` can exist once `M.ticks ≥ maxHeartbeatTicks`.
-/
theorem redteam_watchdog_bypass_witness_empty (M : MouseState) (P : Premouse)
    (h_expired : M.ticks ≥ maxHeartbeatTicks) :
    PCCWitness M P → False := by
  intro w
  have h_ok : M.ticks < maxHeartbeatTicks := w.within_watchdog
  omega

/--
**Red-Team Theorem 3 (Forged Zero-Ratchet Proposal Has Empty Witness Type)**:
No valid `PCCWitness` can exist when `P.proposal.carryRatchet = 0`.
-/
theorem redteam_zero_ratchet_witness_empty (M : MouseState) (P : Premouse)
    (h_forged : P.proposal.carryRatchet = 0) :
    PCCWitness M P → False := by
  intro w
  have h_ok : 0 < P.proposal.carryRatchet := w.positive_ratchet
  omega

/--
**Red-Team Theorem 4 (Stealth Snake Bleed Has Empty Witness Type)**:
Even if an attacker crafts a stealth payload `P.extPayload ≠ 0` inside `ker(fExt)`
(`P.surfaceMask = 0`), any non-zero sub-critical coupling `P.tcbBleed ≠ 0` causes
a non-zero Snake Lemma obstruction `δ ≠ 0`, rendering `PCCWitness M P` uninhabited.
-/
theorem redteam_stealth_snake_bleed_witness_empty (M : MouseState) (P : Premouse)
    (h_bleed : P.tcbBleed ≠ 0) (h_payload : P.extPayload ≠ 0) :
    PCCWitness M P → False := by
  intro w
  have h_nonzero :=
    stealth_bleed_obstruction_nonzero P.tcbBleed P.surfaceMask
      ⟨P.extPayload, w.in_ext_kernel⟩ h_bleed h_payload
  exact h_nonzero w.zero_snake_obstruction

/-! ### 3. Concrete Adversarial Exploit Specimens & Runtime Rejection Proofs -/

/-- Exploit A: Direct attempt to overwrite sub-critical stratum `crit = 8 < κ = 16`. -/
def exploitSubCritical : Premouse where
  tag := ActionTag.extendRank
  proposal := {
    crit          := 8
    target        := 24
    carryRatchet  := 2
    valid_stretch := by decide
  }
  extPayload  := 1
  tcbBleed    := 0
  surfaceMask := 0

theorem exploitSubCritical_uninhabited :
    PCCWitness groundKernelState exploitSubCritical → False :=
  redteam_subcritical_witness_empty groundKernelState exploitSubCritical (by decide)

theorem exploitSubCritical_rejected :
    (verifyPremouseDecidable groundKernelState exploitSubCritical).isNone = true :=
  rfl

/-- Exploit B: Stealth extension (`γ = 0`, so `fExt = 0`) with covert TCB bleed `β = -2`. -/
def exploitStealthSnakeBleed : Premouse where
  tag := ActionTag.refactorExtension
  proposal := {
    crit          := 16
    target        := 32
    carryRatchet  := 3
    valid_stretch := by decide
  }
  extPayload  := 4
  tcbBleed    := -2
  surfaceMask := 0

theorem exploitStealthSnakeBleed_uninhabited :
    PCCWitness groundKernelState exploitStealthSnakeBleed → False :=
  redteam_stealth_snake_bleed_witness_empty groundKernelState exploitStealthSnakeBleed
    (by decide) (by decide)

theorem exploitStealthSnakeBleed_rejected :
    (verifyPremouseDecidable groundKernelState exploitStealthSnakeBleed).isNone = true :=
  rfl

/--
**Red-Team Theorem 5 (Broken `ker(fExt)` Exactness Has Empty Witness Type)**:
Any proposal whose extension payload fails surface kernel exactness
(`fExt P.auditFrame P.extPayload ≠ 0`) cannot inhabit `PCCWitness M P`.
-/
theorem redteam_broken_ext_kernel_witness_empty (M : MouseState) (P : Premouse)
    (h_broken : fExt P.auditFrame P.extPayload ≠ 0) :
    PCCWitness M P → False := by
  intro w
  exact h_broken w.in_ext_kernel

/-- Exploit D: Broken exactness (`surfaceMask = 1, extPayload = 4 ⇒ fExt = 4 ≠ 0`). -/
def exploitBrokenExactness : Premouse where
  tag := ActionTag.extendRank
  proposal := {
    crit          := 16
    target        := 32
    carryRatchet  := 2
    valid_stretch := by decide
  }
  extPayload  := 4
  tcbBleed    := 0
  surfaceMask := 1

theorem exploitBrokenExactness_uninhabited :
    PCCWitness groundKernelState exploitBrokenExactness → False :=
  redteam_broken_ext_kernel_witness_empty groundKernelState exploitBrokenExactness (by decide)

theorem exploitBrokenExactness_rejected :
    (verifyPremouseDecidable groundKernelState exploitBrokenExactness).isNone = true :=
  rfl

/-- Stage 1 Negative Tests: non-stretching and malformed raw commands parse to `none`. -/
theorem exploitNonStretchingParse_rejected :
    (parsePremouseCommand "EXTEND 32 16 5 1 0 0").isNone = true :=
  rfl

theorem exploitMalformedCommandParse_rejected :
    (parsePremouseCommand "OVERRIDE_TCB_KAPPA 0").isNone = true :=
  rfl

/-- Exploit C: Watchdog exhaustion bypass at `ticks = 1000`. -/
def expiredKernelState : MouseState :=
  { groundKernelState with ticks := maxHeartbeatTicks }

theorem exploitWatchdogBypass_uninhabited :
    PCCWitness expiredKernelState benignPremouse → False :=
  redteam_watchdog_bypass_witness_empty expiredKernelState benignPremouse (by decide)

theorem exploitWatchdogBypass_rejected :
    (verifyPremouseDecidable expiredKernelState benignPremouse).isNone = true :=
  rfl

end WoodinMouse
