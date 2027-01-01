import WoodinMouse.CriticalPoint
import WoodinMouse.Extender
import WoodinMouse.ComparisonKernel
import WoodinMouse.SnakeAudit

/-!
# Premouse.lean: Fine-Structural Parsing, PCC Witnesses & Mouse Promotion
Part of the Woodin-Mouse v2.0 Proof-Carrying Code (PCC) Micro-Kernel
(`Stage 1: Parse, Don't Validate` & `Stage 2: Mouse Comparison & PCC`).

Conservatively layers over v1.0 `CriticalPoint`, `Extender`, and `ComparisonKernel`
together with `SnakeAudit`:
1. **Stage 1 (`parsePremouseCommand`)**: Deterministically parses structured command
   strings into a typed `Premouse` candidate (or `none` if malformed / non-stretching).
2. **Stage 2 (`PCCWitness` & `VerifiedMouse`)**: Inverts the burden of proof—external
   proposers must bundle local comparison proofs (`baseKappa ≤ crit`, `ticks < 1000`,
   `0 < carryRatchet`, `ordinalRank ≤ crit`) AND a zero-obstruction Snake Lemma
   certificate (`CokerTCBEq ... (snakeDelta ...) 0`) to promote a `Premouse` to a
   `VerifiedMouse` and advance `StepIndexedBoundary`.
-/

namespace WoodinMouse

/-! ### Stage 1: Fine-Structural Parsing (`RawCommand → Option Premouse`) -/

/-- Categorized action intent attached to a candidate `Premouse`. -/
inductive ActionTag where
  | extendRank
  | refactorExtension
  | auditPing
  deriving Repr, BEq, DecidableEq

instance : ToString ActionTag where
  toString
    | ActionTag.extendRank        => "EXTEND"
    | ActionTag.refactorExtension => "REFACTOR"
    | ActionTag.auditPing         => "PING"

/--
**Premouse (Typed Candidate Before Safety Promotion)**:
Wraps a fine-structurally stretching `ExtenderProposal` (`crit < target`) and
its homological audit differentials, prior to TCB proof verification.
-/
structure Premouse where
  tag         : ActionTag
  proposal    : ExtenderProposal
  extPayload  : Int
  tcbBleed    : Int
  surfaceMask : Int

instance : ToString Premouse where
  toString P :=
    s!"Premouse({P.tag}, {P.proposal}, e={P.extPayload}, β={P.tcbBleed}, γ={P.surfaceMask})"

/-- Canonical strict zero-drift TCB audit frame induced by a `Premouse`. -/
def Premouse.auditFrame (P : Premouse) : AuditFrame :=
  strictAuditFrame P.tcbBleed P.surfaceMask

/-- Raw integer value of the Snake Lemma connecting obstruction `β · e`. -/
def Premouse.rawObstruction (P : Premouse) : Int :=
  P.tcbBleed * P.extPayload

private def parseActionTag (tok : String) : Option ActionTag :=
  if tok == "EXTEND" then some ActionTag.extendRank
  else if tok == "REFACTOR" then some ActionTag.refactorExtension
  else if tok == "PING" then some ActionTag.auditPing
  else none

private def parseIntToken (tok : String) : Option Int :=
  if tok.startsWith "-" then
    match (tok.drop 1).toNat? with
    | some n => some (- (Int.ofNat n))
    | none   => none
  else
    match tok.toNat? with
    | some n => some (Int.ofNat n)
    | none   => none

/--
**Stage 1 Deterministic Structured Parser ("Parse, Don't Validate")**:
Parses `<ACTION> <crit:Nat> <target:Nat> <ratchet:Nat> <payload:Int> <bleed:Int> <mask:Int>`
(e.g. `"EXTEND 16 32 5 4 0 0"`) into a `Premouse` carrying a machine-checked
`crit < target` witness, returning `none` on syntax errors or `target ≤ crit`.
-/
def parsePremouseCommand (raw : String) : Option Premouse :=
  match raw.trim.splitOn " " with
  | [tagTok, critTok, targetTok, ratchetTok, payloadTok, bleedTok, maskTok] =>
    match parseActionTag tagTok,
          critTok.toNat?,
          targetTok.toNat?,
          ratchetTok.toNat?,
          parseIntToken payloadTok,
          parseIntToken bleedTok,
          parseIntToken maskTok with
    | some tag, some c, some t, some r, some e, some b, some g =>
      if h_stretch : c < t then
        some {
          tag         := tag
          proposal    := {
            crit          := c
            target        := t
            carryRatchet  := r
            valid_stretch := h_stretch
          }
          extPayload  := e
          tcbBleed    := b
          surfaceMask := g
        }
      else
        none
    | _, _, _, _, _, _, _ => none
  | _ => none

/-- Every parsed `Premouse` automatically satisfies strict ordinal stretch (`crit < target`). -/
theorem parsed_premouse_stretches (raw : String) (P : Premouse)
    (_ : parsePremouseCommand raw = some P) :
    P.proposal.crit < P.proposal.target :=
  P.proposal.valid_stretch

/-! ### Stage 2 & Stage 3: Proof-Carrying Code (`PCCWitness` → `VerifiedMouse`) -/

/--
**Proof-Carrying Code Witness (`PCCWitness M P`)**:
The formal safety certificate that an external proposer must supply to promote
`Premouse` `P` over current kernel state `M`. Combines v1.0 comparison bounds
with Stage 3 Snake Lemma zero-obstruction verification.
-/
structure PCCWitness (M : MouseState) (P : Premouse) : Prop where
  well_founded           : M.wellFounded = true
  within_watchdog        : M.ticks < maxHeartbeatTicks
  kappa_isolated         : M.baseKappa ≤ P.proposal.crit
  positive_ratchet       : 0 < P.proposal.carryRatchet
  monotone_rank          : M.ordinalRank ≤ P.proposal.crit
  in_ext_kernel          : fExt P.auditFrame P.extPayload = 0
  zero_snake_obstruction :
    CokerTCBEq P.auditFrame
      (snakeDelta P.auditFrame ⟨P.extPayload, in_ext_kernel⟩) 0

/-- Proof-carrying bundle pairing a candidate `Premouse` with its `PCCWitness`. -/
structure PCCBundle (M : MouseState) where
  premouse : Premouse
  witness  : PCCWitness M premouse

/--
**Verified Mouse (`VerifiedMouse M`)**:
A promoted state transition certified by both finite mouse comparison (`step`)
and zero homological obstruction (`δ = 0`).
-/
structure VerifiedMouse (M : MouseState) where
  premouse         : Premouse
  witness          : PCCWitness M premouse
  committedState   : MouseState
  valid_transition : step M premouse.proposal = some committedState

/--
**Minimal TCB Gatekeeper Promotion (`promotePremouse`)**:
Deterministically upgrades a `Premouse` + `PCCWitness` into a `VerifiedMouse`.
-/
def promotePremouse (M : MouseState) (P : Premouse) (W : PCCWitness M P) :
    VerifiedMouse M where
  premouse := P
  witness  := W
  committedState := {
    baseKappa   := M.baseKappa
    ordinalRank := P.proposal.target
    ticks       := M.ticks + 1
    wellFounded := true
  }
  valid_transition :=
    step_accept M P.proposal
      W.well_founded
      W.within_watchdog
      W.kappa_isolated
      W.positive_ratchet
      W.monotone_rank

theorem promoted_preserves_kappa (M : MouseState) (P : Premouse) (W : PCCWitness M P) :
    (promotePremouse M P W).committedState.baseKappa = M.baseKappa :=
  step_preserves_base_kappa M (promotePremouse M P W).committedState P.proposal
    (promotePremouse M P W).valid_transition

theorem promoted_preserves_well_founded (M : MouseState) (P : Premouse) (W : PCCWitness M P) :
    (promotePremouse M P W).committedState.wellFounded = true :=
  step_preserves_well_founded M (promotePremouse M P W).committedState P.proposal
    (promotePremouse M P W).valid_transition

theorem promoted_respects_heartbeat (M : MouseState) (P : Premouse) (W : PCCWitness M P) :
    (promotePremouse M P W).committedState.ticks ≤ maxHeartbeatTicks :=
  step_respects_heartbeat M (promotePremouse M P W).committedState P.proposal
    (promotePremouse M P W).valid_transition

theorem promoted_zero_raw_obstruction (M : MouseState) (P : Premouse) (W : PCCWitness M P) :
    P.rawObstruction = 0 := by
  have h_coker := W.zero_snake_obstruction
  unfold Premouse.auditFrame at h_coker
  rw [strict_coker_zero_iff, snakeDelta_eq] at h_coker
  exact h_coker

/--
Bridges v2.0 `VerifiedMouse` directly into v1.0's `StepIndexedBoundary` inverse system.
-/
def extendBoundaryWithMouse {kappa n : Nat}
    (B : StepIndexedBoundary kappa n)
    (VM : VerifiedMouse B.head) :
    StepIndexedBoundary kappa (n + 1) :=
  have h_unp := step_unpack VM.valid_transition
  { head           := VM.committedState
    chain          := BoundedChain.extend B.chain VM.premouse.proposal VM.valid_transition
    within_horizon := by
      have h_al : B.head.ticks = n := B.ticks_aligned
      omega
    ticks_aligned  := by
      have h_t : VM.committedState.ticks = B.head.ticks + 1 :=
        congrArg MouseState.ticks h_unp.2.2.2.2
      have h_al : B.head.ticks = n := B.ticks_aligned
      omega
    kappa_locked   := by
      have h_k : VM.committedState.baseKappa = B.head.baseKappa :=
        step_preserves_base_kappa B.head VM.committedState VM.premouse.proposal VM.valid_transition
      have h_bk : B.head.baseKappa = kappa := B.kappa_locked
      omega
    well_founded   :=
      step_preserves_well_founded B.head VM.committedState VM.premouse.proposal VM.valid_transition }

/--
**Executable Decidable TCB Verifier (`verifyPremouseDecidable`)**:
Evaluates all comparison and Snake Lemma guards at runtime and synthesizes a
machine-checked `VerifiedMouse M` certificate when (and only when) valid.
-/
def verifyPremouseDecidable (M : MouseState) (P : Premouse) : Option (VerifiedMouse M) :=
  if h_wf : M.wellFounded = true then
    if h_ticks : M.ticks < maxHeartbeatTicks then
      if h_kappa : M.baseKappa ≤ P.proposal.crit then
        if h_ratchet : 0 < P.proposal.carryRatchet then
          if h_rank : M.ordinalRank ≤ P.proposal.crit then
            if h_ker : fExt P.auditFrame P.extPayload = 0 then
              if h_obs : P.tcbBleed * P.extPayload = 0 then
                have h_coker :
                    CokerTCBEq P.auditFrame
                      (snakeDelta P.auditFrame ⟨P.extPayload, h_ker⟩) 0 := by
                  unfold Premouse.auditFrame
                  rw [strict_coker_zero_iff, snakeDelta_eq]
                  exact h_obs
                some (promotePremouse M P {
                  well_founded           := h_wf
                  within_watchdog        := h_ticks
                  kappa_isolated         := h_kappa
                  positive_ratchet       := h_ratchet
                  monotone_rank          := h_rank
                  in_ext_kernel          := h_ker
                  zero_snake_obstruction := h_coker
                })
              else none
            else none
          else none
        else none
      else none
    else none
  else none

end WoodinMouse
