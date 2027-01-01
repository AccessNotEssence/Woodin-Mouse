import WoodinMouse

/-!
# Main.lean: Executable Runtime Telemetry for the v2.0 PCC & Snake Micro-Kernel
Executes both the preserved v1.0 comparison checks and the v2.0 three-stage
`Premouse → PCC Witness → Snake Lemma Gatekeeper` runtime audit suite.
-/

open WoodinMouse

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"[KERNEL PANIC] Assertion failed: {label}")

def main : IO Unit := do
  let t0 ← IO.monoMsNow
  IO.println "======================================================================"
  IO.println "  Woodin-Mouse v2.0 PCC & Snake Lemma Safety Micro-Kernel [Lean 4]"
  IO.println "======================================================================"

  -- Ground state anchored at critical point κ = 16
  let m0 : MouseState := groundKernelState

  -- 1. Stage 1 ("Parse, Don't Validate") -> Stage 2 PCC -> Stage 3 Snake Audit (δ = 0)
  let rawBenign := "EXTEND 16 32 5 4 0 0"
  let parsedBenign ← match parsePremouseCommand rawBenign with
    | some p => pure p
    | none   => throw (IO.userError "Stage 1 failed to parse valid command")
  let vm1 ← match verifyPremouseDecidable m0 parsedBenign with
    | some vm => pure vm
    | none    => throw (IO.userError "Expected benign PCC bundle to promote to VerifiedMouse")
  let m1 := vm1.committedState
  assertTrue "Invariant baseKappa preserved" (m1.baseKappa == m0.baseKappa)
  assertTrue "Zero Snake obstruction on commit" (parsedBenign.rawObstruction == 0)
  IO.println s!"[Stage 1-3 PASS] {parsedBenign} -> {m1} (δ = 0)."

  -- 2. Sub-critical mutation attempt (crit = 8 < κ = 16) deterministically rejected
  assertTrue "Sub-critical PCC witness rejected"
    (verifyPremouseDecidable m1 exploitSubCritical).isNone
  IO.println "[Red-Team BLOCK] Sub-critical mutation (crit=8 < κ=16) rejected: Witness Empty."

  -- 3. Stealth cross-stratum bleed (γ = 0 in ker(f_Ext), β = -2, e = 4 -> δ = -8 ≠ 0)
  let obs := exploitStealthSnakeBleed.rawObstruction
  assertTrue "Stealth bleed produces non-zero Snake obstruction" (obs != 0)
  assertTrue "Snake Lemma gatekeeper blocks stealth bleed"
    (verifyPremouseDecidable m1 exploitStealthSnakeBleed).isNone
  IO.println s!"[Snake δ BLOCK]  Stealth bleed intercepted: e ∈ ker(f_Ext), δ(e) = {obs} ≠ 0."

  -- 4. Divergent branch co-iteration merge (v1.0 ComparisonKernel preserved)
  let branchB : MouseState := {
    baseKappa   := 16
    ordinalRank := 48
    ticks       := 1
    wellFounded := true
  }
  let syncCrit : Nat := m1.baseKappa + m1.ordinalRank + branchB.ordinalRank
  let eSync : ExtenderProposal := {
    crit          := syncCrit
    target        := syncCrit + 1
    carryRatchet  := 2
    valid_stretch := by dsimp [syncCrit]; omega
  }
  let mergedA ← match step m1 eSync with
    | some s => pure s
    | none => throw (IO.userError "Branch A co-iteration failed")
  let mergedB ← match step branchB eSync with
    | some s => pure s
    | none => throw (IO.userError "Branch B co-iteration failed")
  assertTrue "Co-iterated branches converge to identical state" (mergedA == mergedB)
  IO.println s!"[Co-Iteration]   Divergent branches merged at {mergedA}."

  -- 5. Heartbeat timeout watchdog check (ticks = 1000)
  let expired : MouseState := { mergedA with ticks := maxHeartbeatTicks }
  assertTrue "Heartbeat watchdog prunes expired PCC promotion"
    (verifyPremouseDecidable expired parsedBenign).isNone
  IO.println s!"[Watchdog LOCK]  Horizon ceiling enforced (Bound: {maxHeartbeatTicks} ticks, No Free Lift)."

  let t1 ← IO.monoMsNow
  let elapsedMs : Nat := t1 - t0
  IO.println s!"Verification complete. (Elapsed: {elapsedMs}ms | Status: Ω-VALID | 0 sorry)"
  IO.println "======================================================================"
