import WoodinMouse

/-!
# Main.lean: Executable Runtime Telemetry for the Strict Layer Micro-Kernel
Executes verified `MouseState` transitions, sub-critical pruning checks,
divergent branch co-iteration merges, and heartbeat timeout assertions.
-/

open WoodinMouse

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw (IO.userError s!"[KERNEL PANIC] Assertion failed: {label}")

def main : IO Unit := do
  let t0 ← IO.monoMsNow
  IO.println "======================================================================"
  IO.println "  Woodin-Mouse 2LTT Runtime Micro-Kernel [Strict: Lean 4 | Fibrant: Agda]"
  IO.println "======================================================================"

  -- Ground state anchored at critical point κ = 16
  let m0 : MouseState := {
    baseKappa   := 16
    ordinalRank := 16
    ticks       := 0
    wellFounded := true
  }

  -- 1. Valid extender transition (Step 0 -> 1) using Kummer binary carry ratchet
  let carry1 : Nat := binaryCarryCount 8 19 13 0
  let e1 : ExtenderProposal := {
    crit          := 16
    target        := 32
    carryRatchet  := carry1
    valid_stretch := by decide
  }
  let m1 ← match step m0 e1 with
    | some nextState => pure nextState
    | none => throw (IO.userError "Expected valid transition m0 -> m1 to succeed")
  assertTrue "Invariant baseKappa preserved" (m1.baseKappa == m0.baseKappa)
  IO.println s!"Checking Step 0 -> 1: {e1} -> {m1}."

  -- 2. Sub-critical mutation attempt (crit = 8 < κ = 16) must be pruned
  let eSubCrit : ExtenderProposal := {
    crit          := 8
    target        := 24
    carryRatchet  := 1
    valid_stretch := by decide
  }
  assertTrue "Sub-critical proposal pruned" (step m1 eSubCrit).isNone
  IO.println "Checking Guardrail  : Sub-critical mutation (crit=8 < κ=16) deterministically pruned."

  -- 3. Divergent branch co-iteration merge (Step 1 -> 2)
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
  IO.println s!"Checking Step 1 -> 2: Divergent branches merged at {mergedA}."

  -- 4. Heartbeat timeout watchdog check (ticks = 1000)
  let expired : MouseState := { mergedA with ticks := maxHeartbeatTicks }
  assertTrue "Heartbeat watchdog prunes expired branch" (step expired eSync).isNone
  IO.println s!"Checking Heartbeat  : Co-iteration timeout watcher active (Bound: {maxHeartbeatTicks} ticks)."

  let t1 ← IO.monoMsNow
  let elapsedMs : Nat := t1 - t0
  IO.println s!"Verification complete. (Elapsed: {elapsedMs}ms | Status: Ω-VALID)"
  IO.println "======================================================================"
