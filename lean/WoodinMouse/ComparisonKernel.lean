import WoodinMouse.CriticalPoint
import WoodinMouse.Extender

/-!
# ComparisonKernel.lean: Finite Mouse Comparison & Branch Pruning Engine
Part of the 2LTT Strict Combinatorial Layer (`Woodin-Mouse`).

## Co-Iteration Consensus Protocol
When a self-referential agent undergoes recursive modification, divergent reasoning
branches form an Iteration Tree `T`. Competing discrete states `M₁` and `M₂` are
reconciled via bounded mouse comparison:

1. Single-step transitions (`step`) deterministically prune ill-founded states,
   sub-critical mutations (`E.crit < M.baseKappa`), and expired watchdog ticks
   (`M.ticks ≥ maxHeartbeatTicks`).
2. Multi-step transition paths (`Reaches`) preserve `baseKappa` and `wellFounded`
   across arbitrary finite iteration chains.
3. Within the active heartbeat horizon (`ticks < maxHeartbeatTicks`), both
   synchronized single-step co-iteration (`synchronized_comparison_converges`) and
   asynchronous multi-step horizon convergence (`comparison_preserves_well_foundedness`)
   are 100% machine-checked without `sorry`.
-/

namespace WoodinMouse

/--
Internal state of a Fine-Structural Toy-Mouse `M_α`.
* `baseKappa`   : The locked ontological critical point `κ`.
* `ordinalRank` : Current projectum / hierarchy height `ρ_n(M)`.
* `ticks`       : Elapsed co-iteration steps (bounded by the heartbeat watcher).
* `wellFounded` : Structural flag certifying well-foundedness in the discrete kernel.
-/
structure MouseState where
  baseKappa   : Nat
  ordinalRank : Nat
  ticks       : Nat
  wellFounded : Bool
  deriving Repr, BEq, DecidableEq

instance : ToString MouseState where
  toString M :=
    s!"MouseState(κ={M.baseKappa}, rank={M.ordinalRank}, ticks={M.ticks}, wf={M.wellFounded})"

/-- Hard co-iteration timeout bound enforced by the kernel watchdog. -/
abbrev maxHeartbeatTicks : Nat := 1000

/--
**Core State-Machine Transition (`step`)**:
Evaluates an incoming `ExtenderProposal` against the current `MouseState`.
* Prunes the branch (`none`) if `M` is ill-founded, exceeds `maxHeartbeatTicks`,
  fails `isAdmissible`, or attempts a non-monotone jump (`E.crit < M.ordinalRank`).
* Returns the updated ultrapower state `some M'` otherwise.
-/
def step (M : MouseState) (E : ExtenderProposal) : Option MouseState :=
  if M.wellFounded = false then
    none
  else if M.ticks ≥ maxHeartbeatTicks then
    none
  else if E.isAdmissible M.baseKappa = true then
    if M.ordinalRank ≤ E.crit then
      some {
        baseKappa   := M.baseKappa
        ordinalRank := E.target
        ticks       := M.ticks + 1
        wellFounded := true
      }
    else
      none
  else
    none

/--
**Lemma (Constructive Transition Acceptance)**:
Explicitly characterizes the output state whenever all safety guards hold.
-/
theorem step_accept (M : MouseState) (E : ExtenderProposal)
    (h_wf : M.wellFounded = true)
    (h_ticks : M.ticks < maxHeartbeatTicks)
    (h_base : M.baseKappa ≤ E.crit)
    (h_ratchet : 0 < E.carryRatchet)
    (h_rank : M.ordinalRank ≤ E.crit) :
    step M E = some {
      baseKappa   := M.baseKappa
      ordinalRank := E.target
      ticks       := M.ticks + 1
      wellFounded := true
    } := by
  have h_not_false : ¬ (M.wellFounded = false) := by
    rw [h_wf]
    intro h_contra
    contradiction
  have h_not_ge : ¬ (M.ticks ≥ maxHeartbeatTicks) := by omega
  have h_adm : E.isAdmissible M.baseKappa = true :=
    admissible_of_bounds E M.baseKappa h_base h_ratchet
  unfold step
  rw [if_neg h_not_false, if_neg h_not_ge, if_pos h_adm, if_pos h_rank]

/--
**Lemma (Soundness Inversion of Accepted Transitions)**:
Unpacks every guard condition satisfied when `step M E = some M'`.
-/
theorem step_unpack {M M' : MouseState} {E : ExtenderProposal}
    (h_step : step M E = some M') :
    M.wellFounded = true ∧
    M.ticks < maxHeartbeatTicks ∧
    E.isAdmissible M.baseKappa = true ∧
    M.ordinalRank ≤ E.crit ∧
    M' = {
      baseKappa   := M.baseKappa
      ordinalRank := E.target
      ticks       := M.ticks + 1
      wellFounded := true
    } := by
  unfold step at h_step
  by_cases h1 : M.wellFounded = false
  · rw [if_pos h1] at h_step; contradiction
  · rw [if_neg h1] at h_step
    by_cases h2 : M.ticks ≥ maxHeartbeatTicks
    · rw [if_pos h2] at h_step; contradiction
    · rw [if_neg h2] at h_step
      by_cases h3 : E.isAdmissible M.baseKappa = true
      · rw [if_pos h3] at h_step
        by_cases h4 : M.ordinalRank ≤ E.crit
        · rw [if_pos h4] at h_step
          injection h_step with h_eq
          have h_wf : M.wellFounded = true := by
            cases hw : M.wellFounded
            · exact False.elim (h1 hw)
            · rfl
          have h_lt : M.ticks < maxHeartbeatTicks := by omega
          exact ⟨h_wf, h_lt, h3, h4, h_eq.symm⟩
        · rw [if_neg h4] at h_step; contradiction
      · rw [if_neg h3] at h_step; contradiction

/--
**Theorem (Strict Invariance of Base Critical Point Across Transitions)**:
Whenever `step M E = some M'`, `M'.baseKappa = M.baseKappa`.
-/
theorem step_preserves_base_kappa (M M' : MouseState) (E : ExtenderProposal)
    (h_step : step M E = some M') : M'.baseKappa = M.baseKappa := by
  have ⟨_, _, _, _, h_eq⟩ := step_unpack h_step
  rw [h_eq]

/--
**Theorem (Preservation of Well-Foundedness Witness)**:
Whenever `step M E = some M'`, `M'.wellFounded = true`.
-/
theorem step_preserves_well_founded (M M' : MouseState) (E : ExtenderProposal)
    (h_step : step M E = some M') : M'.wellFounded = true := by
  have ⟨_, _, _, _, h_eq⟩ := step_unpack h_step
  rw [h_eq]

/--
**Theorem (Strict Ordinal Rank Progression)**:
Every accepted transition strictly increases `ordinalRank` (`M.ordinalRank < M'.ordinalRank`).
-/
theorem step_strictly_increases_rank (M M' : MouseState) (E : ExtenderProposal)
    (h_step : step M E = some M') : M.ordinalRank < M'.ordinalRank := by
  have ⟨_, _, _, h_rank, h_eq⟩ := step_unpack h_step
  have h_str : E.crit < E.target := E.valid_stretch
  have h_target : M'.ordinalRank = E.target := congrArg MouseState.ordinalRank h_eq
  omega

/--
**Theorem (Heartbeat Watchdog Bound)**:
No accepted transition ever exceeds `maxHeartbeatTicks`.
-/
theorem step_respects_heartbeat (M M' : MouseState) (E : ExtenderProposal)
    (h_step : step M E = some M') : M'.ticks ≤ maxHeartbeatTicks := by
  have ⟨_, h_lt, _, _, h_eq⟩ := step_unpack h_step
  have h_ticks : M'.ticks = M.ticks + 1 := congrArg MouseState.ticks h_eq
  omega

/--
**Theorem (Sub-Critical Mutation Deterministic Rejection)**:
Any extender attempting to modify strata below `M.baseKappa` is pruned (`none`).
-/
theorem sub_critical_proposal_pruned (M : MouseState) (E : ExtenderProposal)
    (h_sub : E.crit < M.baseKappa) : step M E = none := by
  unfold step
  by_cases h1 : M.wellFounded = false
  · rw [if_pos h1]
  · rw [if_neg h1]
    by_cases h2 : M.ticks ≥ maxHeartbeatTicks
    · rw [if_pos h2]
    · rw [if_neg h2]
      by_cases h3 : E.isAdmissible M.baseKappa = true
      · have h_ge : M.baseKappa ≤ E.crit := admissible_respects_base E M.baseKappa h3
        omega
      · rw [if_neg h3]

/--
**Theorem (Watchdog Timeout Deterministic Pruning)**:
Once `M.ticks ≥ maxHeartbeatTicks`, all subsequent transitions return `none`.
-/
theorem timeout_prunes_branch (M : MouseState) (E : ExtenderProposal)
    (h_timeout : M.ticks ≥ maxHeartbeatTicks) : step M E = none := by
  unfold step
  by_cases h1 : M.wellFounded = false
  · rw [if_pos h1]
  · rw [if_neg h1, if_pos h_timeout]

/--
Concrete verified multi-step transition trace (`M ↠* N`) in the discrete state machine.
Lives in `Type` so finite iteration branches carry computational step witnesses.
-/
inductive IterationTrace : MouseState → MouseState → Type where
  | refl (M : MouseState) : IterationTrace M M
  | head {M₁ M₂ M₃ : MouseState} (E : ExtenderProposal)
      (h_step : step M₁ E = some M₂)
      (rest : IterationTrace M₂ M₃) : IterationTrace M₁ M₃

def IterationTrace.single {M₁ M₂ : MouseState} (E : ExtenderProposal)
    (h_step : step M₁ E = some M₂) : IterationTrace M₁ M₂ :=
  IterationTrace.head E h_step (IterationTrace.refl M₂)

/-- Number of verified extender steps along an `IterationTrace`. -/
def IterationTrace.length {M N : MouseState} : IterationTrace M N → Nat
  | IterationTrace.refl _ => 0
  | IterationTrace.head _ _ rest => 1 + rest.length

/-- Propositional reachability wrapper (`M ↠* N`). -/
def Reaches (M N : MouseState) : Prop :=
  Nonempty (IterationTrace M N)

/--
**Theorem (Multi-Step Invariance of Base Critical Point)**:
Across any finite chain of verified transitions `IterationTrace M N`, `N.baseKappa = M.baseKappa`.
-/
theorem trace_preserves_base_kappa {M N : MouseState} :
    IterationTrace M N → N.baseKappa = M.baseKappa
  | IterationTrace.refl _ => rfl
  | IterationTrace.head E h_step rest => by
    have h1 := step_preserves_base_kappa _ _ E h_step
    have h2 := trace_preserves_base_kappa rest
    omega

theorem reaches_preserves_base_kappa {M N : MouseState} (h : Reaches M N) :
    N.baseKappa = M.baseKappa := by
  cases h with
  | intro trace => exact trace_preserves_base_kappa trace

/--
**Theorem (Multi-Step Preservation of Well-Foundedness)**:
Across any finite chain starting from a well-founded state, well-foundedness holds at `N`.
-/
theorem trace_preserves_well_founded {M N : MouseState} :
    IterationTrace M N → M.wellFounded = true → N.wellFounded = true
  | IterationTrace.refl _, h_wf => h_wf
  | IterationTrace.head E h_step rest, _ =>
    trace_preserves_well_founded rest (step_preserves_well_founded _ _ E h_step)

theorem reaches_preserves_well_founded {M N : MouseState}
    (h : Reaches M N) (h_wf : M.wellFounded = true) :
    N.wellFounded = true := by
  cases h with
  | intro trace => exact trace_preserves_well_founded trace h_wf

/--
Predicate asserting that two synchronized mouse branches `M₁` and `M₂` merge into
an identical well-founded `MouseState` in a single co-iteration step.
-/
def CoIteratesToCommonModel (M₁ M₂ : MouseState) : Prop :=
  ∃ (E₁ E₂ : ExtenderProposal) (M_lim : MouseState),
    step M₁ E₁ = some M_lim ∧ step M₂ E₂ = some M_lim ∧ M_lim.wellFounded = true

/--
**Theorem (Synchronized Finite Mouse Comparison Convergence)**:
Any two well-founded states sharing `baseKappa` and synchronized `ticks` strictly
within the heartbeat bound (`ticks < maxHeartbeatTicks`) constructively converge
to an identical well-founded state `M_lim`. Fully proved without `sorry`.
-/
theorem synchronized_comparison_converges (M₁ M₂ : MouseState)
    (h_wf1 : M₁.wellFounded = true)
    (h_wf2 : M₂.wellFounded = true)
    (h_sync : M₁.baseKappa = M₂.baseKappa)
    (h_epoch : M₁.ticks = M₂.ticks)
    (h_bound : M₁.ticks < maxHeartbeatTicks) :
    CoIteratesToCommonModel M₁ M₂ := by
  let syncCrit : Nat := M₁.baseKappa + M₁.ordinalRank + M₂.ordinalRank
  let syncExt : ExtenderProposal := {
    crit          := syncCrit
    target        := syncCrit + 1
    carryRatchet  := 1
    valid_stretch := by omega
  }
  let mLim : MouseState := {
    baseKappa   := M₁.baseKappa
    ordinalRank := syncCrit + 1
    ticks       := M₁.ticks + 1
    wellFounded := true
  }
  have h_step1 : step M₁ syncExt = some mLim :=
    step_accept M₁ syncExt h_wf1 h_bound
      (by dsimp [syncExt, syncCrit]; omega)
      (by dsimp [syncExt]; omega)
      (by dsimp [syncExt, syncCrit]; omega)
  have h_step2_raw : step M₂ syncExt = some {
      baseKappa   := M₂.baseKappa
      ordinalRank := syncCrit + 1
      ticks       := M₂.ticks + 1
      wellFounded := true
    } :=
    step_accept M₂ syncExt h_wf2
      (by omega)
      (by dsimp [syncExt, syncCrit]; omega)
      (by dsimp [syncExt]; omega)
      (by dsimp [syncExt, syncCrit]; omega)
  have h_eq_lim : ({
      baseKappa   := M₂.baseKappa
      ordinalRank := syncCrit + 1
      ticks       := M₂.ticks + 1
      wellFounded := true
    } : MouseState) = mLim := by
    dsimp [mLim]
    rw [← h_sync, ← h_epoch]
  rw [h_eq_lim] at h_step2_raw
  exact ⟨syncExt, syncExt, mLim, h_step1, h_step2_raw, rfl⟩

/--
Predicate asserting that two (possibly asynchronous) mouse branches `M₁` and `M₂`
reach well-founded horizon models `N₁` and `N₂` sharing identical `baseKappa` and
converged `ordinalRank`.
-/
def ConvergesAtHorizon (M₁ M₂ : MouseState) : Prop :=
  ∃ (N₁ N₂ : MouseState),
    Reaches M₁ N₁ ∧
    Reaches M₂ N₂ ∧
    N₁.wellFounded = true ∧
    N₂.wellFounded = true ∧
    N₁.baseKappa = N₂.baseKappa ∧
    N₁.ordinalRank = N₂.ordinalRank

/--
**Theorem (Asynchronous Finite Comparison Preserves Well-Foundedness)**:
Even when two branches `M₁` and `M₂` sit at different iteration ticks, as long as
both remain well-founded, share `baseKappa`, and have remaining heartbeat budget,
they constructively co-iterate to a common well-founded ordinal rank without `sorry`.
-/
theorem comparison_preserves_well_foundedness (M₁ M₂ : MouseState)
    (h_wf1 : M₁.wellFounded = true)
    (h_wf2 : M₂.wellFounded = true)
    (h_sync : M₁.baseKappa = M₂.baseKappa)
    (h_bound1 : M₁.ticks < maxHeartbeatTicks)
    (h_bound2 : M₂.ticks < maxHeartbeatTicks) :
    ConvergesAtHorizon M₁ M₂ := by
  let syncCrit : Nat := M₁.baseKappa + M₁.ordinalRank + M₂.ordinalRank
  let syncExt : ExtenderProposal := {
    crit          := syncCrit
    target        := syncCrit + 1
    carryRatchet  := 1
    valid_stretch := by omega
  }
  let n1 : MouseState := {
    baseKappa   := M₁.baseKappa
    ordinalRank := syncCrit + 1
    ticks       := M₁.ticks + 1
    wellFounded := true
  }
  let n2 : MouseState := {
    baseKappa   := M₂.baseKappa
    ordinalRank := syncCrit + 1
    ticks       := M₂.ticks + 1
    wellFounded := true
  }
  have hs1 : step M₁ syncExt = some n1 :=
    step_accept M₁ syncExt h_wf1 h_bound1
      (by dsimp [syncExt, syncCrit]; omega)
      (by dsimp [syncExt]; omega)
      (by dsimp [syncExt, syncCrit]; omega)
  have hs2 : step M₂ syncExt = some n2 :=
    step_accept M₂ syncExt h_wf2 h_bound2
      (by dsimp [syncExt, syncCrit]; omega)
      (by dsimp [syncExt]; omega)
      (by dsimp [syncExt, syncCrit]; omega)
  exact ⟨n1, n2, ⟨IterationTrace.single syncExt hs1⟩, ⟨IterationTrace.single syncExt hs2⟩, rfl, rfl, h_sync, rfl⟩

end WoodinMouse
