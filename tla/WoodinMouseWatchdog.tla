------------------------ MODULE WoodinMouseWatchdog ------------------------
(***************************************************************************)
(* Woodin-Mouse v2.0: Temporal Safety, Watchdog & Snake Gatekeeper Model   *)
(*                                                                         *)
(* Exhaustively verifies the three-stage Proof-Carrying Code (PCC)         *)
(* pipeline over concurrent benign and adversarial (Red-Team) proposals:   *)
(*   Stage 1: Parse raw proposal parameters into a staged Premouse record  *)
(*            without mutating committed kernel or VerifiedMouse state.    *)
(*   Stage 2: Check sub-critical isolation (BaseKappa <= crit), positive   *)
(*            Kummer carry ratchet, monotone rank, and watchdog budget.    *)
(*   Stage 3: Compute the Snake Lemma connecting homomorphism              *)
(*            delta : ker(f_Ext) -> coker(f_TCB) under strict zero-drift   *)
(*            TCB auditing (m = 0), rejecting any delta /= 0 obstruction.  *)
(***************************************************************************)

EXTENDS Naturals, Integers

CONSTANTS
    BaseKappa,      \* Locked sub-critical threshold kappa (e.g., 16)
    MaxTicks,       \* Bounded watchdog horizon (models maxHeartbeatTicks)
    MaxRank         \* Finite state-space ceiling for exhaustive TLC checking

VARIABLES
    baseKappa,              \* Active kernel critical point
    ordinalRank,            \* Current mouse projectum / hierarchy rank
    ticks,                  \* Elapsed co-iteration steps (0 .. MaxTicks)
    wellFounded,            \* Structural well-foundedness witness
    pipelineStage,          \* "Idle" | "PremouseParsed"
    stagedPremouse,         \* Untrusted Stage-1 Premouse awaiting PCC audit
    lastCommittedMouse,     \* Most recently promoted VerifiedMouse certificate
    lastVerdict,            \* Outcome of most recent Gatekeeper audit
    committedObstruction    \* Homological obstruction delta of last commit

vars == <<baseKappa, ordinalRank, ticks, wellFounded,
          pipelineStage, stagedPremouse, lastCommittedMouse,
          lastVerdict, committedObstruction>>

-----------------------------------------------------------------------------
(* Finite Candidate Domains (Includes Benign & Red-Team Attack Vectors)    *)
-----------------------------------------------------------------------------

\* Includes sub-critical attack (8 < 16) and valid critical points (16, 18, 20)
CritDomain    == {8, 16, 18, 20}
TargetDomain  == {17, 19, 21, 22}
\* Includes forged zero-ratchet (0) and positive Kummer carry witness (1, 2)
RatchetDomain == {0, 1, 2}
\* Upper extension delta e in Z
PayloadDomain == {0, 1, 2}
\* Cross-stratum coupling beta in Z (0 = decoupled, -2/1 = covert TCB bleed)
BleedDomain   == {-2, 0, 1}
\* Public extension audit multiplier gamma in Z (0 = stealth kernel payload)
MaskDomain    == {0, 1}

GenesisRecord == [
    crit    |-> BaseKappa,
    target  |-> BaseKappa + 1,
    ratchet |-> 1,
    payload |-> 0,
    bleed   |-> 0,
    mask    |-> 0
]

VerdictSet == {
    "Init",
    "CommittedMouse",
    "PrunedSubCritical",
    "PrunedWatchdog",
    "PrunedRatchetOrRank",
    "PrunedNonKernelExt",
    "PrunedSnakeObstruction",
    "HaltedAtHorizon"
}

-----------------------------------------------------------------------------
(* Stage 3 Homological Audit Operators (Concrete 0 -> Z -> ZxZ -> Z -> 0)  *)
-----------------------------------------------------------------------------

\* Membership in ker(f_Ext) where f_Ext(e) = gamma * e
InKerExt(e, gamma) == (gamma * e) = 0

\* Connecting homomorphism delta : ker(f_Ext) -> coker(f_TCB) at m = 0
SnakeDelta(e, beta) == beta * e

\* Complete Stage 2 + Stage 3 PCC Gatekeeper Predicate
PCCValid(p) ==
    /\ wellFounded = TRUE
    /\ ticks < MaxTicks
    /\ baseKappa <= p.crit
    /\ p.crit < p.target
    /\ p.target <= MaxRank
    /\ ordinalRank <= p.crit
    /\ p.ratchet > 0
    /\ InKerExt(p.payload, p.mask)
    /\ SnakeDelta(p.payload, p.bleed) = 0

-----------------------------------------------------------------------------
(* Initial State & Three-Stage Next-State Transitions                      *)
-----------------------------------------------------------------------------

Init ==
    /\ baseKappa = BaseKappa
    /\ ordinalRank = BaseKappa
    /\ ticks = 0
    /\ wellFounded = TRUE
    /\ pipelineStage = "Idle"
    /\ stagedPremouse = GenesisRecord
    /\ lastCommittedMouse = GenesisRecord
    /\ lastVerdict = "Init"
    /\ committedObstruction = 0

\* Stage 1 ("Parse, Don't Validate"): only stretching pairs (crit < target)
\* parse into a staged Premouse; committed kernel registers remain isolated.
Stage1ParsePremouse ==
    /\ pipelineStage = "Idle"
    /\ ticks < MaxTicks
    /\ \E c \in CritDomain, t \in TargetDomain, r \in RatchetDomain,
          e \in PayloadDomain, b \in BleedDomain, g \in MaskDomain :
        /\ c < t
        /\ t <= MaxRank
        /\ stagedPremouse' = [
               crit    |-> c,
               target  |-> t,
               ratchet |-> r,
               payload |-> e,
               bleed   |-> b,
               mask    |-> g
           ]
        /\ pipelineStage' = "PremouseParsed"
        /\ UNCHANGED <<baseKappa, ordinalRank, ticks, wellFounded,
                       lastCommittedMouse, lastVerdict, committedObstruction>>

\* Stage 2 & Stage 3 Accept: valid PCC witness + zero Snake obstruction
\* promotes stagedPremouse -> lastCommittedMouse and advances state.
Stage2And3CommitMouse ==
    /\ pipelineStage = "PremouseParsed"
    /\ PCCValid(stagedPremouse)
    /\ ordinalRank' = stagedPremouse.target
    /\ ticks' = ticks + 1
    /\ wellFounded' = TRUE
    /\ baseKappa' = baseKappa
    /\ lastCommittedMouse' = stagedPremouse
    /\ committedObstruction' = SnakeDelta(stagedPremouse.payload, stagedPremouse.bleed)
    /\ lastVerdict' = "CommittedMouse"
    /\ pipelineStage' = "Idle"
    /\ UNCHANGED <<stagedPremouse>>

\* Stage 2 & Stage 3 Deterministic Prune: rejects any invalid or obstructed
\* Premouse while leaving committed kernel state strictly unchanged.
Stage2And3PruneInvalid ==
    /\ pipelineStage = "PremouseParsed"
    /\ ~PCCValid(stagedPremouse)
    /\ lastVerdict' =
        IF ticks >= MaxTicks THEN "PrunedWatchdog"
        ELSE IF stagedPremouse.crit < baseKappa THEN "PrunedSubCritical"
        ELSE IF stagedPremouse.ratchet <= 0 \/ stagedPremouse.crit < ordinalRank THEN "PrunedRatchetOrRank"
        ELSE IF ~InKerExt(stagedPremouse.payload, stagedPremouse.mask) THEN "PrunedNonKernelExt"
        ELSE "PrunedSnakeObstruction"
    /\ pipelineStage' = "Idle"
    /\ UNCHANGED <<baseKappa, ordinalRank, ticks, wellFounded,
                   stagedPremouse, lastCommittedMouse, committedObstruction>>

\* Adversarial attempt to force a transition after watchdog exhaustion
\* (ticks = MaxTicks) or when rank already reached MaxRank: deterministically
\* holds at the Epistemic Horizon without deadlocking or mutating state.
HorizonWatchdogHold ==
    /\ pipelineStage = "Idle"
    /\ (ticks >= MaxTicks \/ ordinalRank >= MaxRank)
    /\ lastVerdict' = "HaltedAtHorizon"
    /\ UNCHANGED <<baseKappa, ordinalRank, ticks, wellFounded,
                   pipelineStage, stagedPremouse, lastCommittedMouse,
                   committedObstruction>>

Next ==
    \/ Stage1ParsePremouse
    \/ Stage2And3CommitMouse
    \/ Stage2And3PruneInvalid
    \/ HorizonWatchdogHold

Spec == Init /\ [][Next]_vars

-----------------------------------------------------------------------------
(* Verified Safety Invariants & Temporal Properties                        *)
-----------------------------------------------------------------------------

RecordInDomain(r) ==
    /\ (r.crit \in CritDomain \/ r.crit = BaseKappa)
    /\ (r.target \in TargetDomain \/ r.target = BaseKappa + 1)
    /\ r.ratchet \in RatchetDomain
    /\ r.payload \in PayloadDomain
    /\ r.bleed \in BleedDomain
    /\ r.mask \in MaskDomain

TypeOK ==
    /\ baseKappa \in Nat
    /\ ordinalRank \in BaseKappa .. MaxRank
    /\ ticks \in 0 .. MaxTicks
    /\ wellFounded \in BOOLEAN
    /\ pipelineStage \in {"Idle", "PremouseParsed"}
    /\ RecordInDomain(stagedPremouse)
    /\ RecordInDomain(lastCommittedMouse)
    /\ lastVerdict \in VerdictSet
    /\ committedObstruction \in Int

\* Invariant I1: Sub-critical threshold kappa never drifts
KappaIsolation ==
    /\ baseKappa = BaseKappa
    /\ ordinalRank >= BaseKappa

\* Invariant I2: Watchdog heartbeat ceiling & well-foundedness hold globally
WatchdogBounded ==
    /\ ticks <= MaxTicks
    /\ wellFounded = TRUE

\* Invariant I3: Every committed VerifiedMouse globally satisfies kappa
\* isolation, positive carry ratchet, kernel membership, and delta = 0.
ZeroSnakeObstruction ==
    /\ committedObstruction = 0
    /\ lastCommittedMouse.crit >= BaseKappa
    /\ lastCommittedMouse.crit < lastCommittedMouse.target
    /\ lastCommittedMouse.ratchet > 0
    /\ InKerExt(lastCommittedMouse.payload, lastCommittedMouse.mask)
    /\ SnakeDelta(lastCommittedMouse.payload, lastCommittedMouse.bleed) = 0

\* Temporal Safety Property: monotone ordinal rank & ticks, immutable kappa,
\* and strict freeze once ticks reaches MaxTicks (No Free Lift).
MonotoneEvolution ==
    [][ /\ ordinalRank' >= ordinalRank
        /\ ticks' >= ticks
        /\ baseKappa' = baseKappa
        /\ (ticks = MaxTicks => ordinalRank' = ordinalRank /\ ticks' = ticks)
      ]_vars

=============================================================================
