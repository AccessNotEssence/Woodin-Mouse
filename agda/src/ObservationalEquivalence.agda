{-# OPTIONS --cubical --guardedness #-}

--------------------------------------------------------------------------------
-- ObservationalEquivalence.agda: TCB Observational Equivalence Across Refactorings
-- Part of Woodin-Mouse v2.0 Multi-Formalism Verification Suite (Phase 2).
--
-- Conservatively extends `Base.agda` (`FibrantPremouse`, `isSetFibrantPremouse`)
-- with zero postulates to prove that refactoring the upper Extension layer:
--   1. Induces an explicit constructive isomorphism (`systemRefactorIso`) and
--      univalent type path (`SystemRefactorPath`) whose computational transport
--      (`uaβ`) leaves the underlying TCB projection strictly invariant.
--   2. Induces a multi-step behavioral bisimulation and a unified cubical path
--      in the infinite trace space `ℕ → FibrantPremouse`
--      (`observational-trace-equivalence-path`) across step engines.
--   3. Admits unique 2-cell coherence (`observational-trace-path-unique`) and
--      locks `criticalKappa` along every step of the refactored trace.
--   4. Refutes any sub-critical `criticalKappa` drift (`⊥`, negative Red-Team
--      impossibility proof).
--------------------------------------------------------------------------------

module ObservationalEquivalence where

open import Base
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Univalence
open import Cubical.Data.Empty using (⊥)

--------------------------------------------------------------------------------
-- 1. Layered Micro-Kernel Architecture (TCB Core × Polymorphic Upper Extension)
--------------------------------------------------------------------------------

record LayeredSystem (Ext : Type₀) : Type₀ where
  constructor mkSystem
  field
    tcbCore       : FibrantPremouse
    watchdogTicks : ℕ
    upperExt      : Ext

-- Observable projection onto the protected TCB stratum
observeTCB : {Ext : Type₀} → LayeredSystem Ext → FibrantPremouse
observeTCB = LayeredSystem.tcbCore

observeKappa : {Ext : Type₀} → LayeredSystem Ext → ℕ
observeKappa s = FibrantPremouse.criticalKappa (observeTCB s)

--------------------------------------------------------------------------------
-- 2. Constructive Upper-Layer Refactoring Isomorphism & Computational Transport
--------------------------------------------------------------------------------

-- Lifts any upper-extension isomorphism `Iso Ext₁ Ext₂` to the full layered
-- system while holding `tcbCore` and `watchdogTicks` definitionally fixed.
systemRefactorIso : {Ext₁ Ext₂ : Type₀}
                  → Iso Ext₁ Ext₂
                  → Iso (LayeredSystem Ext₁) (LayeredSystem Ext₂)
Iso.fun (systemRefactorIso refIso) (mkSystem tcb ticks ext) =
  mkSystem tcb ticks (Iso.fun refIso ext)
Iso.inv (systemRefactorIso refIso) (mkSystem tcb ticks ext') =
  mkSystem tcb ticks (Iso.inv refIso ext')
Iso.rightInv (systemRefactorIso refIso) (mkSystem tcb ticks ext') i =
  mkSystem tcb ticks (Iso.rightInv refIso ext' i)
Iso.leftInv (systemRefactorIso refIso) (mkSystem tcb ticks ext) i =
  mkSystem tcb ticks (Iso.leftInv refIso ext i)

systemRefactorEquiv : {Ext₁ Ext₂ : Type₀}
                    → Iso Ext₁ Ext₂
                    → LayeredSystem Ext₁ ≃ LayeredSystem Ext₂
systemRefactorEquiv refIso = isoToEquiv (systemRefactorIso refIso)

SystemRefactorPath : {Ext₁ Ext₂ : Type₀}
                   → Iso Ext₁ Ext₂
                   → LayeredSystem Ext₁ ≡ LayeredSystem Ext₂
SystemRefactorPath refIso = ua (systemRefactorEquiv refIso)

-- Direct forward refactoring map preserves TCB observation definitionally
refactor-preserves-tcb-def :
  {Ext₁ Ext₂ : Type₀} (refIso : Iso Ext₁ Ext₂) (s : LayeredSystem Ext₁)
  → observeTCB (Iso.fun (systemRefactorIso refIso) s) ≡ observeTCB s
refactor-preserves-tcb-def _ _ = refl

-- Non-trivial computational Glue transport (`uaβ`): transporting a kernel state
-- across `SystemRefactorPath` preserves its observable TCB state along a path.
transport-preserves-tcb :
  {Ext₁ Ext₂ : Type₀} (refIso : Iso Ext₁ Ext₂) (s : LayeredSystem Ext₁)
  → observeTCB (transport (SystemRefactorPath refIso) s) ≡ observeTCB s
transport-preserves-tcb refIso s =
  cong observeTCB (uaβ (systemRefactorEquiv refIso) s)

-- Round-trip refactoring coherence path on the full system state
roundtrip-system-coherence :
  {Ext₁ Ext₂ : Type₀} (refIso : Iso Ext₁ Ext₂) (s : LayeredSystem Ext₁)
  → Iso.inv (systemRefactorIso refIso) (Iso.fun (systemRefactorIso refIso) s) ≡ s
roundtrip-system-coherence refIso s =
  Iso.leftInv (systemRefactorIso refIso) s

--------------------------------------------------------------------------------
-- 3. Multi-Step Behavioral Bisimulation & Infinite Trace Observational Path
--------------------------------------------------------------------------------

iterateStep : {S : Type₀} → (S → S) → ℕ → S → S
iterateStep _      zero    s = s
iterateStep stepFn (suc n) s = stepFn (iterateStep stepFn n s)

-- Observable infinite execution stream `ℕ → FibrantPremouse` projected onto TCB
tcbExecutionTrace : {Ext : Type₀}
                  → (LayeredSystem Ext → LayeredSystem Ext)
                  → LayeredSystem Ext
                  → (ℕ → FibrantPremouse)
tcbExecutionTrace stepFn s n = observeTCB (iterateStep stepFn n s)

-- Commutation condition asserting that refactored step engine `step₂` simulates
-- `step₁` through `systemRefactorIso refIso`.
StepSimulation : {Ext₁ Ext₂ : Type₀}
               → Iso Ext₁ Ext₂
               → (LayeredSystem Ext₁ → LayeredSystem Ext₁)
               → (LayeredSystem Ext₂ → LayeredSystem Ext₂)
               → Type₀
StepSimulation {Ext₁} refIso step₁ step₂ =
  (s : LayeredSystem Ext₁)
  → Iso.fun (systemRefactorIso refIso) (step₁ s)
    ≡ step₂ (Iso.fun (systemRefactorIso refIso) s)

-- Inductive simulation across arbitrary finite step horizons `n : ℕ`
iterate-simulation-commutes :
  {Ext₁ Ext₂ : Type₀}
  (refIso : Iso Ext₁ Ext₂)
  (step₁ : LayeredSystem Ext₁ → LayeredSystem Ext₁)
  (step₂ : LayeredSystem Ext₂ → LayeredSystem Ext₂)
  → StepSimulation refIso step₁ step₂
  → (n : ℕ) (s : LayeredSystem Ext₁)
  → Iso.fun (systemRefactorIso refIso) (iterateStep step₁ n s)
    ≡ iterateStep step₂ n (Iso.fun (systemRefactorIso refIso) s)
iterate-simulation-commutes _      _     _     _   zero    _ = refl
iterate-simulation-commutes refIso step₁ step₂ sim (suc n) s =
  sim (iterateStep step₁ n s)
  ∙ cong step₂ (iterate-simulation-commutes refIso step₁ step₂ sim n s)

-- Pointwise TCB observational equality at every step `n : ℕ`
pointwise-tcb-observation-eq :
  {Ext₁ Ext₂ : Type₀}
  (refIso : Iso Ext₁ Ext₂)
  (step₁ : LayeredSystem Ext₁ → LayeredSystem Ext₁)
  (step₂ : LayeredSystem Ext₂ → LayeredSystem Ext₂)
  → StepSimulation refIso step₁ step₂
  → (s : LayeredSystem Ext₁) (n : ℕ)
  → tcbExecutionTrace step₁ s n
    ≡ tcbExecutionTrace step₂ (Iso.fun (systemRefactorIso refIso) s) n
pointwise-tcb-observation-eq refIso step₁ step₂ sim s n =
  cong observeTCB (iterate-simulation-commutes refIso step₁ step₂ sim n s)

-- Unified Cubical Path in the Function Space `ℕ → FibrantPremouse`:
-- Proves that the entire observable TCB trajectory before and after upper-layer
-- refactoring is connected by a constructive cubical homotopy path.
observational-trace-equivalence-path :
  {Ext₁ Ext₂ : Type₀}
  (refIso : Iso Ext₁ Ext₂)
  (step₁ : LayeredSystem Ext₁ → LayeredSystem Ext₁)
  (step₂ : LayeredSystem Ext₂ → LayeredSystem Ext₂)
  → StepSimulation refIso step₁ step₂
  → (s : LayeredSystem Ext₁)
  → tcbExecutionTrace step₁ s
    ≡ tcbExecutionTrace step₂ (Iso.fun (systemRefactorIso refIso) s)
observational-trace-equivalence-path refIso step₁ step₂ sim s i n =
  pointwise-tcb-observation-eq refIso step₁ step₂ sim s n i

-- Higher 2-Cell Coherence: any two observational trace equivalence paths are
-- themselves homotopic (`p ≡ q`), eliminating covert higher-loop divergence.
observational-trace-path-unique :
  {T₁ T₂ : ℕ → FibrantPremouse}
  (p q : T₁ ≡ T₂)
  → p ≡ q
observational-trace-path-unique {T₁} {T₂} p q i j n =
  isSetFibrantPremouse (T₁ n) (T₂ n) (λ k → p k n) (λ k → q k n) i j

-- Critical-Point Lock Along Refactored Trajectories: if `step₁` preserves `κ`,
-- then `step₂` on the refactored system also locks `κ` at every step `n`.
kappa-locked-across-refactored-trace :
  {Ext₁ Ext₂ : Type₀}
  (refIso : Iso Ext₁ Ext₂)
  (step₁ : LayeredSystem Ext₁ → LayeredSystem Ext₁)
  (step₂ : LayeredSystem Ext₂ → LayeredSystem Ext₂)
  → StepSimulation refIso step₁ step₂
  → ((s : LayeredSystem Ext₁) → observeKappa (step₁ s) ≡ observeKappa s)
  → (s : LayeredSystem Ext₁) (n : ℕ)
  → FibrantPremouse.criticalKappa
      (tcbExecutionTrace step₂ (Iso.fun (systemRefactorIso refIso) s) n)
    ≡ observeKappa s
kappa-locked-across-refactored-trace refIso step₁ step₂ sim κInv s zero =
  refl
kappa-locked-across-refactored-trace refIso step₁ step₂ sim κInv s (suc n) =
  sym (path-preserves-kappa (pointwise-tcb-observation-eq refIso step₁ step₂ sim s (suc n)))
  ∙ κInv (iterateStep step₁ n s)
  ∙ path-preserves-kappa (pointwise-tcb-observation-eq refIso step₁ step₂ sim s n)
  ∙ kappa-locked-across-refactored-trace refIso step₁ step₂ sim κInv s n

--------------------------------------------------------------------------------
-- 4. Concrete Upper-Extension Refactoring Instance (Layout Swap, 0 Postulates)
--------------------------------------------------------------------------------

record FlatExtLayout : Type₀ where
  constructor mkFlatExt
  field
    payloadVal : ℕ
    ratchetVal : ℕ

record SwappedExtLayout : Type₀ where
  constructor mkSwappedExt
  field
    ratchetSlot : ℕ
    payloadSlot : ℕ

layoutSwapIso : Iso FlatExtLayout SwappedExtLayout
Iso.fun layoutSwapIso (mkFlatExt p r) = mkSwappedExt r p
Iso.inv layoutSwapIso (mkSwappedExt r p) = mkFlatExt p r
Iso.rightInv layoutSwapIso (mkSwappedExt _ _) = refl
Iso.leftInv layoutSwapIso (mkFlatExt _ _) = refl

stepFlat : LayeredSystem FlatExtLayout → LayeredSystem FlatExtLayout
stepFlat (mkSystem (mkPremouse κ ρ) ticks (mkFlatExt p r)) =
  mkSystem (mkPremouse κ (suc ρ)) (suc ticks) (mkFlatExt (suc p) r)

stepSwapped : LayeredSystem SwappedExtLayout → LayeredSystem SwappedExtLayout
stepSwapped (mkSystem (mkPremouse κ ρ) ticks (mkSwappedExt r p)) =
  mkSystem (mkPremouse κ (suc ρ)) (suc ticks) (mkSwappedExt r (suc p))

concrete-layout-simulation : StepSimulation layoutSwapIso stepFlat stepSwapped
concrete-layout-simulation (mkSystem (mkPremouse _ _) _ (mkFlatExt _ _)) = refl

concrete-trace-equivalence :
  (s : LayeredSystem FlatExtLayout)
  → tcbExecutionTrace stepFlat s
    ≡ tcbExecutionTrace stepSwapped (Iso.fun (systemRefactorIso layoutSwapIso) s)
concrete-trace-equivalence =
  observational-trace-equivalence-path layoutSwapIso stepFlat stepSwapped
    concrete-layout-simulation

--------------------------------------------------------------------------------
-- 5. Negative / Red-Team Refutation: Sub-Critical `κ` Drift Destroys Equivalence
--------------------------------------------------------------------------------

positive-shift-ne : (κ d : ℕ) → (κ + suc d) ≡ κ → ⊥
positive-shift-ne zero    _ p = snotz p
positive-shift-ne (suc κ) d p = positive-shift-ne κ d (injSuc p)

-- Any malicious transition that shifts `criticalKappa` by `suc d` (`d ≥ 0`)
-- has an uninhabited observational equivalence path space (`→ ⊥`).
subcritical-drift-refutes-tcb-equivalence :
  {Ext₁ Ext₂ : Type₀}
  (κ d ρ₁ ρ₂ t₁ t₂ : ℕ) (e₁ : Ext₁) (e₂ : Ext₂)
  → observeTCB (mkSystem (mkPremouse (κ + suc d) ρ₁) t₁ e₁)
    ≡ observeTCB (mkSystem (mkPremouse κ ρ₂) t₂ e₂)
  → ⊥
subcritical-drift-refutes-tcb-equivalence κ d _ _ _ _ _ _ p =
  positive-shift-ne κ d (path-preserves-kappa p)

-- Fibrant shadow of a PCC promotion certificate bundling κ-isolation,
-- bounded watchdog slack (`suc ticks + slack ≡ maxTicks`), and zero obstruction.
record FibrantAuditWitness (baseKappa propKappa ticks maxTicks obstruction : ℕ) : Type₀ where
  constructor mkFibrantWitness
  field
    slack        : ℕ
    kappaLocked  : propKappa ≡ baseKappa
    withinBudget : (ticks + suc slack) ≡ maxTicks
    zeroDelta    : obstruction ≡ zero

-- Red-Team Refutation 2 (Watchdog Overflow): once `ticks ≡ maxTicks`, no slack
-- can satisfy `(maxTicks + suc slack) ≡ maxTicks`.
agda-redteam-watchdog-overflow-empty :
  (baseKappa propKappa maxTicks obs : ℕ)
  → FibrantAuditWitness baseKappa propKappa maxTicks maxTicks obs
  → ⊥
agda-redteam-watchdog-overflow-empty _ _ maxTicks _ w =
  positive-shift-ne maxTicks (FibrantAuditWitness.slack w)
    (FibrantAuditWitness.withinBudget w)

-- Red-Team Refutation 3 (Non-Zero Snake Obstruction): any non-zero homological
-- obstruction `suc k` has an uninhabited `FibrantAuditWitness` type.
agda-redteam-nonzero-obstruction-empty :
  (baseKappa propKappa ticks maxTicks k : ℕ)
  → FibrantAuditWitness baseKappa propKappa ticks maxTicks (suc k)
  → ⊥
agda-redteam-nonzero-obstruction-empty _ _ _ _ _ w =
  snotz (FibrantAuditWitness.zeroDelta w)
