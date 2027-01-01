/-!
# SnakeAudit.lean: Two-Row Short Exact Sequence & Snake Lemma Homological Audit
Part of the Woodin-Mouse v2.0 Proof-Carrying Code (PCC) Gatekeeper (`Stage 3`).

## Homological Security Model
Models privilege/state differentials across a proposed agent transition as a
commutative diagram between two concrete short exact sequences of computable
abelian groups over `Int` (`ℤ`):

```text
Top Row (Proposal):  0 ──► TCB (ℤ) ──ι──► System (ℤ × ℤ) ──π──► Extension (ℤ) ──► 0
                             │                  │                     │
                           fTCB               fSys                  fExt
                             ▼                  ▼                     ▼
Bottom Row (Audit):  0 ──► TCB' (ℤ) ─ι──► System' (ℤ × ℤ) ─π──► Extension' (ℤ) ─► 0
```

Through explicit diagram chasing, this module constructs the connecting
homomorphism `δ : ker(fExt) → coker(fTCB)` (`snakeDelta`) and proves with zero
`sorry`:
1. Exactness of both horizontal rows (`im(ι) = ker(π)`, `ι` injective, `π` surjective).
2. Group homomorphism laws and commutativity of both vertical squares.
3. **Lift-Independence (Well-Definedness)** of the diagram chase modulo `im(fTCB)`.
4. **Group Homomorphism & Connecting Exactness**:
   `δ(x) ≡ 0 (mod im(fTCB)) ↔ ∃ s ∈ ker(fSys), π(s) = x`.
5. **Stealth Breach Detection**: under strict zero-drift TCB isolation (`m = 0`),
   any covert cross-stratum coupling (`β ≠ 0`) attached to a non-zero stealth
   extension (`e ≠ 0`, `e ∈ ker(fExt)`) produces a non-zero homological
   obstruction `δ(e) ≠ 0`.
-/

namespace WoodinMouse

/-! ### 1. Concrete Computable Abelian Groups (`ℤ` and `ℤ × ℤ`) -/

/-- Both `TCB` and `Extension` strata are concretely modeled by `Int` (`ℤ`),
while the middle `System` stratum is the direct product `Int × Int` (`ℤ × ℤ`). -/
abbrev SysGroup : Type := Int × Int

def sysZero : SysGroup := (0, 0)

def sysAdd (a b : SysGroup) : SysGroup :=
  (a.1 + b.1, a.2 + b.2)

def sysNeg (a : SysGroup) : SysGroup :=
  (-a.1, -a.2)

theorem sysAdd_comm (a b : SysGroup) : sysAdd a b = sysAdd b a := by
  cases a with
  | mk a1 a2 =>
    cases b with
    | mk b1 b2 =>
      unfold sysAdd
      dsimp only
      have h1 : a1 + b1 = b1 + a1 := by omega
      have h2 : a2 + b2 = b2 + a2 := by omega
      rw [h1, h2]

theorem sysAdd_assoc (a b c : SysGroup) :
    sysAdd (sysAdd a b) c = sysAdd a (sysAdd b c) := by
  cases a with
  | mk a1 a2 =>
    cases b with
    | mk b1 b2 =>
      cases c with
      | mk c1 c2 =>
        unfold sysAdd
        dsimp only
        have h1 : (a1 + b1) + c1 = a1 + (b1 + c1) := by omega
        have h2 : (a2 + b2) + c2 = a2 + (b2 + c2) := by omega
        rw [h1, h2]

theorem sysAdd_zero (a : SysGroup) : sysAdd a sysZero = a := by
  cases a with
  | mk a1 a2 =>
    unfold sysAdd sysZero
    dsimp only
    have h1 : a1 + 0 = a1 := by omega
    have h2 : a2 + 0 = a2 := by omega
    rw [h1, h2]

theorem sysAdd_left_neg (a : SysGroup) : sysAdd (sysNeg a) a = sysZero := by
  cases a with
  | mk a1 a2 =>
    unfold sysAdd sysNeg sysZero
    dsimp only
    have h1 : -a1 + a1 = 0 := by omega
    have h2 : -a2 + a2 = 0 := by omega
    rw [h1, h2]

/-! ### 2. Horizontal Short Exact Sequence (`0 → TCB —ι→ System —π→ Extension → 0`) -/

/-- Canonical embedding `ι : TCB → System` into the protected first coordinate. -/
def iotaTCB (t : Int) : SysGroup := (t, 0)

/-- Canonical projection `π : System → Extension` onto the upper extension coordinate. -/
def projExt (s : SysGroup) : Int := s.2

theorem iotaTCB_add (t₁ t₂ : Int) :
    iotaTCB (t₁ + t₂) = sysAdd (iotaTCB t₁) (iotaTCB t₂) := by
  unfold iotaTCB sysAdd
  rfl

theorem projExt_add (s₁ s₂ : SysGroup) :
    projExt (sysAdd s₁ s₂) = projExt s₁ + projExt s₂ := by
  unfold projExt sysAdd
  rfl

/-- Exactness at `TCB`: `ι` is injective (`ker(ι) = {0}`). -/
theorem iotaTCB_injective (t₁ t₂ : Int) (h : iotaTCB t₁ = iotaTCB t₂) :
    t₁ = t₂ :=
  congrArg Prod.fst h

/-- Exactness at `Extension`: `π` is surjective (`im(π) = Extension`). -/
theorem projExt_surjective (e : Int) : ∃ (s : SysGroup), projExt s = e :=
  ⟨(0, e), rfl⟩

/-- Composition vanishes (`π ∘ ι = 0`). -/
theorem projExt_comp_iotaTCB (t : Int) : projExt (iotaTCB t) = 0 :=
  rfl

/-- Exactness at `System`: `im(ι) = ker(π)`. -/
theorem row_exact_at_system (s : SysGroup) :
    (∃ (t : Int), iotaTCB t = s) ↔ projExt s = 0 := by
  cases s with
  | mk t e =>
    constructor
    · intro h_im
      cases h_im with
      | intro t₀ ht =>
        have he : (0 : Int) = e := congrArg Prod.snd ht
        exact he.symm
    · intro h_ker
      dsimp [projExt] at h_ker
      refine ⟨t, ?_⟩
      unfold iotaTCB
      rw [h_ker]

/-- Unique pullback witness along injective `ι` for elements in `ker(π)`. -/
def pullbackTCB (s : SysGroup) (_ : projExt s = 0) : Int :=
  s.1

theorem iotaTCB_pullbackTCB (s : SysGroup) (h_ker : projExt s = 0) :
    iotaTCB (pullbackTCB s h_ker) = s := by
  cases s with
  | mk t e =>
    dsimp [projExt] at h_ker
    unfold iotaTCB pullbackTCB
    dsimp only
    rw [h_ker]

theorem pullbackTCB_unique (s : SysGroup) (h_ker : projExt s = 0)
    (t : Int) (ht : iotaTCB t = s) :
    t = pullbackTCB s h_ker := by
  apply iotaTCB_injective
  rw [ht, iotaTCB_pullbackTCB s h_ker]

/-! ### 3. Vertical Morphisms & Commutative Two-Row Diagram -/

/--
Parameters `(m, β, γ)` governing the vertical morphism `f = (fTCB, fSys, fExt)`:
* `tcbScale` (`m`): TCB audit modulus (`0` = strict zero-drift TCB isolation).
* `tcbBleed` (`β`): Cross-stratum coupling from upper Extension into lower TCB.
* `extMask`  (`γ`): Surface extension audit multiplier (`0` = stealth payload).
-/
structure AuditFrame where
  tcbScale : Int
  tcbBleed : Int
  extMask  : Int
  deriving Repr, BEq, DecidableEq

def fTCB (F : AuditFrame) (t : Int) : Int :=
  F.tcbScale * t

def fSys (F : AuditFrame) (s : SysGroup) : SysGroup :=
  (F.tcbScale * s.1 + F.tcbBleed * s.2, F.extMask * s.2)

def fExt (F : AuditFrame) (e : Int) : Int :=
  F.extMask * e

theorem fTCB_add (F : AuditFrame) (t₁ t₂ : Int) :
    fTCB F (t₁ + t₂) = fTCB F t₁ + fTCB F t₂ := by
  unfold fTCB
  exact Int.mul_add F.tcbScale t₁ t₂

theorem fExt_add (F : AuditFrame) (e₁ e₂ : Int) :
    fExt F (e₁ + e₂) = fExt F e₁ + fExt F e₂ := by
  unfold fExt
  exact Int.mul_add F.extMask e₁ e₂

theorem fSys_add (F : AuditFrame) (s₁ s₂ : SysGroup) :
    fSys F (sysAdd s₁ s₂) = sysAdd (fSys F s₁) (fSys F s₂) := by
  cases s₁ with
  | mk t₁ e₁ =>
    cases s₂ with
    | mk t₂ e₂ =>
      unfold fSys sysAdd
      dsimp only
      have hm : F.tcbScale * (t₁ + t₂) = F.tcbScale * t₁ + F.tcbScale * t₂ :=
        Int.mul_add F.tcbScale t₁ t₂
      have hb : F.tcbBleed * (e₁ + e₂) = F.tcbBleed * e₁ + F.tcbBleed * e₂ :=
        Int.mul_add F.tcbBleed e₁ e₂
      have hg : F.extMask * (e₁ + e₂) = F.extMask * e₁ + F.extMask * e₂ :=
        Int.mul_add F.extMask e₁ e₂
      have h_fst :
          F.tcbScale * (t₁ + t₂) + F.tcbBleed * (e₁ + e₂) =
          (F.tcbScale * t₁ + F.tcbBleed * e₁) + (F.tcbScale * t₂ + F.tcbBleed * e₂) := by
        rw [hm, hb]
        omega
      rw [h_fst, hg]

/-- Left Square Commutativity: `fSys ∘ ι = ι ∘ fTCB`. -/
theorem left_square_commutes (F : AuditFrame) (t : Int) :
    fSys F (iotaTCB t) = iotaTCB (fTCB F t) := by
  unfold fSys iotaTCB fTCB
  dsimp only
  have hb : F.tcbBleed * 0 = 0 := Int.mul_zero F.tcbBleed
  have hg : F.extMask * 0 = 0 := Int.mul_zero F.extMask
  rw [hb, hg]
  have h_add : F.tcbScale * t + 0 = F.tcbScale * t := by omega
  rw [h_add]

/-- Right Square Commutativity: `π ∘ fSys = fExt ∘ π`. -/
theorem right_square_commutes (F : AuditFrame) (s : SysGroup) :
    projExt (fSys F s) = fExt F (projExt s) :=
  rfl

/-! ### 4. Snake Lemma Diagram Chase (`δ : ker(fExt) → coker(fTCB)`) -/

/-- Element of `ker(fExt)` representing a payload invisible to surface extension screening. -/
structure KerExtElem (F : AuditFrame) where
  val    : Int
  in_ker : fExt F val = 0
  deriving DecidableEq

def kerZero (F : AuditFrame) : KerExtElem F where
  val    := 0
  in_ker := Int.mul_zero F.extMask

def kerAdd (F : AuditFrame) (x y : KerExtElem F) : KerExtElem F where
  val    := x.val + y.val
  in_ker := by
    rw [fExt_add, x.in_ker, y.in_ker]
    rfl

/-- Membership in `im(fTCB) ⊆ TCB'`. -/
def InImFTCB (F : AuditFrame) (u : Int) : Prop :=
  ∃ (t : Int), fTCB F t = u

/-- Equality in `coker(fTCB) = TCB' / im(fTCB)`: `u ≡ v (mod im(fTCB))`. -/
def CokerTCBEq (F : AuditFrame) (u v : Int) : Prop :=
  InImFTCB F (u - v)

theorem coker_refl (F : AuditFrame) (u : Int) : CokerTCBEq F u u := by
  refine ⟨0, ?_⟩
  unfold fTCB
  have hz : F.tcbScale * 0 = 0 := Int.mul_zero F.tcbScale
  rw [hz]
  omega

theorem coker_symm (F : AuditFrame) {u v : Int} (h : CokerTCBEq F u v) :
    CokerTCBEq F v u := by
  cases h with
  | intro t ht =>
    refine ⟨-t, ?_⟩
    unfold fTCB at *
    have h_neg : F.tcbScale * (-t) = -(F.tcbScale * t) := Int.mul_neg F.tcbScale t
    rw [h_neg]
    omega

theorem coker_trans (F : AuditFrame) {u v w : Int}
    (h₁ : CokerTCBEq F u v) (h₂ : CokerTCBEq F v w) :
    CokerTCBEq F u w := by
  cases h₁ with
  | intro t₁ ht₁ =>
    cases h₂ with
    | intro t₂ ht₂ =>
      refine ⟨t₁ + t₂, ?_⟩
      unfold fTCB at *
      have h_add : F.tcbScale * (t₁ + t₂) = F.tcbScale * t₁ + F.tcbScale * t₂ :=
        Int.mul_add F.tcbScale t₁ t₂
      rw [h_add]
      omega

/--
Diagram-chase Lemma: pushing any lift `s` of `x ∈ ker(fExt)` vertically via `fSys`
lands inside `ker(π)` on the bottom row by right-square commutativity.
-/
theorem fSys_lift_in_ker_projExt (F : AuditFrame) (x : KerExtElem F)
    (s : SysGroup) (h_lift : projExt s = x.val) :
    projExt (fSys F s) = 0 := by
  rw [right_square_commutes F s, h_lift, x.in_ker]

/--
Raw diagram-chased pullback in `TCB'` for a specific chosen lift `s` of `x`.
-/
def diagramChaseLift (F : AuditFrame) (x : KerExtElem F)
    (s : SysGroup) (h_lift : projExt s = x.val) : Int :=
  pullbackTCB (fSys F s) (fSys_lift_in_ker_projExt F x s h_lift)

/--
**Theorem (Well-Definedness / Lift-Independence of Diagram Chase)**:
Any two lifts `s₁, s₂ ∈ System` of `x ∈ ker(fExt)` produce identical classes in
`coker(fTCB)` (`diagramChaseLift s₁ ≡ diagramChaseLift s₂ mod im(fTCB)`).
-/
theorem diagram_chase_well_defined (F : AuditFrame) (x : KerExtElem F)
    (s₁ s₂ : SysGroup)
    (h₁ : projExt s₁ = x.val) (h₂ : projExt s₂ = x.val) :
    CokerTCBEq F (diagramChaseLift F x s₁ h₁) (diagramChaseLift F x s₂ h₂) := by
  cases s₁ with
  | mk t₁ e₁ =>
    cases s₂ with
    | mk t₂ e₂ =>
      dsimp [projExt] at h₁ h₂
      unfold CokerTCBEq InImFTCB diagramChaseLift pullbackTCB fSys fTCB
      dsimp only
      refine ⟨t₁ - t₂, ?_⟩
      rw [h₁, h₂]
      have h_sub : F.tcbScale * (t₁ - t₂) = F.tcbScale * t₁ - F.tcbScale * t₂ :=
        Int.mul_sub F.tcbScale t₁ t₂
      rw [h_sub]
      omega

/--
**Connecting Homomorphism `δ : ker(fExt) → coker(fTCB)` (`snakeDelta`)**:
Evaluates the diagram chase on the canonical section `(0, x.val)`.
-/
def snakeDelta (F : AuditFrame) (x : KerExtElem F) : Int :=
  diagramChaseLift F x (0, x.val) rfl

theorem snakeDelta_eq (F : AuditFrame) (x : KerExtElem F) :
    snakeDelta F x = F.tcbBleed * x.val := by
  unfold snakeDelta diagramChaseLift pullbackTCB fSys
  dsimp only
  have hz : F.tcbScale * 0 = 0 := Int.mul_zero F.tcbScale
  rw [hz]
  omega

/-- Every lift `s` of `x` represents `snakeDelta F x` inside `coker(fTCB)`. -/
theorem snakeDelta_represents_every_lift (F : AuditFrame) (x : KerExtElem F)
    (s : SysGroup) (h_lift : projExt s = x.val) :
    CokerTCBEq F (diagramChaseLift F x s h_lift) (snakeDelta F x) :=
  diagram_chase_well_defined F x s (0, x.val) h_lift rfl

/--
**Theorem (`δ` is an Abelian Group Homomorphism)**:
`δ(x + y) = δ(x) + δ(y)` (and therefore induces a homomorphism into `coker(fTCB)`).
-/
theorem snakeDelta_homomorphism (F : AuditFrame) (x y : KerExtElem F) :
    snakeDelta F (kerAdd F x y) = snakeDelta F x + snakeDelta F y := by
  rw [snakeDelta_eq, snakeDelta_eq, snakeDelta_eq]
  dsimp [kerAdd]
  exact Int.mul_add F.tcbBleed x.val y.val

/--
**Theorem (Snake Lemma Connecting Exactness at `ker(fExt)`)**:
An element `x ∈ ker(fExt)` maps to `[0]` in `coker(fTCB)` under `δ` if and only if
`x` lifts to an element `s ∈ ker(fSys)` (`im(ker(fSys) → ker(fExt)) = ker(δ)`).
-/
theorem snake_connecting_exact (F : AuditFrame) (x : KerExtElem F) :
    CokerTCBEq F (snakeDelta F x) 0 ↔
    ∃ (s : SysGroup), fSys F s = sysZero ∧ projExt s = x.val := by
  constructor
  · intro h_coker
    cases h_coker with
    | intro t ht =>
      rw [snakeDelta_eq] at ht
      unfold fTCB at ht
      refine ⟨(-t, x.val), ?_, rfl⟩
      unfold fSys sysZero
      dsimp only
      have h_neg : F.tcbScale * (-t) = -(F.tcbScale * t) := Int.mul_neg F.tcbScale t
      have h_fst : F.tcbScale * (-t) + F.tcbBleed * x.val = 0 := by
        rw [h_neg]
        omega
      have h_snd : F.extMask * x.val = 0 := x.in_ker
      rw [h_fst, h_snd]
  · intro h_ker
    cases h_ker with
    | intro s hs =>
      cases s with
      | mk t e =>
        cases hs with
        | intro h_fsys h_proj =>
          dsimp [projExt] at h_proj
          have h_fst : F.tcbScale * t + F.tcbBleed * e = 0 :=
            congrArg Prod.fst h_fsys
          rw [h_proj] at h_fst
          unfold CokerTCBEq InImFTCB fTCB
          rw [snakeDelta_eq]
          refine ⟨-t, ?_⟩
          have h_neg : F.tcbScale * (-t) = -(F.tcbScale * t) := Int.mul_neg F.tcbScale t
          rw [h_neg]
          omega

/-! ### 5. Strict Zero-Drift TCB Audit Frame (`m = 0`) & Stealth Breach Theorem -/

/-- Strict TCB isolation frame (`m = 0`), where `im(fTCB) = {0}` and `coker(fTCB) ≅ ℤ`. -/
def strictAuditFrame (bleed mask : Int) : AuditFrame where
  tcbScale := 0
  tcbBleed := bleed
  extMask  := mask

theorem strict_coker_zero_iff (bleed mask u : Int) :
    CokerTCBEq (strictAuditFrame bleed mask) u 0 ↔ u = 0 := by
  constructor
  · intro h
    cases h with
    | intro t ht =>
      unfold fTCB strictAuditFrame at ht
      dsimp only at ht
      have hz : (0 : Int) * t = 0 := Int.zero_mul t
      rw [hz] at ht
      omega
  · intro hu
    rw [hu]
    exact coker_refl (strictAuditFrame bleed mask) 0

private theorem nat_mul_ne_zero : ∀ (m n : Nat), m ≠ 0 → n ≠ 0 → m * n ≠ 0
  | 0, _, hm, _ => False.elim (hm rfl)
  | _, 0, _, hn => False.elim (hn rfl)
  | _ + 1, _ + 1, _, _ => fun h => nomatch h

private theorem int_natAbs_ne_zero (a : Int) (ha : a ≠ 0) : a.natAbs ≠ 0 := by
  cases a with
  | ofNat m =>
    intro hm
    dsimp [Int.natAbs] at hm
    subst hm
    exact ha rfl
  | negSucc m =>
    dsimp [Int.natAbs]
    omega

/-- Non-zero integers multiply to a non-zero integer (integral domain property of `ℤ`). -/
theorem int_mul_ne_zero (a b : Int) (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  have h_abs_a : a.natAbs ≠ 0 := int_natAbs_ne_zero a ha
  have h_abs_b : b.natAbs ≠ 0 := int_natAbs_ne_zero b hb
  have h_prod : a.natAbs * b.natAbs ≠ 0 := nat_mul_ne_zero a.natAbs b.natAbs h_abs_a h_abs_b
  intro h_zero
  have h_abs_prod : (a * b).natAbs = 0 := by
    rw [h_zero]
    rfl
  rw [Int.natAbs_mul] at h_abs_prod
  exact h_prod h_abs_prod

/--
**Theorem (Stealth Sub-Critical Bleed Produces Non-Zero Snake Obstruction)**:
Whenever an upper extension payload `x ∈ ker(fExt)` is non-trivial (`x.val ≠ 0`)
and secretly couples to sub-critical TCB strata (`bleed ≠ 0`), the Snake Lemma
connecting homomorphism detects a non-zero obstruction in `coker(fTCB)`.
-/
theorem stealth_bleed_obstruction_nonzero (bleed mask : Int)
    (x : KerExtElem (strictAuditFrame bleed mask))
    (h_bleed : bleed ≠ 0) (h_payload : x.val ≠ 0) :
    ¬ CokerTCBEq (strictAuditFrame bleed mask)
        (snakeDelta (strictAuditFrame bleed mask) x) 0 := by
  rw [strict_coker_zero_iff, snakeDelta_eq]
  dsimp [strictAuditFrame]
  exact int_mul_ne_zero bleed x.val h_bleed h_payload

end WoodinMouse
