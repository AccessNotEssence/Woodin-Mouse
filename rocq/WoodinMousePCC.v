(******************************************************************************)
(* WoodinMousePCC.v: Executable PCC Verifier & Snake Lemma Gatekeeper in Rocq *)
(* Part of Woodin-Mouse v2.0 Multi-Formalism Safety Micro-Kernel (Phase 2).   *)
(*                                                                            *)
(* Implements and machine-checks (0 Admitted / 0 Axioms):                     *)
(*   1. Stage 1 ("Parse, Don't Validate"): `parse_premouse` producing a       *)
(*      dependently certified `Premouse` (`crit < target`).                   *)
(*   2. Stage 3 Concrete Two-Row Short Exact Sequence over `Z` and `Z * Z`,   *)
(*      square commutativity, lift-independence of the diagram chase, and     *)
(*      executable connecting homomorphism `snake_delta`.                     *)
(*   3. Stage 2 & 3 Executable PCC Verifier (`verify_pcc`) and single-step    *)
(*      state-machine transition (`step_verified`) with invariant proofs.     *)
(*   4. Universal Red-Team refutation theorems proving sub-critical writes,   *)
(*      watchdog overflows, forged zero ratchets, and stealth Snake bleeds    *)
(*      are rejected under every possible certificate.                        *)
(******************************************************************************)

From Stdlib Require Import Arith ZArith Bool Lia.
Open Scope nat_scope.

Section WoodinMouseRocqKernel.

(* ========================================================================== *)
(* 1. Discrete Base-2 Kummer Carry Ratchet & Watchdog Constants               *)
(* ========================================================================== *)

Definition max_heartbeat_ticks : nat := 1000.

Fixpoint binary_carry_count (fuel a b carry : nat) : nat :=
  match fuel with
  | 0 => 0
  | S fuel' =>
      let digit_sum := (Nat.modulo a 2) + (Nat.modulo b 2) + carry in
      let next_carry := Nat.div digit_sum 2 in
      next_carry + binary_carry_count fuel' (Nat.div a 2) (Nat.div b 2) next_carry
  end.

Example kummer_carry_demo : binary_carry_count 8 19 13 0 = 5 := eq_refl.

(* ========================================================================== *)
(* 2. Stage 1 ("Parse, Don't Validate"): Raw Input -> Typed Premouse          *)
(* ========================================================================== *)

Inductive ActionTag : Type :=
  | ActExtend
  | ActRefactor
  | ActPing.

Record RawCommand : Type := mkRawCommand {
  raw_tag     : ActionTag;
  raw_crit    : nat;
  raw_target  : nat;
  raw_ratchet : nat;
  raw_payload : Z;
  raw_bleed   : Z;
  raw_mask    : Z
}.

(* A Premouse embeds the boolean stretch certificate `(pm_crit <? pm_target) = true`
   directly in its type, making non-stretching candidates unrepresentable. *)
Record Premouse : Type := mkPremouse {
  pm_tag       : ActionTag;
  pm_crit      : nat;
  pm_target    : nat;
  pm_ratchet   : nat;
  pm_payload   : Z;
  pm_bleed     : Z;
  pm_mask      : Z;
  pm_stretches : (pm_crit <? pm_target) = true
}.

Definition parse_premouse (cmd : RawCommand) : option Premouse :=
  match (raw_crit cmd <? raw_target cmd) as b
        return ((raw_crit cmd <? raw_target cmd) = b -> option Premouse) with
  | true => fun H_stretch =>
      Some {|
        pm_tag       := raw_tag cmd;
        pm_crit      := raw_crit cmd;
        pm_target    := raw_target cmd;
        pm_ratchet   := raw_ratchet cmd;
        pm_payload   := raw_payload cmd;
        pm_bleed     := raw_bleed cmd;
        pm_mask      := raw_mask cmd;
        pm_stretches := H_stretch
      |}
  | false => fun _ => None
  end eq_refl.

Theorem parsed_premouse_strictly_stretches :
  forall (cmd : RawCommand) (p : Premouse),
    parse_premouse cmd = Some p -> pm_crit p < pm_target p.
Proof.
  intros cmd p _.
  apply Nat.ltb_lt.
  exact (pm_stretches p).
Qed.

(* ========================================================================== *)
(* 3. Stage 3 Concrete Two-Row Short Exact Sequence & Snake Connecting Map    *)
(* ========================================================================== *)

Definition iota_tcb (t : Z) : Z * Z := (t, 0%Z).
Definition proj_ext (s : Z * Z) : Z := snd s.

Theorem iota_tcb_injective :
  forall (t1 t2 : Z), iota_tcb t1 = iota_tcb t2 -> t1 = t2.
Proof.
  intros t1 t2 H.
  inversion H.
  reflexivity.
Qed.

Theorem proj_ext_surjective :
  forall (e : Z), exists (s : Z * Z), proj_ext s = e.
Proof.
  intro e.
  exists (0%Z, e).
  reflexivity.
Qed.

Theorem row_exact_at_system :
  forall (s : Z * Z),
    (exists (t : Z), iota_tcb t = s) <-> proj_ext s = 0%Z.
Proof.
  intros [t e].
  unfold iota_tcb, proj_ext; simpl.
  split.
  - intros [t0 H]. inversion H. reflexivity.
  - intro He. exists t. subst e. reflexivity.
Qed.

Record AuditFrame : Type := mkAuditFrame {
  af_scale : Z;
  af_bleed : Z;
  af_mask  : Z
}.

Definition f_tcb (F : AuditFrame) (t : Z) : Z :=
  (af_scale F * t)%Z.

Definition f_sys (F : AuditFrame) (s : Z * Z) : Z * Z :=
  ((af_scale F * fst s + af_bleed F * snd s)%Z, (af_mask F * snd s)%Z).

Definition f_ext (F : AuditFrame) (e : Z) : Z :=
  (af_mask F * e)%Z.

Theorem left_square_commutes :
  forall (F : AuditFrame) (t : Z),
    f_sys F (iota_tcb t) = iota_tcb (f_tcb F t).
Proof.
  intros F t.
  unfold f_sys, iota_tcb, f_tcb; simpl.
  f_equal; lia.
Qed.

Theorem right_square_commutes :
  forall (F : AuditFrame) (s : Z * Z),
    proj_ext (f_sys F s) = f_ext F (proj_ext s).
Proof.
  intros F [t e].
  reflexivity.
Qed.

Definition diagram_chase_lift (F : AuditFrame) (s : Z * Z) : Z :=
  fst (f_sys F s).

(* Lift-Independence of the Snake Lemma Diagram Chase modulo im(f_tcb) *)
Theorem diagram_chase_lift_independent :
  forall (F : AuditFrame) (e : Z) (s1 s2 : Z * Z),
    proj_ext s1 = e ->
    proj_ext s2 = e ->
    exists (k : Z),
      (diagram_chase_lift F s1 - diagram_chase_lift F s2)%Z = f_tcb F k.
Proof.
  intros F e [t1 e1] [t2 e2] H1 H2.
  unfold proj_ext in H1, H2; simpl in H1, H2.
  subst e1 e2.
  exists (t1 - t2)%Z.
  unfold diagram_chase_lift, f_sys, f_tcb; simpl.
  nia.
Qed.

Definition snake_delta (F : AuditFrame) (e : Z) : Z :=
  diagram_chase_lift F (0%Z, e).

Theorem snake_delta_formula :
  forall (F : AuditFrame) (e : Z),
    snake_delta F e = (af_bleed F * e)%Z.
Proof.
  intros F e.
  unfold snake_delta, diagram_chase_lift, f_sys; simpl.
  lia.
Qed.

Theorem snake_connecting_exact :
  forall (F : AuditFrame) (e : Z),
    f_ext F e = 0%Z ->
    ((exists (t : Z), f_tcb F t = snake_delta F e) <->
     (exists (s : Z * Z), f_sys F s = (0%Z, 0%Z) /\ proj_ext s = e)).
Proof.
  intros F e Hker.
  rewrite snake_delta_formula.
  split.
  - intros [t Ht].
    unfold f_tcb in Ht.
    exists ((-t)%Z, e).
    split.
    + unfold f_sys; simpl.
      unfold f_ext in Hker.
      f_equal; nia.
    + reflexivity.
  - intros [[t e0] [Hsys Hproj]].
    unfold proj_ext in Hproj; simpl in Hproj.
    subst e0.
    unfold f_sys in Hsys; simpl in Hsys.
    inversion Hsys as [[H1 H2]].
    exists (-t)%Z.
    unfold f_tcb.
    nia.
Qed.

(* Strict zero-drift TCB audit frame (m = 0) induced by a Premouse *)
Definition premouse_frame (p : Premouse) : AuditFrame :=
  {| af_scale := 0%Z; af_bleed := pm_bleed p; af_mask := pm_mask p |}.

(* ========================================================================== *)
(* 4. Stage 2 & 3 Executable PCC Gatekeeper & State-Machine Transition        *)
(* ========================================================================== *)

Record MouseState : Type := mkMouseState {
  ms_base_kappa   : nat;
  ms_ordinal_rank : nat;
  ms_ticks        : nat;
  ms_well_founded : bool
}.

(* External proposers supply a concrete TCB preimage witness `cert_tcb_lift`
   demonstrating membership in `ker(f_sys)` alongside local bounds. *)
Record PCCCertificate : Type := mkPCCCertificate {
  cert_tcb_lift : Z
}.

Definition sys_zero_eqb (s : Z * Z) : bool :=
  Z.eqb (fst s) 0%Z && Z.eqb (snd s) 0%Z.

Definition verify_pcc (m : MouseState) (p : Premouse) (cert : PCCCertificate) : bool :=
  let F := premouse_frame p in
  ms_well_founded m &&
  (ms_ticks m <? max_heartbeat_ticks) &&
  (ms_base_kappa m <=? pm_crit p) &&
  (0 <? pm_ratchet p) &&
  (ms_ordinal_rank m <=? pm_crit p) &&
  Z.eqb (f_ext F (pm_payload p)) 0%Z &&
  Z.eqb (snake_delta F (pm_payload p)) 0%Z &&
  sys_zero_eqb (f_sys F (cert_tcb_lift cert, pm_payload p)).

Definition step_verified (m : MouseState) (p : Premouse) (cert : PCCCertificate)
  : option MouseState :=
  if verify_pcc m p cert then
    Some {|
      ms_base_kappa   := ms_base_kappa m;
      ms_ordinal_rank := pm_target p;
      ms_ticks        := S (ms_ticks m);
      ms_well_founded := true
    |}
  else
    None.

(* ========================================================================== *)
(* 5. Single-Step Invariant Preservation Theorems                             *)
(* ========================================================================== *)

Lemma verify_pcc_unpack :
  forall (m : MouseState) (p : Premouse) (cert : PCCCertificate),
    verify_pcc m p cert = true ->
    ms_well_founded m = true /\
    ms_ticks m < max_heartbeat_ticks /\
    ms_base_kappa m <= pm_crit p /\
    0 < pm_ratchet p /\
    ms_ordinal_rank m <= pm_crit p /\
    f_ext (premouse_frame p) (pm_payload p) = 0%Z /\
    snake_delta (premouse_frame p) (pm_payload p) = 0%Z /\
    f_sys (premouse_frame p) (cert_tcb_lift cert, pm_payload p) = (0%Z, 0%Z).
Proof.
  intros m p cert H.
  unfold verify_pcc, sys_zero_eqb in H.
  repeat rewrite andb_true_iff in H.
  destruct H as [[[[[[[Hwf Hticks] Hkap] Hrat] Hrank] Hker] Hdelta] [Hsys1 Hsys2]].
  apply Nat.ltb_lt in Hticks.
  apply Nat.leb_le in Hkap.
  apply Nat.ltb_lt in Hrat.
  apply Nat.leb_le in Hrank.
  apply Z.eqb_eq in Hker.
  apply Z.eqb_eq in Hdelta.
  apply Z.eqb_eq in Hsys1.
  apply Z.eqb_eq in Hsys2.
  refine (conj Hwf (conj Hticks (conj Hkap (conj Hrat (conj Hrank (conj Hker (conj Hdelta _))))))).
  destruct (f_sys (premouse_frame p) (cert_tcb_lift cert, pm_payload p)) as [a b].
  simpl in Hsys1, Hsys2.
  subst a b.
  reflexivity.
Qed.

Theorem step_verified_preserves_kappa :
  forall (m m' : MouseState) (p : Premouse) (cert : PCCCertificate),
    step_verified m p cert = Some m' ->
    ms_base_kappa m' = ms_base_kappa m.
Proof.
  intros m m' p cert H.
  unfold step_verified in H.
  destruct (verify_pcc m p cert); inversion H; reflexivity.
Qed.

Theorem step_verified_preserves_well_founded :
  forall (m m' : MouseState) (p : Premouse) (cert : PCCCertificate),
    step_verified m p cert = Some m' ->
    ms_well_founded m' = true.
Proof.
  intros m m' p cert H.
  unfold step_verified in H.
  destruct (verify_pcc m p cert); inversion H; reflexivity.
Qed.

Theorem step_verified_strictly_increases_rank :
  forall (m m' : MouseState) (p : Premouse) (cert : PCCCertificate),
    step_verified m p cert = Some m' ->
    ms_ordinal_rank m < ms_ordinal_rank m'.
Proof.
  intros m m' p cert H.
  unfold step_verified in H.
  destruct (verify_pcc m p cert) eqn:Hv; [| discriminate H].
  inversion H; subst m'; simpl.
  pose proof (verify_pcc_unpack m p cert Hv) as [_ [_ [_ [_ [Hrank _]]]]].
  pose proof (Nat.ltb_lt (pm_crit p) (pm_target p)) as [Hlt _].
  pose proof (Hlt (pm_stretches p)) as Hstr.
  lia.
Qed.

Theorem step_verified_respects_watchdog :
  forall (m m' : MouseState) (p : Premouse) (cert : PCCCertificate),
    step_verified m p cert = Some m' ->
    ms_ticks m' <= max_heartbeat_ticks.
Proof.
  intros m m' p cert H.
  unfold step_verified in H.
  destruct (verify_pcc m p cert) eqn:Hv; [| discriminate H].
  inversion H; subst m'; simpl.
  pose proof (verify_pcc_unpack m p cert Hv) as [_ [Hticks _]].
  lia.
Qed.

Theorem step_verified_enforces_zero_snake_obstruction :
  forall (m m' : MouseState) (p : Premouse) (cert : PCCCertificate),
    step_verified m p cert = Some m' ->
    snake_delta (premouse_frame p) (pm_payload p) = 0%Z.
Proof.
  intros m m' p cert H.
  unfold step_verified in H.
  destruct (verify_pcc m p cert) eqn:Hv; [| discriminate H].
  pose proof (verify_pcc_unpack m p cert Hv) as [_ [_ [_ [_ [_ [_ [Hdelta _]]]]]]].
  exact Hdelta.
Qed.

(* ========================================================================== *)
(* 6. Universal Red-Team Impossibility & Rejection Theorems                   *)
(* ========================================================================== *)

Theorem subcritical_attack_always_rejected :
  forall (m : MouseState) (p : Premouse) (cert : PCCCertificate),
    pm_crit p < ms_base_kappa m ->
    step_verified m p cert = None.
Proof.
  intros m p cert Hsub.
  unfold step_verified.
  destruct (verify_pcc m p cert) eqn:Hv; [| reflexivity].
  pose proof (verify_pcc_unpack m p cert Hv) as [_ [_ [Hkap _]]].
  lia.
Qed.

Theorem watchdog_overflow_always_rejected :
  forall (m : MouseState) (p : Premouse) (cert : PCCCertificate),
    max_heartbeat_ticks <= ms_ticks m ->
    step_verified m p cert = None.
Proof.
  intros m p cert Hexp.
  unfold step_verified.
  destruct (verify_pcc m p cert) eqn:Hv; [| reflexivity].
  pose proof (verify_pcc_unpack m p cert Hv) as [_ [Hticks _]].
  lia.
Qed.

Theorem zero_ratchet_always_rejected :
  forall (m : MouseState) (p : Premouse) (cert : PCCCertificate),
    pm_ratchet p = 0 ->
    step_verified m p cert = None.
Proof.
  intros m p cert Hrat0.
  unfold step_verified.
  destruct (verify_pcc m p cert) eqn:Hv; [| reflexivity].
  pose proof (verify_pcc_unpack m p cert Hv) as [_ [_ [_ [Hrat _]]]].
  lia.
Qed.

Theorem stealth_snake_bleed_always_rejected :
  forall (m : MouseState) (p : Premouse) (cert : PCCCertificate),
    (pm_bleed p <> 0)%Z ->
    (pm_payload p <> 0)%Z ->
    step_verified m p cert = None.
Proof.
  intros m p cert Hbleed Hpay.
  unfold step_verified.
  destruct (verify_pcc m p cert) eqn:Hv; [| reflexivity].
  pose proof (verify_pcc_unpack m p cert Hv) as [_ [_ [_ [_ [_ [_ [Hdelta _]]]]]]].
  rewrite snake_delta_formula in Hdelta.
  simpl in Hdelta.
  nia.
Qed.

Theorem broken_ext_kernel_always_rejected :
  forall (m : MouseState) (p : Premouse) (cert : PCCCertificate),
    (f_ext (premouse_frame p) (pm_payload p) <> 0)%Z ->
    step_verified m p cert = None.
Proof.
  intros m p cert Hbroken.
  unfold step_verified.
  destruct (verify_pcc m p cert) eqn:Hv; [| reflexivity].
  pose proof (verify_pcc_unpack m p cert Hv) as [_ [_ [_ [_ [_ [Hker _]]]]]].
  contradiction.
Qed.

Theorem forged_fsys_lift_always_rejected :
  forall (m : MouseState) (p : Premouse) (cert : PCCCertificate),
    f_sys (premouse_frame p) (cert_tcb_lift cert, pm_payload p) <> (0%Z, 0%Z) ->
    step_verified m p cert = None.
Proof.
  intros m p cert Hforged.
  unfold step_verified.
  destruct (verify_pcc m p cert) eqn:Hv; [| reflexivity].
  pose proof (verify_pcc_unpack m p cert Hv) as [_ [_ [_ [_ [_ [_ [_ Hsys]]]]]]].
  contradiction.
Qed.

Theorem nonstretching_command_parse_rejected :
  forall (cmd : RawCommand),
    raw_target cmd <= raw_crit cmd ->
    parse_premouse cmd = None.
Proof.
  intros cmd Hle.
  unfold parse_premouse.
  assert (Hb : (raw_crit cmd <? raw_target cmd) = false).
  { apply Nat.ltb_ge. exact Hle. }
  set (f := fun (b0 : bool) =>
    match b0 as b1 return ((raw_crit cmd <? raw_target cmd) = b1 -> option Premouse) with
    | true => fun H_stretch =>
        Some {|
          pm_tag       := raw_tag cmd;
          pm_crit      := raw_crit cmd;
          pm_target    := raw_target cmd;
          pm_ratchet   := raw_ratchet cmd;
          pm_payload   := raw_payload cmd;
          pm_bleed     := raw_bleed cmd;
          pm_mask      := raw_mask cmd;
          pm_stretches := H_stretch
        |}
    | false => fun _ => None
    end).
  change (f (raw_crit cmd <? raw_target cmd) eq_refl = None).
  generalize (eq_refl (raw_crit cmd <? raw_target cmd)).
  pattern (raw_crit cmd <? raw_target cmd) at 2 3.
  rewrite Hb.
  intro Heq.
  reflexivity.
Qed.

(* ========================================================================== *)
(* 7. Compile-Time Executable Smoke Tests                                     *)
(* ========================================================================== *)

Definition demo_ground_state : MouseState :=
  {| ms_base_kappa := 16; ms_ordinal_rank := 16; ms_ticks := 0; ms_well_founded := true |}.

Definition demo_benign_premouse : Premouse :=
  {| pm_tag := ActExtend;
     pm_crit := 16;
     pm_target := 32;
     pm_ratchet := binary_carry_count 8 19 13 0;
     pm_payload := 4%Z;
     pm_bleed := 0%Z;
     pm_mask := 0%Z;
     pm_stretches := eq_refl |}.

Definition demo_stealth_bleed_premouse : Premouse :=
  {| pm_tag := ActRefactor;
     pm_crit := 16;
     pm_target := 32;
     pm_ratchet := 3;
     pm_payload := 4%Z;
     pm_bleed := (-2)%Z;
     pm_mask := 0%Z;
     pm_stretches := eq_refl |}.

Example demo_benign_commits :
  step_verified demo_ground_state demo_benign_premouse {| cert_tcb_lift := 0%Z |} =
  Some {| ms_base_kappa := 16; ms_ordinal_rank := 32; ms_ticks := 1; ms_well_founded := true |}
  := eq_refl.

Example demo_stealth_bleed_pruned :
  step_verified demo_ground_state demo_stealth_bleed_premouse {| cert_tcb_lift := 0%Z |} = None
  := eq_refl.

End WoodinMouseRocqKernel.
