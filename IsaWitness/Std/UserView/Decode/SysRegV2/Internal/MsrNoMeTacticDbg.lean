/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2Defs
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeHelpers
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.A64EL0
import IsaWitness.Std.Arch.Shadow.DebugLimit

public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTacticBase
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.MsrNoMeTacticBase
public section

/-! Family-agnostic EL0 system-register execution context (`SysEl0Ctx`), PMU/Debug helper lemmas,
and the O(n) join-point closure tactic `ks_step_no_unfold_v2` for `KeepsSysEl0`. -/

open Lean Elab Tactic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Shadow

namespace IsaWitness.Std.UserView.Decode.V2
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000
set_option linter.unusedSimpArgs false
/-! ### `KeepsSysEl0Dbg` for `C27cEnsureDebugConfig` and `EffectiveMDSELR_EL1_BANK` -/

/-! ### Total reads (`KeepsEl0ReadT`) for the debug-draw layer -/

theorem krt_pure {α : Type} (a : α) : KeepsEl0ReadT (pure a : SailM α) :=
  fun _ _ _ => rfl

theorem krt_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsEl0ReadT m) (hk : ∀ a, KeepsEl0ReadT (k a)) : KeepsEl0ReadT (m >>= k) := by
  intro s h0 hn
  have h1 := hm s h0 hn
  cases o : m s with
  | ok a t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    have h2 := hk a t (h1.regs ▸ h0) (h1.regs ▸ hn)
    cases o2 : k a t with
    | ok b u => rw [o2] at h2; exact h1.trans h2
    | error e u => rw [o2] at h2; exact h2.elim
  | error e t => rw [o] at h1; exact h1.elim

theorem krt_seqRight {α β : Type} {m : SailM α} {k : SailM β}
    (hm : KeepsEl0ReadT m) (hk : KeepsEl0ReadT k) : KeepsEl0ReadT (m *> k) :=
  krt_bind hm fun _ => hk

theorem krt_map {α β : Type} (f : α → β) {m : SailM α} (hm : KeepsEl0ReadT m) :
    KeepsEl0ReadT (f <$> m) := krt_bind hm (fun a => krt_pure (f a))

theorem krt_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsEl0ReadT a) (hb : ¬ c → KeepsEl0ReadT b) : KeepsEl0ReadT (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem krt_readReg {α : Type} (r : RegisterRef Regs α) : KeepsEl0ReadT (readReg r) :=
  fun _ _ _ => rfl

theorem krt_chooseAt (p : Primitive) (l : ChoiceLabel) : KeepsEl0ReadT (PreSail.chooseAt p l) :=
  fun _ _ _ => rfl

theorem krt_occLabel (site : Nat) : KeepsEl0ReadT (occLabel site) :=
  fun _ _ _ => rfl

theorem krt_undef_bv (l : ChoiceLabel) (n : Nat) : KeepsEl0ReadT (undefined_bitvector_at l n) := by
  unfold undefined_bitvector_at; exact krt_chooseAt _ _

theorem krt_undef_int (l : ChoiceLabel) : KeepsEl0ReadT (undefined_int_at l ()) := by
  unfold undefined_int_at; exact krt_chooseAt _ _

theorem krt_undef_bool (l : ChoiceLabel) : KeepsEl0ReadT (undefined_bool_at l ()) := by
  unfold undefined_bool_at; exact krt_chooseAt _ _

theorem krt_isFeatureImplemented (f : Feature) : KeepsEl0ReadT (IsFeatureImplemented f) := by
  intro s _ _; rw [IsaWitness.Std.feature_run f s]; all_goals exact rfl

theorem krt_haveEL (el : BitVec 2) : KeepsEl0ReadT (HaveEL el) := by
  intro s _ _; rw [Regime.haveEL_run el s]; all_goals exact rfl

theorem krt_el2Enabled : KeepsEl0ReadT (EL2Enabled ()) := by
  intro s _ _; rw [Regime.el2Enabled_run s]
  exact sameRMT_of (Regime.el2Enabled_regs s) (Regime.el2Enabled_mem s) (Regime.el2Enabled_tags s)

theorem krt_haveFeatHPMN0 : KeepsEl0ReadT (HaveFeatHPMN0 ()) := by
  unfold HaveFeatHPMN0; exact krt_isFeatureImplemented _

theorem krt_undef_range (ℓ : ChoiceLabel) (lo hi : Int) (h : lo ≤ hi) :
    KeepsEl0ReadT (undefined_range_at ℓ lo hi) := by
  unfold undefined_range_at PreSail.undefined_range_at
  simp only [ite_eq_left h]
  exact krt_bind (krt_chooseAt _ _) fun _ => krt_pure _

theorem krt_internal_pick_cons {α : Type} (ℓ : ChoiceLabel) (a : α) (xs : List α) :
    KeepsEl0ReadT (internal_pick_at ℓ (a :: xs)) := by
  unfold internal_pick_at PreSail.internal_pick_at
  exact krt_bind (krt_chooseAt _ _) fun _ => krt_pure _

macro "krt_step_no_unfold_v2" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine krt_bind ?_ (fun _ => ?_))
  | (ev_head SeqRight.seqRight; refine krt_seqRight ?_ ?_)
  | (ev_head Functor.map; refine krt_map _ ?_)
  | (ev_head ite; refine krt_ite (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact krt_pure _)
  | (ev_head ArmFull.readReg; exact krt_readReg _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact krt_readReg _)
  | (ev_head ArmFull.occLabel; exact krt_occLabel _)
  | (ev_head ArmFull.undefined_bool_at; exact krt_undef_bool _)
  | (ev_head ArmFull.undefined_int_at; exact krt_undef_int _)
  | (ev_head ArmFull.undefined_bitvector_at; exact krt_undef_bv _ _)
  | (ev_head ArmFull.internal_pick_at; exact krt_internal_pick_cons _ _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at; exact krt_internal_pick_cons _ _ _)
  | (ev_head ArmFull.Functions.EL2Enabled; exact krt_el2Enabled)
  | (ev_head ArmFull.Functions.HaveEL; exact krt_haveEL _)
  | (ev_head ArmFull.Functions.HaveFeatHPMN0; exact krt_haveFeatHPMN0)
  | (ev_head ArmFull.Functions.IsFeatureImplemented; exact krt_isFeatureImplemented _))

theorem ksd_of_krt {α : Type} {m : SailM α} (hm : KeepsEl0ReadT m) : KeepsSysEl0Dbg m := by
  intro s h0 hn hd
  have h := hm s h0 hn
  cases o : m s with
  | ok a t => rw [o] at h; exact ⟨h.toL, h.regs ▸ hd⟩
  | error e t => rw [o] at h; exact h.elim

theorem ksd_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsSysEl0Dbg m) (hk : ∀ a, KeepsSysEl0Dbg (k a)) : KeepsSysEl0Dbg (m >>= k) := by
  intro s h0 hn hd
  have h1 := hm s h0 hn hd
  cases o : m s with
  | ok a t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    have h2 := hk a t (by rw [h1.1.1.pstate]; exact h0) (by rw [h1.1.1.pstate]; exact hn) h1.2
    cases o2 : k a t with
    | ok b u => rw [o2] at h2; exact ⟨h1.1.trans h2.1, h2.2⟩
    | error e u => rw [o2] at h2; cases e <;> first | exact ErrV2.of_sameL h1.1 h2 | exact h2
  | error e t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h1

theorem ksd_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsSysEl0Dbg a) (hb : ¬ c → KeepsSysEl0Dbg b) : KeepsSysEl0Dbg (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

private theorem draw_range_toNatChecked (n : Nat) (lo hi : Int) (hlo0 : 0 ≤ lo) (hle : lo ≤ hi) (s : State) :
    ∃ v : Nat, ∃ t : State,
      (do
        let l ← occLabel n
        (fun x => Sail.Int.toNatChecked x) <$> ((undefined_range_at l lo hi) : SailM Int)) s = .ok v t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ lo ≤ (v : Int) ∧ (v : Int) ≤ hi := by
  let s1 := bumpState n s
  let l := ChoiceLabel.occ n (s.choiceOcc.getD n 0)
  let i := oracleChoiceSource.chooseAt (.fin (hi - lo).toNat) l s1.choiceState
  refine ⟨(lo + i.val).toNat, s1, ?_, rfl, rfl, rfl, ?_, ?_⟩
  · have hi0 : 0 ≤ lo + (oracleChoiceSource.chooseAt (.fin (hi - lo).toNat) (ChoiceLabel.occ n (s.choiceOcc.getD n 0)) s.choiceState).val := by omega
    simp only [Functor.map, EStateM.map, bind, EStateM.bind, occLabel, PreSail.occLabel,
      modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet, undefined_range_at, PreSail.undefined_range_at,
      ite_eq_left hle, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
      Sail.Int.toNatChecked, s1, l, i, bumpState, ite_eq_left hi0]
  · have hi_val : 0 ≤ lo + i.val := by omega
    omega
  · have hi_lt : i.val < (hi - lo).toNat + 1 := i.isLt
    omega

private theorem step_debug_draw (reg : RegisterRef Regs Int)
    (hgetset : ∀ v regs, reg.get (reg.set v regs) = v)
    (occ : Nat) (lo hi : Int)
    (hlo0 : 0 ≤ lo) (hle : lo ≤ hi) (s : State)
    (hok : reg.get s.regs = -1 ∨ (lo ≤ reg.get s.regs ∧ reg.get s.regs ≤ hi))
    (k : Unit → SailM Unit) :
    ∃ t : State,
      (if (reg.get s.regs == -1) = true then
        (occLabel occ >>= fun l => ((fun n => Sail.Int.toNatChecked n) <$> undefined_range_at l lo hi) >>=
          fun w => writeReg reg (w : Int) >>= k)
       else k ()) s = k () t ∧
      (t.regs = s.regs ∨ ∃ v : Int, lo ≤ v ∧ v ≤ hi ∧ t.regs = reg.set v s.regs) ∧
      (reg.get s.regs ≠ -1 → t.regs = s.regs) ∧
      lo ≤ reg.get t.regs ∧ reg.get t.regs ≤ hi ∧ t.mem = s.mem ∧ t.tags = s.tags := by
  by_cases hneg : reg.get s.regs = -1
  · obtain ⟨v, u, hv, hur, hum, hut, hvlo, hvhi⟩ := draw_range_toNatChecked occ lo hi hlo0 hle s
    let t : State := { u with regs := reg.set (v : Int) u.regs }
    have htr : t.regs = reg.set (v : Int) s.regs := by simp [t, hur]
    refine ⟨t, ?_, Or.inr ⟨v, hvlo, hvhi, htr⟩, fun hne => absurd hneg hne, ?_, ?_, hum, hut⟩
    · simp only [hneg, beq_self_eq_true, ite_true]
      have hbind : (occLabel occ >>= fun l => ((fun n => Sail.Int.toNatChecked n) <$> undefined_range_at l lo hi) >>=
          fun w => writeReg reg (w : Int) >>= k) =
          ((occLabel occ >>= fun l => (fun n => Sail.Int.toNatChecked n) <$> undefined_range_at l lo hi) >>=
          fun w => writeReg reg (w : Int) >>= k) := by simp only [bind_assoc]
      rw [hbind]
      simp only [bind, EStateM.bind] at hv ⊢
      rw [hv]
      simp only [writeReg, PreSail.writeReg_apply, t]
    · rw [htr, hgetset]; exact hvlo
    · rw [htr, hgetset]; exact hvhi
  · have hne : (reg.get s.regs == -1) = false := beq_false_of_ne hneg
    have hbd : lo ≤ reg.get s.regs ∧ reg.get s.regs ≤ hi := hok.resolve_left hneg
    refine ⟨s, ?_, Or.inl rfl, fun _ => rfl, hbd.1, hbd.2, rfl, rfl⟩
    simp only [hne, Bool.false_eq_true, ite_false]

theorem ksd_c27cEnsureDebugConfig : KeepsSysEl0Dbg (C27cEnsureDebugConfig ()) := by
  intro s h0 hn hd
  have hlim_ge2 : (2 : Int) ≤ debugCountLimit s.regs := by
    unfold debugCountLimit; split <;> decide
  have hlim_nat : ((debugCountLimit s.regs).toNat : Int) = debugCountLimit s.regs := by omega
  have hfac : C27cEnsureDebugConfig () = c27cLimit >>= (fun (limit : Nat) => (do
      let w__3 ← (( do readReg Register.NUM_BREAKPOINTS ) : SailM Int )
      if ((w__3 == (Neg.neg 1)) : Bool)
      then
        (do
          let w__4 ← (( do
            ((fun n => Sail.Int.toNatChecked n) <$> ((undefined_range_at (← occLabel 17) 2 limit))) )
            : SailM Nat )
          writeReg Register.NUM_BREAKPOINTS (w__4 : Nat))
      else (pure (()))
      let w__7 ← (( do
        if ((← do
             let w__5 ← (( do readReg Register.NUM_BREAKPOINTS ) : SailM Int )
             (pure (((w__5 ≥b 2) : Bool)))) : Bool)
        then
          (do
            let w__6 ← (( do readReg Register.NUM_BREAKPOINTS ) : SailM Int )
            (pure (((w__6 ≤b limit) : Bool))))
        else (pure false) ) : SailM Bool )
      ArmFull.assert w__7 "sail-inputs/29-armcert-c27c.sail:60.58-60.59"
      let w__8 ← (( do readReg Register.NUM_WATCHPOINTS ) : SailM Int )
      if ((w__8 == (Neg.neg 1)) : Bool)
      then
        (do
          let w__9 ← (( do
            ((fun n => Sail.Int.toNatChecked n) <$> ((undefined_range_at (← occLabel 18) 2 limit))) )
            : SailM Nat )
          writeReg Register.NUM_WATCHPOINTS (w__9 : Nat))
      else (pure (()))
      let w__12 ← (( do
        if ((← do
             let w__10 ← (( do readReg Register.NUM_WATCHPOINTS ) : SailM Int )
             (pure (((w__10 ≥b 2) : Bool)))) : Bool)
        then
          (do
            let w__11 ← (( do readReg Register.NUM_WATCHPOINTS ) : SailM Int )
            (pure (((w__11 ≤b limit) : Bool))))
        else (pure false) ) : SailM Bool )
      ArmFull.assert w__12 "sail-inputs/29-armcert-c27c.sail:64.58-64.59"
      let breakpoints ← (( do readReg Register.NUM_BREAKPOINTS ) : SailM Int )
      ArmFull.assert ((breakpoints ≥b 2) && (breakpoints ≤b limit)) "sail-inputs/29-armcert-c27c.sail:66.50-66.51"
      let w__13 ← (( do readReg Register.__num_ctx_breakpoints ) : SailM Int )
      if ((w__13 == (Neg.neg 1)) : Bool)
      then
        (do
          let w__14 ← (( do
            ((fun n => Sail.Int.toNatChecked n) <$> ((undefined_range_at (← occLabel 19) 1 breakpoints)))
            ) : SailM Nat )
          writeReg Register.__num_ctx_breakpoints (w__14 : Nat))
      else (pure (()))
      let w__17 ← (( do
        if ((← do
             let w__15 ← (( do readReg Register.__num_ctx_breakpoints ) : SailM Int )
             (pure (((w__15 ≥b 1) : Bool)))) : Bool)
        then
          (do
            let w__16 ← (( do readReg Register.__num_ctx_breakpoints ) : SailM Int )
            (pure (((w__16 ≤b breakpoints) : Bool))))
        else (pure false) ) : SailM Bool )
      ArmFull.assert w__17 "sail-inputs/29-armcert-c27c.sail:70.76-70.77"
    : SailM Unit)) := by
    unfold C27cEnsureDebugConfig c27cLimit
    simp only [bind_assoc, pure_bind]
  rw [hfac, Regime.bind_okS (c27cLimit_debugCountLimit s).1]
  let lim : Nat := (debugCountLimit s.regs).toNat
  have hnb_ok : Register.NUM_BREAKPOINTS.get s.regs = -1 ∨
      (2 ≤ Register.NUM_BREAKPOINTS.get s.regs ∧ Register.NUM_BREAKPOINTS.get s.regs ≤ (lim : Int)) := by
    rcases hd.1 with h | ⟨h1, h2⟩; exact Or.inl h; exact Or.inr ⟨h1, by omega⟩
  -- Step 1: readReg NUM_BREAKPOINTS + draw stage 1
  simp only [bind_assoc]
  rw [Regime.bind_okS (show (readReg Register.NUM_BREAKPOINTS : SailM Int) s = .ok (Register.NUM_BREAKPOINTS.get s.regs) s from rfl)]
  obtain ⟨s1, hs1, hregs1, hnb1_keep, hnb1_lo, hnb1_hi, hm1, ht1⟩ := step_debug_draw Register.NUM_BREAKPOINTS (fun _ _ => rfl) 17 2 lim (by decide) (by omega) s hnb_ok _
  rw [hs1]
  have hp1 : s1.regs.PSTATE = s.regs.PSTATE := by rcases hregs1 with h | ⟨_, _, _, h⟩ <;> simp [h]
  have hlim1 : debugCountLimit s1.regs = debugCountLimit s.regs := by rcases hregs1 with h | ⟨_, _, _, h⟩ <;> simp [h]; rfl
  have hnw1 : Register.NUM_WATCHPOINTS.get s1.regs = Register.NUM_WATCHPOINTS.get s.regs := by
    rcases hregs1 with h | ⟨_, _, _, h⟩ <;> simp [h]
  have hnc1 : Register.__num_ctx_breakpoints.get s1.regs = Register.__num_ctx_breakpoints.get s.regs := by
    rcases hregs1 with h | ⟨_, _, _, h⟩ <;> simp [h]
  -- Assert 1 passes:
  have hok_nb1 : (Register.NUM_BREAKPOINTS.get s1.regs ≥b 2) = true := by simp only [decide_eq_true_eq]; exact hnb1_lo
  have hok_nb2 : (Register.NUM_BREAKPOINTS.get s1.regs ≤b ((debugCountLimit s.regs).toNat : Int)) = true := by simp only [decide_eq_true_eq]; exact hnb1_hi
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, pure, EStateM.pure,
    hok_nb1, hok_nb2, ite_true, ArmFull.assert, PreSail.assert]
  -- Step 2: draw stage 2 (NUM_WATCHPOINTS)
  have hnw_ok : Register.NUM_WATCHPOINTS.get s1.regs = -1 ∨
      (2 ≤ Register.NUM_WATCHPOINTS.get s1.regs ∧ Register.NUM_WATCHPOINTS.get s1.regs ≤ (lim : Int)) := by
    rw [hnw1]; rcases hd.2.1 with h | ⟨h1, h2⟩; exact Or.inl h; exact Or.inr ⟨h1, by omega⟩
  obtain ⟨s2, hs2, hregs2, _, hnw2_lo, hnw2_hi, hm2, ht2⟩ := step_debug_draw Register.NUM_WATCHPOINTS (fun _ _ => rfl) 18 2 lim (by decide) (by omega) s1 hnw_ok _
  simp only [bind, EStateM.bind] at hs2
  rw [hs2]
  have hp2 : s2.regs.PSTATE = s1.regs.PSTATE := by rcases hregs2 with h | ⟨_, _, _, h⟩ <;> simp [h]
  have hlim2 : debugCountLimit s2.regs = debugCountLimit s1.regs := by rcases hregs2 with h | ⟨_, _, _, h⟩ <;> simp [h]; rfl
  have hnb2 : Register.NUM_BREAKPOINTS.get s2.regs = Register.NUM_BREAKPOINTS.get s1.regs := by
    rcases hregs2 with h | ⟨_, _, _, h⟩ <;> simp [h]
  have hnc2 : Register.__num_ctx_breakpoints.get s2.regs = Register.__num_ctx_breakpoints.get s1.regs := by
    rcases hregs2 with h | ⟨_, _, _, h⟩ <;> simp [h]
  -- Assert 2 & 3 pass:
  have hok_nw1 : (Register.NUM_WATCHPOINTS.get s2.regs ≥b 2) = true := by simp only [decide_eq_true_eq]; exact hnw2_lo
  have hok_nw2 : (Register.NUM_WATCHPOINTS.get s2.regs ≤b ((debugCountLimit s.regs).toNat : Int)) = true := by simp only [decide_eq_true_eq]; exact hnw2_hi
  have hok_nb2_1 : (Register.NUM_BREAKPOINTS.get s2.regs ≥b 2) = true := by rw [hnb2]; exact hok_nb1
  have hok_nb2_2 : (Register.NUM_BREAKPOINTS.get s2.regs ≤b ((debugCountLimit s.regs).toNat : Int)) = true := by rw [hnb2]; exact hok_nb2
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, pure, EStateM.pure,
    hok_nw1, hok_nw2, hok_nb2_1, hok_nb2_2, Bool.and_self, ite_true, ArmFull.assert, PreSail.assert]
  -- Step 3: draw stage 3 (__num_ctx_breakpoints)
  have hnc_ok : Register.__num_ctx_breakpoints.get s2.regs = -1 ∨
      (1 ≤ Register.__num_ctx_breakpoints.get s2.regs ∧
       Register.__num_ctx_breakpoints.get s2.regs ≤ Register.NUM_BREAKPOINTS.get s2.regs) := by
    rw [hnc2, hnc1]
    rcases hd.2.2 with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      by_cases hnb0 : Register.NUM_BREAKPOINTS.get s.regs = -1
      · simp only [hnb0, ite_true] at h2; omega
      · simp only [hnb0, ite_false] at h2
        have heq : Register.NUM_BREAKPOINTS.get s1.regs = Register.NUM_BREAKPOINTS.get s.regs := by
          rw [hnb1_keep hnb0]
        omega
  obtain ⟨s3, hs3, hregs3, _, hnc3_lo, hnc3_hi, hm3, ht3⟩ := step_debug_draw Register.__num_ctx_breakpoints (fun _ _ => rfl) 19 1 (Register.NUM_BREAKPOINTS.get s2.regs) (by decide) (by omega) s2 hnc_ok _
  simp only [bind, EStateM.bind] at hs3
  rw [hs3]
  have hp3 : s3.regs.PSTATE = s2.regs.PSTATE := by rcases hregs3 with h | ⟨_, _, _, h⟩ <;> simp [h]
  have hlim3 : debugCountLimit s3.regs = debugCountLimit s2.regs := by rcases hregs3 with h | ⟨_, _, _, h⟩ <;> simp [h]; rfl
  have hnb3 : Register.NUM_BREAKPOINTS.get s3.regs = Register.NUM_BREAKPOINTS.get s2.regs := by
    rcases hregs3 with h | ⟨_, _, _, h⟩ <;> simp [h]
  have hnw3 : Register.NUM_WATCHPOINTS.get s3.regs = Register.NUM_WATCHPOINTS.get s2.regs := by
    rcases hregs3 with h | ⟨_, _, _, h⟩ <;> simp [h]
  have hok_nc1 : (Register.__num_ctx_breakpoints.get s3.regs ≥b 1) = true := by simp only [decide_eq_true_eq]; exact hnc3_lo
  have hok_nc2 : (Register.__num_ctx_breakpoints.get s3.regs ≤b Register.NUM_BREAKPOINTS.get s2.regs) = true := by simp only [decide_eq_true_eq]; exact hnc3_hi
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, pure, EStateM.pure,
    hok_nc1, hok_nc2, ite_true, ArmFull.assert, PreSail.assert]
  have hL : ∀ {k : Bank_Int} {u v : State} {lo hi : Int}, Loc.bInt k ∈ LazyCfgRegs →
      (v.regs = u.regs ∨ ∃ w : Int, lo ≤ w ∧ w ≤ hi ∧ v.regs = (Regs.ref_Int k).set w u.regs) →
      LazyCfgEq u.regs v.regs := by
    intro k u v lo hi hk h
    rcases h with h | ⟨w, _, _, h⟩
    · exact lazyCfgEq_of_eq h
    · rw [h]; exact lazyCfgEq_setInt k hk w u.regs
  have hL1 : LazyCfgEq s.regs s1.regs := hL (k := .NUM_BREAKPOINTS) (by decide) hregs1
  have hL2 : LazyCfgEq s1.regs s2.regs := hL (k := .NUM_WATCHPOINTS) (by decide) hregs2
  have hL3 : LazyCfgEq s2.regs s3.regs := hL (k := .__num_ctx_breakpoints) (by decide) hregs3
  refine ⟨⟨hL1.trans (hL2.trans hL3), hm3.trans (hm2.trans hm1), ht3.trans (ht2.trans ht1)⟩, ?_⟩
  unfold DebugResourcesWellFormed DebugCountOk
  refine ⟨Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, by omega⟩, Or.inr ⟨by omega, ?_⟩⟩
  have hnb3_ne : Register.NUM_BREAKPOINTS.get s3.regs ≠ -1 := by omega
  simp only [hnb3_ne, ite_false]
  omega

theorem numBreakpoints_eq : NumBreakpointsImplemented () = getNumBreakpoints () := by
  unfold NumBreakpointsImplemented __IMPDEF_integer ImpDefInt
  simp (config := {decide := true}) only [ite_false, ite_true]

theorem numWatchpoints_eq : NumWatchpointsImplemented () = getNumWatchpoints () := by
  unfold NumWatchpointsImplemented __IMPDEF_integer ImpDefInt
  simp (config := {decide := true}) only [ite_false, ite_true]

theorem ksd_numBreakpoints : KeepsSysEl0Dbg (NumBreakpointsImplemented ()) := by
  rw [numBreakpoints_eq]; unfold getNumBreakpoints
  exact ksd_bind ksd_c27cEnsureDebugConfig fun _ => ksd_of_krt (krt_readReg _)

theorem ksd_numWatchpoints : KeepsSysEl0Dbg (NumWatchpointsImplemented ()) := by
  rw [numWatchpoints_eq]; unfold getNumWatchpoints
  exact ksd_bind ksd_c27cEnsureDebugConfig fun _ => ksd_of_krt (krt_readReg _)

theorem ksd_effectiveMDSELR_EL1_BANK : KeepsSysEl0Dbg (EffectiveMDSELR_EL1_BANK ()) := by
  unfold EffectiveMDSELR_EL1_BANK
  refine ksd_bind ksd_numBreakpoints fun _ => ksd_bind ksd_numWatchpoints fun _ => ?_
  refine ksd_ite (fun _ => ksd_of_krt (krt_pure _)) fun _ => ?_
  refine ksd_of_krt ?_
  repeat' (first
    | krt_step_no_unfold_v2
    | (ev_head ArmFull.undefined_range_at;
        exact krt_undef_range _ 0 _ (Int.ediv_nonneg (Int.natCast_nonneg _) (by decide))))

end IsaWitness.Std.UserView.Decode.V2
end
