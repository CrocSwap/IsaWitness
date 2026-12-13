/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.El0User
public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Run
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Feat
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.El0User
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.A64EL0
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Complete EL0 no-model-error / no-SEE / no-SError
    (`KeepsEl0Read` / `KeepsEl0User` / `KeepsEl0Sys`)
lemmas and O(n) join-point tactics for every helper reachable at EL0 across all 667
`AArch64_AutoGen_SysRegWrite` handlers. -/

open Lean Elab Tactic
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

/-! ### Extra combinators (`IntRange`, `ite_true/false`, `readPstate`, `SailME`) -/

theorem ku_bind_readPstate {α : Type} {k : ProcState → SailM α}
    (hk : ∀ p : ProcState, p.EL = 0#2 → p.nRW = 0#1 → KeepsEl0User (k p)) :
    KeepsEl0User (readReg Register.PSTATE >>= k) := by
  intro s h0 hn
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, Std.pstate_get]
  exact hk s.regs.PSTATE h0 hn s h0 hn

theorem ks_ite_true {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (hc : c) (ha : KeepsEl0Sys a) : KeepsEl0Sys (if c then a else b) := by
  simpa only [ite_eq_left hc] using ha

theorem ks_ite_false {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (hc : ¬ c) (hb : KeepsEl0Sys b) : KeepsEl0Sys (if c then a else b) := by
  simpa only [ite_eq_right hc] using hb

theorem ku_ite_true {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (hc : c) (ha : KeepsEl0User a) : KeepsEl0User (if c then a else b) := by
  simpa only [ite_eq_left hc] using ha

theorem ku_ite_false {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (hc : ¬ c) (hb : KeepsEl0User b) : KeepsEl0User (if c then a else b) := by
  simpa only [ite_eq_right hc] using hb

theorem ku_intLoop {β : Type} (range : IntRange)
    (body : (i : Int) → i ∈ range → β → SailM (ForInStep β))
    (hb : ∀ i h v, KeepsEl0User (body i h v))
    (v : β) (idx : Int) (al : (idx - range.start) % range.step = 0) :
    KeepsEl0User (IntRange.forIn'.loop range body v idx al) := by
  induction v, idx, al using IntRange.forIn'.loop.induct range with
  | case1 v idx al mem ih =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_left mem]
    exact ku_bind (hb idx mem v) fun r => by
      cases r with
      | done _ => exact ku_pure _
      | yield _ => exact ih _
  | case2 v idx al out =>
    rw [IntRange.forIn'.loop.eq_1]
    simp only [dite_eq_right out]
    exact ku_pure _

theorem ku_intForIn {β : Type} (range : IntRange) (init : β)
    (body : Int → β → SailM (ForInStep β)) (hb : ∀ i v, KeepsEl0User (body i v)) :
    KeepsEl0User (forIn range init body) :=
  ku_intLoop range (fun i _ v => body i v) (fun i _ v => hb i v) init range.start (by simp)

theorem ku_map {α β : Type} (f : α → β) {m : SailM α} (hm : KeepsEl0User m) :
    KeepsEl0User (f <$> m) := ku_bind hm (fun a => ku_pure (f a))

theorem ks_map_read {α β : Type} (f : α → β) {m : SailM α} (hm : KeepsEl0Read m) :
    KeepsEl0Sys (f <$> m) := kr_to_ks (kr_map f hm)

theorem kr_undef_bv (l : ChoiceLabel) (n : Nat) : KeepsEl0Read (undefined_bitvector_at l n) := by
  unfold undefined_bitvector_at; exact kr_chooseAt _ _

theorem kr_undef_int (l : ChoiceLabel) : KeepsEl0Read (undefined_int_at l ()) := by
  unfold undefined_int_at; exact kr_chooseAt _ _

theorem kr_undef_bool (l : ChoiceLabel) : KeepsEl0Read (undefined_bool_at l ()) := by
  unfold undefined_bool_at; exact kr_chooseAt _ _

/-! ### `KeepsEl0Read` for all read-only MSR helpers -/

theorem kr_isFeatureImplemented (f : Feature) : KeepsEl0Read (IsFeatureImplemented f) := by
  intro s _ _; rw [IsaWitness.Std.feature_run f s]

theorem kr_haveEL (el : BitVec 2) : KeepsEl0Read (HaveEL el) := by
  intro s _ _; rw [Regime.haveEL_run el s]

theorem kr_haveAArch32EL (el : BitVec 2) : KeepsEl0Read (HaveAArch32EL el) := by
  intro s _ _; rw [Regime.haveAArch32EL_run el s]

theorem kr_edscr_read : KeepsEl0Read (EDSCR_read ()) := by
  intro s _ _; rw [Exception.edscr_read_run s]

theorem kr_halted : KeepsEl0Read (Halted ()) := by
  intro s _ _; rw [Exception.halted_run s]

theorem kr_isSecureBelowEL3 : KeepsEl0Read (IsSecureBelowEL3 ()) := by
  intro s _ _; rw [Regime.isSecureBelowEL3_run s]; exact Regime.isSecureBelowEL3_regs s

theorem kr_elUsingAArch32_EL3 : KeepsEl0Read (ELUsingAArch32 EL3) := by
  intro s _ _; rw [Regime.elUsing_run EL3 s Regime.el3_ne]; exact Regime.elUsing_regs EL3 s

theorem kr_isSecureEL2Enabled : KeepsEl0Read (IsSecureEL2Enabled ()) := by
  intro s _ _; rw [Regime.isSecureEL2Enabled_run s]; exact Regime.isSecureEL2Enabled_regs s

theorem kr_el2Enabled : KeepsEl0Read (EL2Enabled ()) := by
  intro s _ _; rw [Regime.el2Enabled_run s]; exact Regime.el2Enabled_regs s

theorem kr_haveRME : KeepsEl0Read (HaveRME ()) := by
  unfold HaveRME; exact kr_isFeatureImplemented _

theorem kr_haveFeatHPMN0 : KeepsEl0Read (HaveFeatHPMN0 ()) := by
  unfold HaveFeatHPMN0; exact kr_isFeatureImplemented _

theorem kr_highestEL : KeepsEl0Read (HighestEL ()) := by
  intro s _ _
  have hrun : ∃ v, HighestEL () s = .ok v s := by
    unfold HighestEL
    rw [Regime.bind_okS (Regime.haveEL_run EL3 s)]
    cases haveEL s.regs EL3 with
    | true => exact ⟨EL3, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [Regime.bind_okS (Regime.haveEL_run EL2 s)]
      exact ⟨_, rfl⟩
  obtain ⟨v, hv⟩ := hrun; rw [hv]

theorem kr_isHighestEL (el : BitVec 2) : KeepsEl0Read (IsHighestEL el) := by
  unfold IsHighestEL; exact kr_bind kr_highestEL fun _ => kr_pure _

private theorem bind_ok_sailME {ε α β : Type} {x : SailME ε α} {k : α → SailME ε β}
    {s s' : State} {a : α} (hx : (x : SailM (Except (Error exception ⊕ ε) α)) s = .ok (.ok a) s') :
    ((x >>= k : SailME ε β) : SailM (Except (Error exception ⊕ ε) β)) s = k a s' := by
  show EStateM.bind x (ExceptT.bindCont k) s = k a s'
  simp only [EStateM.bind, hx, ExceptT.bindCont]

private theorem lift_ok_sailME {ε α : Type} {x : SailM α} {s s' : State} {a : α}
    (hx : x s = .ok a s') :
    ((liftM x : SailME ε α) : SailM (Except (Error exception ⊕ ε) α)) s = .ok (.ok a) s' := by
  show EStateM.bind x (fun v => pure (Except.ok v)) s = .ok (.ok a) s'
  simp only [EStateM.bind, hx, pure, EStateM.pure]

private theorem run_sailME_ok_ex {α : Type} {m : SailME α α} {s : State}
    (h : ∃ v t, (m : SailM (Except (Error exception ⊕ α) α)) s = .ok (Except.ok v) t ∧ t.regs =
     s.regs) :
    ∃ v t, SailME.run m s = .ok v t ∧ t.regs = s.regs := by
  obtain ⟨v, t, hok, hregs⟩ := h
  refine ⟨v, t, ?_, hregs⟩
  unfold SailME.run PreSail.PreSailME.run
  exact Regime.bind_okS hok

theorem securityStateAtEL0_ok (s : State) (hrme : featureAt s.regs .FEAT_RME = false) :
    ∃ v t, SecurityStateAtEL EL0 s = .ok v t ∧ t.regs = s.regs := by
  let s1 := bumpState 503 s
  have hr1 : s1.regs = s.regs := rfl
  have hrme1 : HaveRME () s1 = .ok false s1 := by
    unfold HaveRME; rw [IsaWitness.Std.feature_run, hr1, hrme]
  have hel3 : HaveEL EL3 s1 = .ok (haveEL s.regs EL3) s1 := by
    rw [Regime.haveEL_run, hr1]
  have hsec : SecureOnlyImplementation () s1 = .ok true s1 := by
    unfold SecureOnlyImplementation __IMPDEF_boolean; exact Regime.secureOnly_run s1
  have ha32 : ELUsingAArch32 EL3 s1 = .ok (Regime.elUsing EL3 s1).1 (Regime.elUsing EL3 s1).2 :=
    Regime.elUsing_run EL3 s1 Regime.el3_ne
  have hstep0 :
      ((do let l ← liftM (occLabel 503); liftM (undefined_bitvector_at l 2) : SailME SecurityState (BitVec 2)) : SailM _) s =
      .ok (.ok (oracleChoiceSource.chooseAt (.bitvector 2)
                (ChoiceLabel.occ 503 (s.choiceOcc.getD 503 0)) s.choiceState)) s1 :=
        rfl
  unfold SecurityStateAtEL
  apply run_sailME_ok_ex
  rw [bind_ok_sailME hstep0, bind_ok_sailME (lift_ok_sailME hrme1)]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [bind_ok_sailME (lift_ok_sailME hel3)]
  cases haveEL s.regs EL3 with
  | false =>
    simp only [Bool.not_false, ↓reduceIte]
    rw [bind_ok_sailME (lift_ok_sailME hsec)]
    exact ⟨_, _, rfl, hr1⟩
  | true =>
    have h3 : (EL0 == EL3) = false := rfl
    have h2 : (EL0 != EL2) = true := rfl
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, h3, h2]
    rw [bind_ok_sailME (show ((pure true : SailME SecurityState Bool) : SailM _) s1 = .ok
                        (.ok true) s1 from rfl)]
    rw [bind_ok_sailME (lift_ok_sailME
                        (show ArmFull.assert true "sail-inputs/03-v8_base.sail:4136.39-4136.40" s1
                         = .ok () s1 from rfl))]
    rw [bind_ok_sailME (lift_ok_sailME ha32)]
    cases (Regime.elUsing EL3 s1).1 with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      rw [bind_ok_sailME (lift_ok_sailME
                          (show (readReg Register.SCR_EL3 : SailM (BitVec 64)) _ = .ok _ _ from
                           rfl))]
      exact ⟨_, _, rfl, (Regime.elUsing_regs EL3 s1).trans hr1⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [bind_ok_sailME (lift_ok_sailME
                          (show (readReg Register.SCR : SailM (BitVec 32)) _ = .ok _ _ from rfl))]
      exact ⟨_, _, rfl, (Regime.elUsing_regs EL3 s1).trans hr1⟩

theorem kr_securityStateAtEL0_at (s : State) (hrme : featureAt s.regs .FEAT_RME = false) :
    match SecurityStateAtEL EL0 s with
    | .ok _ t => t.regs = s.regs
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False := by
  obtain ⟨v, t, hok, hregs⟩ := securityStateAtEL0_ok s hrme
  rw [hok]; exact hregs

theorem currentSecurityState_ok (s : State) (h0 : s.regs.PSTATE.EL = 0#2)
    (hrme : featureAt s.regs .FEAT_RME = false) :
    ∃ v t, CurrentSecurityState () s = .ok v t ∧ t.regs = s.regs := by
  unfold CurrentSecurityState
  rw [Regime.bind_okS (show (readReg Register.PSTATE : SailM ProcState) s = .ok s.regs.PSTATE s
                       from rfl)]
  rw [h0]
  exact securityStateAtEL0_ok s hrme

theorem kr_currentSecurityState_at (s : State) (h0 : s.regs.PSTATE.EL = 0#2)
    (hrme : featureAt s.regs .FEAT_RME = false) :
    match CurrentSecurityState () s with
    | .ok _ t => t.regs = s.regs
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False := by
  obtain ⟨v, t, hok, hregs⟩ := currentSecurityState_ok s h0 hrme
  rw [hok]; exact hregs

theorem kr_isCurrentSecurityState_at (ss : SecurityState) (s : State) (h0 : s.regs.PSTATE.EL = 0#2)
    (hrme : featureAt s.regs .FEAT_RME = false) :
    match IsCurrentSecurityState ss s with
    | .ok _ t => t.regs = s.regs
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False := by
  unfold IsCurrentSecurityState
  obtain ⟨v, t, hok, hregs⟩ := currentSecurityState_ok s h0 hrme
  rw [Regime.bind_okS hok]; exact hregs

theorem kr_icc_sre_el1_read_at (s : State) (h0 : s.regs.PSTATE.EL = 0#2)
    (hrme : featureAt s.regs .FEAT_RME = false) :
    match ICC_SRE_EL1_read () s with
    | .ok _ t => t.regs = s.regs
    | .error (.User e) _ => e = .Error_Undefined () ∨ e = .Error_ExceptionTaken ()
    | .error _ _ => False := by
  let s1 := bumpState 2386 s
  have hr1 : s1.regs = s.regs := rfl
  have ha32 : ELUsingAArch32 EL3 s1 = .ok (Regime.elUsing EL3 s1).1 (Regime.elUsing EL3 s1).2 :=
    Regime.elUsing_run EL3 s1 Regime.el3_ne
  let s2 := (Regime.elUsing EL3 s1).2
  have hr2 : s2.regs = s.regs := (Regime.elUsing_regs EL3 s1).trans hr1
  have hstep0 : (do let l ← occLabel 2386; undefined_ICC_SRE_EL1_Type l () : SailM (BitVec 64)) s =
      .ok (oracleChoiceSource.chooseAt (.bitvector 64)
           ((ChoiceLabel.occ 2386 (s.choiceOcc.getD 2386 0)).child 0) s.choiceState) s1 :=
        rfl
  have hrun : ∃ v t, ICC_SRE_EL1_read () s = .ok v t ∧ t.regs = s.regs := by
    unfold ICC_SRE_EL1_read
    rw [Regime.bind_okS hstep0]
    cases hb : (Regime.elUsing EL3 s1).1 with
    | false =>
      have hmid : (do
        if (← ELUsingAArch32 EL3) then do
          let w__1 ← CurrentSecurityState ()
          pure (BEq.beq w__1 SecurityState.SS_Secure)
        else pure false : SailM Bool) s1 = .ok false s2 := by
        rw [Regime.bind_okS ha32, hb]; rfl
      rw [Regime.bind_okS hmid]
      exact ⟨_, _, rfl, hr2⟩
    | true =>
      obtain ⟨v, t, hcs, htr⟩ := currentSecurityState_ok s2 (by rw [hr2]; exact h0)
          (by rw [hr2]; exact hrme)
      have hmid : (do
        if (← ELUsingAArch32 EL3) then do
          let w__1 ← CurrentSecurityState ()
          pure (BEq.beq w__1 SecurityState.SS_Secure)
        else pure false : SailM Bool) s1 = .ok (BEq.beq v SecurityState.SS_Secure) t := by
        rw [Regime.bind_okS ha32, hb]
        simp only [↓reduceIte]
        rw [Regime.bind_okS hcs]; rfl
      rw [Regime.bind_okS hmid]
      cases (BEq.beq v SecurityState.SS_Secure) <;> exact ⟨_, _, rfl, htr.trans hr2⟩
  obtain ⟨v, t, hok, hregs⟩ := hrun
  rw [hok]; exact hregs

theorem kr_mpam3_el3_read : KeepsEl0Read (MPAM3_EL3_read ()) := by
  unfold MPAM3_EL3_read
  exact kr_bind (kr_readReg _) fun _ => kr_bind (kr_readReg _) fun _ => kr_pure _

theorem kr_physicalCountInt : KeepsEl0Read (PhysicalCountInt ()) := by
  unfold PhysicalCountInt
  exact kr_bind (kr_readReg _) fun _ => kr_pure _

theorem kr_spmaccessr_el1 : KeepsEl0Read (__get_selected_SPMACCESSR_EL1_field ()) := by
  unfold __get_selected_SPMACCESSR_EL1_field
  exact kr_bind (kr_readReg _) fun _ => kr_bind (kr_readReg _) fun _ => kr_pure _

theorem kr_spmaccessr_el2 : KeepsEl0Read (__get_selected_SPMACCESSR_EL2_field ()) := by
  unfold __get_selected_SPMACCESSR_EL2_field
  exact kr_bind (kr_readReg _) fun _ => kr_bind (kr_readReg _) fun _ => kr_pure _

theorem kr_spmaccessr_el3 : KeepsEl0Read (__get_selected_SPMACCESSR_EL3_field ()) := by
  unfold __get_selected_SPMACCESSR_EL3_field
  exact kr_bind (kr_readReg _) fun _ => kr_bind (kr_readReg _) fun _ => kr_pure _

theorem kr_isG1AM (i : Int) (h0 : 0 ≤ i) (h1 : i < 16) :
    KeepsEl0Read (IsG1ActivityMonitorImplemented i) := by
  unfold IsG1ActivityMonitorImplemented
  have hok : ((0 ≤b i) && (i <b 16)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h0, h1⟩
  exact kr_bind (kr_assert _ _ hok) fun _ => kr_bind (kr_readReg _) fun _ => kr_pure _

theorem kr_isG1AMOffset (i : Int) (h0 : 0 ≤ i) (h1 : i < 16) :
    KeepsEl0Read (IsG1ActivityMonitorOffsetImplemented i) := by
  unfold IsG1ActivityMonitorOffsetImplemented
  have hok : ((0 ≤b i) && (i <b 16)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h0, h1⟩
  exact kr_bind (kr_assert _ _ hok) fun _ => kr_bind (kr_readReg _) fun _ => kr_pure _

theorem kr_x_read (n : Int) (width : Nat)
    (hn0 : 0 ≤ n) (hn1 : n ≤ 31)
    (hw : width = 8 ∨ width = 16 ∨ width = 32 ∨ width = 64) :
    KeepsEl0Read (X_read n width) := by
  unfold X_read
  have h1 : ((n ≥b 0) && (n ≤b 31)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  have h2 : ((width == 8) || ((width == 16) || ((width == 32) || (width == 64)))) = true := by
    rcases hw with rfl | rfl | rfl | rfl <;> rfl
  have hget : KeepsEl0Read (get_R (Sail.Int.toNatChecked n)) := by
    unfold get_R read_gpr
    split <;> exact kr_readReg _
  exact kr_bind (kr_assert _ _ h1) fun _ =>
    kr_bind (kr_assert _ _ h2) fun _ =>
      kr_ite (fun _ => kr_bind hget fun _ => kr_pure _) (fun _ => kr_pure _)

theorem kr_impdef_sysRegWrite (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4)
    (op2 : BitVec 3) (t : Int) :
    KeepsEl0Read (AArch64_ImpDefSysRegWrite op0 op1 crn crm op2 t) := by
  unfold AArch64_ImpDefSysRegWrite; exact kr_throwUndef

/-! ### `__IMPDEF_boolean` for the 6 literal strings reachable in `SysRegWrite` -/

theorem kr_impdef_bool_am_fixed : KeepsEl0Read (__IMPDEF_boolean "AMEVCNTR1_EL0[m] is fixed") :=
  fun _ _ _ => rfl

theorem kr_impdef_bool_el3_sdd : KeepsEl0Read (__IMPDEF_boolean "EL3 trap priority when SDD == '1'")
    :=
  fun _ _ _ => rfl

theorem kr_impdef_bool_tdosa2 : KeepsEl0Read (__IMPDEF_boolean "Trapped by MDCR_EL2.TDOSA") :=
  fun _ _ _ => rfl

theorem kr_impdef_bool_tdosa3 : KeepsEl0Read (__IMPDEF_boolean "Trapped by MDCR_EL3.TDOSA") :=
  fun _ _ _ => rfl

theorem kr_impdef_bool_fpscr : KeepsEl0Read (__IMPDEF_boolean "IMPLEMENTED_FPSCR.LEN,STRIDE as RAZ")
    :=
  fun _ _ _ => rfl

theorem kr_impdef_bool_read : KeepsEl0Read (__IMPDEF_boolean "read") :=
  fun _ _ _ => rfl

/-! ### O(n) join-point tactic for `KeepsEl0User` -/

macro "ku_step_no_unfold" : tactic => `(tactic| first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine ku_bind ?_ (fun _ => ?_))
  | (ev_head ite; refine ku_ite (fun _ => ?_) (fun _ => ?_))
  | (ev_head dite; refine ku_dite (fun _ => ?_) (fun _ => ?_))
  | (ev_head Pure.pure; exact ku_pure _)
  | (ev_head ArmFull.readReg; exact kr_to_ku (kr_readReg _))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact kr_to_ku (kr_readReg _))
  | (ev_head ArmFull.writeReg; exact ku_writeReg_nonPstate _ _ (fun _ => rfl))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.writeReg; exact ku_writeReg_nonPstate _ _ (fun _ => rfl))
  | (ev_head ArmFull.Functions.IsFeatureImplemented; exact kr_to_ku (kr_isFeatureImplemented _))
  | (ev_head ArmFull.Functions.HaveEL; exact kr_to_ku (kr_haveEL _))
  | (ev_head ArmFull.Functions.EL2Enabled; exact kr_to_ku kr_el2Enabled)
  | (ev_head ArmFull.Functions.__IMPDEF_boolean;
      first | exact kr_to_ku kr_impdef_bool_read | exact kr_to_ku kr_impdef_bool_fpscr
            | exact kr_to_ku kr_impdef_bool_am_fixed | exact kr_to_ku kr_impdef_bool_el3_sdd
            | exact kr_to_ku kr_impdef_bool_tdosa2 | exact kr_to_ku kr_impdef_bool_tdosa3)
  | (ev_head ForIn.forIn; refine ku_intForIn _ _ _ (fun _ _ => ?_))
  | (ev_head Functor.map; refine ku_map _ ?_))

/-! ### Write-only helpers (`KeepsEl0User`) -/

theorem ku_amevcntr0_set (n : Nat) (v : BitVec 64) : KeepsEl0User (AMEVCNTR0_EL0_set n v) := by
  unfold AMEVCNTR0_EL0_set; repeat' ku_step_no_unfold

theorem ku_set_CNTHPS_CTL_EL2 (v : BitVec 64) : KeepsEl0User (__set_CNTHPS_CTL_EL2 v) := by
  unfold __set_CNTHPS_CTL_EL2; repeat' ku_step_no_unfold

theorem ku_set_CNTHP_CTL_EL2 (v : BitVec 64) : KeepsEl0User (__set_CNTHP_CTL_EL2 v) := by
  unfold __set_CNTHP_CTL_EL2; repeat' ku_step_no_unfold

theorem ku_set_CNTHVS_CTL_EL2 (v : BitVec 64) : KeepsEl0User (__set_CNTHVS_CTL_EL2 v) := by
  unfold __set_CNTHVS_CTL_EL2; repeat' ku_step_no_unfold

theorem ku_set_CNTHV_CTL_EL2 (v : BitVec 64) : KeepsEl0User (__set_CNTHV_CTL_EL2 v) := by
  unfold __set_CNTHV_CTL_EL2; repeat' ku_step_no_unfold

theorem ku_set_CNTP_CTL_EL0 (v : BitVec 64) : KeepsEl0User (__set_CNTP_CTL_EL0 v) := by
  unfold __set_CNTP_CTL_EL0; repeat' ku_step_no_unfold

theorem ku_set_CNTV_CTL_EL0 (v : BitVec 64) : KeepsEl0User (__set_CNTV_CTL_EL0 v) := by
  unfold __set_CNTV_CTL_EL0; repeat' ku_step_no_unfold

theorem ku_set_FPCR (v : BitVec 64) : KeepsEl0User (__set_FPCR v) := by
  unfold __set_FPCR; repeat' ku_step_no_unfold

theorem ku_set_PMCR_EL0 (v : BitVec 64) : KeepsEl0User (__set_PMCR_EL0 v) := by
  unfold __set_PMCR_EL0; repeat' ku_step_no_unfold

theorem ku_dbgdtr_el0_write (v : BitVec 64) : KeepsEl0User (DBGDTR_EL0_write v) := by
  unfold DBGDTR_EL0_write; repeat' ku_step_no_unfold

theorem ku_resetSMEState : KeepsEl0User (ResetSMEState ()) := by
  unfold ResetSMEState; repeat' ku_step_no_unfold

theorem ku_resetSVEState : KeepsEl0User (ResetSVEState ()) := by
  unfold ResetSVEState; repeat' ku_step_no_unfold

theorem ku_setPSTATE_SM (v : BitVec 1) : KeepsEl0User (SetPSTATE_SM v) := by
  unfold SetPSTATE_SM
  exact ku_bind (kr_to_ku (kr_readReg _)) fun _ =>
    ku_ite (fun _ => ku_bind ku_resetSVEState fun _ =>
      ku_bind_readPstate fun p hp0 hpn =>
        fun _ _ _ => ⟨hp0, hpn⟩)
      (fun _ => ku_pure _)

theorem ku_setPSTATE_ZA (v : BitVec 1) : KeepsEl0User (SetPSTATE_ZA v) := by
  unfold SetPSTATE_ZA
  exact ku_bind (kr_to_ku (kr_readReg _)) fun _ =>
    ku_ite (fun _ => ku_bind ku_resetSMEState fun _ =>
      ku_bind_readPstate fun p hp0 hpn =>
        fun _ _ _ => ⟨hp0, hpn⟩)
      (fun _ => ku_pure _)

theorem ku_setPSTATE_SVCR (svcr : BitVec 32) : KeepsEl0User (SetPSTATE_SVCR svcr) := by
  unfold SetPSTATE_SVCR
  exact ku_bind (ku_setPSTATE_SM _) fun _ => ku_setPSTATE_ZA _

end IsaWitness.Std.UserView.Decode
end
