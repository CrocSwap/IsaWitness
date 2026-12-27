/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3DcVa.Base
import Lean

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.Exception

namespace IsaWitness.ModelIface.Step.S3DcVa
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable [IsaWitness.ModelIface.Step.StepFacts]

theorem ps_undefSec {W : Footprint} {sX : State} (l : ChoiceLabel) :
    Ps W sX (undefined_SecurityState l ()) :=
  ps_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem ps_undefCache {W : Footprint} {sX : State} (l : ChoiceLabel) :
    Ps W sX (undefined_CacheRecord l ()) :=
  ps_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem ps_cacheOp {W : Footprint} {sX : State} (c : CacheRecord) :
    Ps W sX (CACHE_OP c) :=
  ps_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem ps_unkShare {W : Footprint} {sX : State} :
    Ps W sX (__UNKNOWN_Shareability ()) :=
  ps_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem ps_unkFull {W : Footprint} {sX : State} :
    Ps W sX (__UNKNOWN_FullAddress ()) :=
  ps_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem ps_elUsing {W : Footprint} {sX : State} (el : BitVec 2) (hne : el ≠ EL0) :
    Ps W sX (ELUsingAArch32 el) := fun s hs => by
  have hrun := elUsing_run el s hne
  have hrm : (elUsing el s).2.regs = s.regs := elUsing_regs el s
  have hfa : (elUsing el s).1 = false := elUsing_false el s hs.1.1.1.1.user.noAArch32Above hne
  have hmte : (elUsing el s).2.mem = s.mem ∧ (elUsing el s).2.tags = s.tags := by
    have hsec : ∀ t : State,
        (isSecureBelowEL3 t).2.mem = t.mem ∧ (isSecureBelowEL3 t).2.tags = t.tags := by
      intro t; unfold isSecureBelowEL3; split
      · exact ⟨rfl, rfl⟩
      · split <;> exact ⟨rfl, rfl⟩
    have helK : ∀ b t, (elK el b t).2.mem = t.mem ∧ (elK el b t).2.tags = t.tags := by
      intro b t; unfold elK; dsimp only
      by_cases h1 : (!haveAArch32EL t.regs el) = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]; exact ⟨rfl, rfl⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
        by_cases h2 : (b && el == EL2) = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]; exact ⟨rfl, rfl⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
          by_cases h3 : (!haveAArch64 t.regs) = true
          · rw [ite_eq_left_of_eq_true _ _ (eq_true h3)]; exact ⟨rfl, rfl⟩
          · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]
            have hite : ∀ {α : Type} (c : Bool) (x y : α),
                ((if c = true then (x, bumpState 8 (bumpState 8 t))
                    else (y, bumpState 8 t)).2.mem = t.mem ∧
                 (if c = true then (x, bumpState 8 (bumpState 8 t))
                    else (y, bumpState 8 t)).2.tags = t.tags) := by
              intro _ c _ _; cases c <;> exact ⟨rfl, rfl⟩
            exact hite _ _ _
    unfold elUsing; dsimp only
    have h1 := hsec s
    have h2 := helK (isSecureBelowEL3 s).1 (bumpState 488 (bumpState 487 (isSecureBelowEL3 s).2))
    exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩
  exact ⟨false, (elUsing el s).2, hfa ▸ hrun, hrm, hmte.1, hmte.2⟩

theorem g_bind_elUsing_false {W : Footprint} {sX : State} {Is' Iw E : State → Prop} {β : Type}
    (el : BitVec 2) (hne : el ≠ EL0) {k : Bool → SailM β}
    (hk : G (ExecInvW W sX) Is' Iw E (k false)) :
    G (ExecInvW W sX) Is' Iw E (ELUsingAArch32 el >>= k) := fun s hs => by
  have hrun := elUsing_run el s hne
  have hfa : (elUsing el s).1 = false := elUsing_false el s hs.1.1.1.1.user.noAArch32Above hne
  obtain ⟨_, u, hu, hr, hm, ht⟩ := ps_elUsing el hne s hs
  have hrun' : ELUsingAArch32 el s = .ok false u := by
    rw [hfa] at hrun; rw [hrun] at hu; cases hu; exact hrun
  show StepOK Is' Iw E (EStateM.bind (ELUsingAArch32 el) k s)
  simp only [EStateM.bind, hrun']
  exact hk u (sI_same s u hr hm ht hs)

theorem impdef_pocNoFault :
    __IMPDEF_boolean "No fault generated for DC operations if PoC is before any level of cache" =
      (pure false : SailM Bool) := by
  unfold __IMPDEF_boolean ImpDefBool; rfl

theorem impdef_pouNoFault :
    ∃ b, __IMPDEF_boolean "No fault generated for DC operations if PoU is before any level of cache" =
      (pure b : SailM Bool) := ⟨_, by unfold __IMPDEF_boolean ImpDefBool; rfl⟩

theorem impdef_poDP :
    __IMPDEF_boolean "Memory system does not supports PoDP" = (pure false : SailM Bool) := by
  unfold __IMPDEF_boolean ImpDefBool; rfl

theorem impdef_poP :
    __IMPDEF_boolean "Memory system does not supports PoP" = (pure false : SailM Bool) := by
  unfold __IMPDEF_boolean ImpDefBool; rfl

theorem impdef_icNeeds :
    __IMPDEF_boolean "Instruction Cache needs translation" = (pure true : SailM Bool) := by
  unfold __IMPDEF_boolean ImpDefBool; rfl

theorem ps_impdef_secOnly {W : Footprint} {sX : State} :
    Ps W sX (__IMPDEF_boolean "Secure-only implementation") :=
  ps_of_same fun s => by unfold __IMPDEF_boolean ImpDefBool; exact ⟨_, s, rfl, rfl, rfl, rfl⟩

theorem g_assert_true {Pre Iw E : State → Prop} (m : String) :
    G Pre Pre Iw E (ArmFull.assert true m) := fun _ h => h

section
open Lean Elab Tactic Meta

/-- Check that the last argument (program) of the goal has head constant `c`. -/
elab "dc_head " c:ident : tactic => withMainContext do
  let nm ← resolveGlobalConstNoOverload c
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some p := t.getAppArgs.back? | throwError "no program"
  let p := p.consumeMData
  unless p.getAppFn.consumeMData.isConstOf nm do
    throwError m!"head mismatch: expected {nm}, got {p.getAppFn}"

/-- Check that the goal's program is `a >>= k` where `a` has head constant `c`. -/
elab "dc_bind_head " c:ident : tactic => withMainContext do
  let nm ← resolveGlobalConstNoOverload c
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some p := t.getAppArgs.back? | throwError "no program"
  let p := p.consumeMData
  unless p.isAppOfArity ``Bind.bind 6 do throwError "not a bind"
  let a := (p.getArg! 4).consumeMData
  unless a.getAppFn.consumeMData.isConstOf nm do
    throwError m!"bind head mismatch: expected {nm}, got {a.getAppFn}"

/-- Check that the goal's program is `monadLift (CreateAccDescIC _) >>= _`. -/
elab "ic_head_accdesc" : tactic => withMainContext do
  let t ← instantiateMVars (← (← getMainGoal).getType)
  let some p := t.getAppArgs.back? | throwError "no program"
  let p := p.consumeMData
  unless p.isAppOfArity ``Bind.bind 6 do throwError "not a bind"
  let a := (p.getArg! 4).consumeMData
  let some x := a.getAppArgs.back? | throwError "no lift arg"
  unless x.getAppFn.consumeMData.isConstOf ``CreateAccDescIC do
    throwError "not CreateAccDescIC"

end

theorem g_isInHost {W : Footprint} {sX : State} {Iw E : State → Prop} :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (IsInHost ()) := by
  unfold IsInHost
  refine g_readPSTATE_el0 fun ps hps => ?_
  rw [hps]; unfold ELIsInHost HaveVirtHostExt
  simp only [show (EL0 == EL3) = false from rfl, show (EL0 == EL2) = false from rfl,
    show (EL0 == EL1) = false from rfl, show (EL0 == EL0) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  repeat' first
    | (dc_head Bind.bind; refine g_bind (Is := ExecInvW W sX) ?_ (fun _ => ?_))
    | (dc_head ite; refine g_ite _ ?_ ?_)
    | (dc_head Pure.pure; exact g_pure _ (fun _ h => h))
    | (dc_head ArmFull.readReg; exact g_of_ps (ps_readReg _))
    | (dc_head EL2Enabled; exact g_of_ps ps_el2Enabled)
    | (dc_head IsFeatureImplemented; exact g_of_ps (ps_isFeatureImplemented _))
    | (dc_head HaveEL; exact g_of_ps (ps_haveEL _))
    | (dc_head ELUsingAArch32; exact g_of_ps (ps_elUsing _ (by decide)))

theorem g_haveSecureState {W : Footprint} {sX : State} {Iw E : State → Prop} :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (HaveSecureState ()) := by
  unfold HaveSecureState SecureOnlyImplementation HaveRME HaveSecureEL2Ext
  repeat' first
    | (dc_head Bind.bind; refine g_bind (Is := ExecInvW W sX) ?_ (fun _ => ?_))
    | (dc_head ite; refine g_ite _ ?_ ?_)
    | (dc_head Pure.pure; exact g_pure _ (fun _ h => h))
    | (dc_head ArmFull.readReg; exact g_of_ps (ps_readReg _))
    | (dc_head IsFeatureImplemented; exact g_of_ps (ps_isFeatureImplemented _))
    | (dc_head HaveEL; exact g_of_ps (ps_haveEL _))
    | (dc_head __IMPDEF_boolean; exact g_of_ps (ps_impdef_secOnly))
    | exact g_pure _ (fun _ h => h)

theorem g_vmid {W : Footprint} {sX : State} {Iw E : State → Prop} :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (VMID_read ()) := by
  unfold VMID_read Have16bitVMID VTTBR_EL2_read HaveSecureEL2Ext
  repeat' first
    | (dc_head Bind.bind; refine g_bind (Is := ExecInvW W sX) ?_ (fun _ => ?_))
    | (dc_head ite; refine g_ite _ ?_ ?_)
    | (dc_head Pure.pure; exact g_pure _ (fun _ h => h))
    | (dc_head ArmFull.readReg; exact g_of_ps (ps_readReg _))
    | (dc_head EL2Enabled; exact g_of_ps ps_el2Enabled)
    | (dc_head IsFeatureImplemented; exact g_of_ps (ps_isFeatureImplemented _))
    | (dc_head ELUsingAArch32; exact g_of_ps (ps_elUsing _ (by decide)))
    | (dc_head HaveEL; exact g_of_ps (ps_haveEL _))
    | (dc_head __IMPDEF_boolean; exact g_of_ps (ps_impdef_secOnly))
    | exact g_pure _ (fun _ h => h)

theorem ps_currentSecurityState {W : Footprint} {sX : State} :
    Ps W sX (CurrentSecurityState ()) := fun s hs => by
  unfold CurrentSecurityState
  have hEL : s.regs.PSTATE.EL = EL0 := hs.1.1.1.1.user.el0
  have hrun : (readReg Register.PSTATE >>= fun ps => SecurityStateAtEL ps.EL) s =
      .ok (IsaWitness.Std.Mem.security0 s.regs) (IsaWitness.Std.Mem.security0State s) := by
    show SecurityStateAtEL s.regs.PSTATE.EL s = _
    rw [hEL]
    exact IsaWitness.Std.Mem.securityStateAtEL0_run s hs.1.1.1.1.user.noAArch32Above
      hs.1.1.1.1.user.securityEncoding
  have hskip : ∀ (xs : List Nat) (t : State),
      (skipState xs t).mem = t.mem ∧ (skipState xs t).tags = t.tags := by
    intro xs; induction xs with
    | nil => intro t; exact ⟨rfl, rfl⟩
    | cons x xs ih => intro t; exact ih (bumpState x t)
  have hmte := hskip (IsaWitness.Std.Mem.security0Sites s.regs) s
  have heq := IsaWitness.Std.Mem.security0State_eq s hs.1.1.1.1.user.noAArch32Above
  exact ⟨_, _, hrun, heq ▸ skipState_regs _ _, heq ▸ hmte.1, heq ▸ hmte.2⟩

theorem g_asid {W : Footprint} {sX : State} {Iw E : State → Prop} :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (ASID_read ()) := by
  unfold ASID_read TTBR0_EL2_read TTBR1_EL1_read TTBR0_EL1_read TTBR1_read TTBR0_read
  repeat' first
    | (dc_bind_head ELUsingAArch32;
       refine g_bind_elUsing_false _ (by decide) ?_;
       simp only [Bool.not_false, ↓reduceIte])
    | (dc_head ArmFull.occLabel; exact g_of_ps (ps_occLabel _))
    | (dc_head undefined_TTBR0_Type; exact g_of_ps (ps_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩))
    | (dc_head undefined_TTBR1_Type; exact g_of_ps (ps_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩))
    | (dc_head CurrentSecurityState; exact g_of_ps ps_currentSecurityState)
    | (dc_head Bind.bind; refine g_bind (Is := ExecInvW W sX) ?_ (fun _ => ?_))
    | (dc_head ite; refine g_ite _ ?_ ?_)
    | (dc_head Pure.pure; exact g_pure _ (fun _ h => h))
    | (dc_head ArmFull.readReg; exact g_of_ps (ps_readReg _))
    | (dc_head EL2Enabled; exact g_of_ps ps_el2Enabled)
    | (dc_head IsFeatureImplemented; exact g_of_ps (ps_isFeatureImplemented _))
    | (dc_head ELUsingAArch32; exact g_of_ps (ps_elUsing _ (by decide)))
    | exact g_pure _ (fun _ h => h)
    | (dsimp only; dc_head ite; refine g_ite _ ?_ ?_)

theorem g_dcNeeds {W : Footprint} {sX : State} {Iw E : State → Prop} (o : CacheOpScope) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (DCInstNeedsTranslation o) := by
  unfold DCInstNeedsTranslation
  obtain ⟨b, answer⟩ := impdef_pouNoFault
  simp only [impdef_pocNoFault, answer]
  repeat' first
    | (dc_head Bind.bind; refine g_bind (Is := ExecInvW W sX) ?_ (fun _ => ?_))
    | (dc_head ite; refine g_ite _ ?_ ?_)
    | (dc_head Pure.pure; exact g_pure _ (fun _ h => h))
    | (dc_head ArmFull.readReg; exact g_of_ps (ps_readReg _))

theorem g_icNeeds {W : Footprint} {sX : State} {Iw E : State → Prop} (o : CacheOpScope) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (ICInstNeedsTranslation o) := by
  unfold ICInstNeedsTranslation
  rw [impdef_icNeeds]
  exact g_pure _ (fun _ h => h)

theorem g_dcByVa {W : Footprint} {sX : State} {Iw E : State → Prop}
    (hAbort : ∀ u va fault before, ExecInvW W sX u →
      Exception.TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      before.regs = u.regs → before.tags = u.tags → Cycle.TakenInv sX before →
      ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
        E final)
    (hDc : DcTrContract W sX Iw E)
    (va : BitVec 64) (kind : CacheType) (op : CacheOp) (scope : CacheOpScope)
    (byVa : (scope == .CacheOpScope_SetWay) = false)
    (notPoE : (scope == .CacheOpScope_PoE) = false)
    (notPoPA : (scope == .CacheOpScope_PoPA) = false)
    (notInv : (op == .CacheOp_Invalidate) = false) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E (AArch64_DC va kind op scope) := by
  unfold AArch64_DC
  simp only [byVa, notPoE, notPoPA, notInv, impdef_poDP, impdef_poP, ite_self, pure_bind,
    Bool.false_eq_true, ↓reduceIte]
  repeat' first
    | (dc_bind_head CreateAccDescDC;
       refine g_dcTranslate_bind2 hAbort hDc _ _ _ (fun md hmd => ?_) (fun md hF => ?_);
       rotate_left; (simp only [hF, ↓reduceIte]; exact ⟨_, _, rfl⟩);
       simp only [hmd, Bool.false_eq_true, ↓reduceIte])
    | (dc_head Bind.bind; refine g_bind (Is := ExecInvW W sX) ?_ (fun _ => ?_))
    | (dc_head ite; refine g_ite _ ?_ ?_)
    | (dc_head Pure.pure; exact g_pure _ (fun _ h => h))
    | (dc_head ArmFull.occLabel; exact g_of_ps (ps_occLabel _))
    | (dc_head undefined_SecurityState; exact g_of_ps (ps_undefSec _))
    | (dc_head undefined_CacheRecord; exact g_of_ps (ps_undefCache _))
    | (dc_head ArmFull.readReg; exact g_of_ps (ps_readReg _))
    | (dc_head IsInHost; exact g_isInHost)
    | (dc_head VMID_read; exact g_vmid)
    | (dc_head ASID_read; exact g_asid)
    | (dc_head DCInstNeedsTranslation; exact g_dcNeeds _)
    | (dc_head CACHE_OP; exact g_of_ps (ps_cacheOp _))
    | (dc_head EL2Enabled; exact g_of_ps ps_el2Enabled)
    | (dc_head __UNKNOWN_Shareability; exact g_of_ps ps_unkShare)
    | (dc_head __UNKNOWN_FullAddress; exact g_of_ps ps_unkFull)
    | (dc_head HaveSecureState; exact g_haveSecureState)

theorem g_icPoU {W : Footprint} {sX : State} {Iw E : State → Prop}
    (hAbort : ∀ u va fault before, ExecInvW W sX u →
      Exception.TranslationFaultShape fault →
      (fault.access.acctype == .AccessType_IFETCH) = false →
      before.regs = u.regs → before.tags = u.tags → Cycle.TakenInv sX before →
      ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
        E final)
    (hDc : DcTrContract W sX Iw E) (va : BitVec 64) :
    G (ExecInvW W sX) (ExecInvW W sX) Iw E
      (AArch64_IC__1 va CacheOpScope.CacheOpScope_PoU) := by
  unfold AArch64_IC__1
  refine g_runSME ?_
  simp (config := {decide := true}) only [↓reduceIte]
  repeat' first
    | (ic_head_accdesc;
       refine ge_icTranslate_bind2 hAbort hDc _ _ _ (fun md hmd => ?_) (fun md hF => ?_);
       rotate_left; (simp only [hF, ↓reduceIte]; exact ⟨_, _, rfl⟩);
       simp only [hmd, Bool.false_eq_true, ↓reduceIte])
    | (dc_head ite; refine ge_ite _ ?_ ?_)
    | (dc_head Pure.pure; exact ge_pure _ (fun _ h => h))
    | (dc_head SailME.throw; exact ge_throwSME _ (fun _ h => h))
    | (dc_head Bind.bind; refine ge_bind ?_ (fun _ => ?_) (fun _ h => h))
    | (dc_head MonadLiftT.monadLift; refine ge_monadLift ?_)
    | (dc_head liftM; refine ge_monadLift ?_)
    | (dc_head ite; refine g_ite _ ?_ ?_)
    | (dc_head Pure.pure; exact g_pure _ (fun _ h => h))
    | (dc_head ArmFull.occLabel; exact g_of_ps (ps_occLabel _))
    | (dc_head undefined_SecurityState; exact g_of_ps (ps_undefSec _))
    | (dc_head undefined_CacheRecord; exact g_of_ps (ps_undefCache _))
    | (dc_head ArmFull.readReg; exact g_of_ps (ps_readReg _))
    | (dc_head IsInHost; exact g_isInHost)
    | (dc_head VMID_read; exact g_vmid)
    | (dc_head ASID_read; exact g_asid)
    | (dc_head ICInstNeedsTranslation; exact g_icNeeds _)
    | (dc_head CACHE_OP; exact g_of_ps (ps_cacheOp _))
    | (dc_head __UNKNOWN_FullAddress; exact g_of_ps ps_unkFull)
    | (dc_head EL2Enabled; exact g_of_ps ps_el2Enabled)
    | (dc_head ArmFull.assert; exact g_assert_true _)

end IsaWitness.ModelIface.Step.S3DcVa
