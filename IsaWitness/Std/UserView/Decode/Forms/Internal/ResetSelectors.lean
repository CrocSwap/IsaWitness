/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Debug.Internal.OffStmt
public import IsaWitness.Std.Kit.Debug.Internal.SysTablePmu
import all IsaWitness.Std.Kit.SysTableCore

public section

/-! The three MSR reset selectors fault at EL0 in the actual register dispatcher, before its reset tail. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000

open IsaWitness.Std.SysTable
open IsaWitness.Std.Forms.AddSubShift (rd64)

private theorem rmrEl1_el0 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (s : State)
    (user : s.regs.PSTATE.EL = 0#2) :
    RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6 el op0 op1 crn op2 crm t s =
      .error (.User (.Error_Undefined ())) s := by
  have level : (Register.PSTATE.get s.regs).EL = 0#2 := user
  simp only [RMR_EL1_SysRegWrite_f5cc0dff5c1c57d6, bind, EStateM.bind, readReg,
    PreSail.readReg_apply, pure, EStateM.pure, level, EL1, BitVec.reduceBEq, Bool.false_eq_true,
    ite_false]
  rfl

private theorem rmrEl2_el0 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (s : State)
    (user : s.regs.PSTATE.EL = 0#2) :
    RMR_EL2_SysRegWrite_fb0b01388c042301 el op0 op1 crn op2 crm t s =
      .error (.User (.Error_Undefined ())) s := by
  have level : (Register.PSTATE.get s.regs).EL = 0#2 := user
  simp only [RMR_EL2_SysRegWrite_fb0b01388c042301, bind, EStateM.bind, readReg,
    PreSail.readReg_apply, pure, EStateM.pure, level, EL1, EL2, BitVec.reduceBEq,
    Bool.false_eq_true, Bool.false_and, ite_false]
  rfl

private theorem rmrEl3_el0 (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (t : Int) (s : State)
    (user : s.regs.PSTATE.EL = 0#2) :
    RMR_EL3_SysRegWrite_d2303115883d7964 el op0 op1 crn op2 crm t s =
      .error (.User (.Error_Undefined ())) s := by
  have level : (Register.PSTATE.get s.regs).EL = 0#2 := user
  simp only [RMR_EL3_SysRegWrite_d2303115883d7964, bind, EStateM.bind, readReg,
    PreSail.readReg_apply, pure, EStateM.pure, level, EL3, BitVec.reduceBEq,
    Bool.false_eq_true, ite_false]
  rfl

private theorem rmrRoute1_el0 (el : BitVec 2) (t : Int) (s : State)
    (user : s.regs.PSTATE.EL = 0#2) :
    AArch64_AutoGen_SysRegWrite el 3#2 0#3 12#4 2#3 0#4 t s =
      .error (.User (.Error_Undefined ())) s := by
  have noWrite := rmrEl1_el0 el 3#2 0#3 12#4 2#3 0#4 t s user
  simp (config := {decide := true}) only [
    AArch64_AutoGen_SysRegWrite,
    AArch64_AutoGen_SysRegWrite__seg0, BitVec.reduceBEq, Bool.and_true, Bool.true_and,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_true,
    bind, EStateM.bind, pure, EStateM.pure, noWrite]

private theorem rmrRoute2_el0 (el : BitVec 2) (t : Int) (s : State)
    (user : s.regs.PSTATE.EL = 0#2) :
    AArch64_AutoGen_SysRegWrite el 3#2 4#3 12#4 2#3 0#4 t s =
      .error (.User (.Error_Undefined ())) s := by
  have noWrite := rmrEl2_el0 el 3#2 4#3 12#4 2#3 0#4 t s user
  simp (config := {decide := true}) only [
    AArch64_AutoGen_SysRegWrite,
    AArch64_AutoGen_SysRegWrite__seg0,
    AArch64_AutoGen_SysRegWrite__seg1, BitVec.reduceBEq, Bool.and_true, Bool.true_and,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_true,
    bind, EStateM.bind, pure, EStateM.pure, noWrite]

private theorem rmrRoute3_el0 (el : BitVec 2) (t : Int) (s : State)
    (user : s.regs.PSTATE.EL = 0#2) :
    AArch64_AutoGen_SysRegWrite el 3#2 6#3 12#4 2#3 0#4 t s =
      .error (.User (.Error_Undefined ())) s := by
  have noWrite := rmrEl3_el0 el 3#2 6#3 12#4 2#3 0#4 t s user
  simp (config := {decide := true}) only [
    AArch64_AutoGen_SysRegWrite,
    AArch64_AutoGen_SysRegWrite__seg0,
    AArch64_AutoGen_SysRegWrite__seg1,
    AArch64_AutoGen_SysRegWrite__seg2,
    AArch64_AutoGen_SysRegWrite__seg3,
    AArch64_AutoGen_SysRegWrite__seg4, BitVec.reduceBEq, Bool.and_true, Bool.true_and,
    Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false, ite_true,
    bind, EStateM.bind, pure, EStateM.pure, noWrite]

private def rawResetWrite (t : BitVec 5) (body : BitVec 2 → SailM Unit) : SailM Unit :=
  SailME.run do
    let _ ← ((do undefined_int_at (← occLabel 2897) ()) : SailME Unit Int)
    let v ← (X_read t.toNat 64 : SailM (BitVec 64))
    let _ ← PMUCounterMask ()
    let tmp ← ((do undefined_bitvector_at (← occLabel 2898) 64) : SailME Unit (BitVec 64))
    let _ ← ((do undefined_bool_at (← occLabel 2899) ()) : SailME Unit Bool)
    let v' ← (X_read t.toNat 64 : SailM (BitVec 64))
    let (restore, before) ← (if v != v' then
      (do
        let v₀ ← X_read t.toNat 64
        X_set t.toNat 64 v
        pure (true, v₀)) else pure (false, tmp) : SailME Unit (Bool × BitVec 64))
    let pst ← readReg Register.PSTATE
    body pst.EL
    let tail : SailME Unit Unit :=
      if BitVec.setWidth 1 (BitVec.join1 [BitVec.access v 1]) == 1#1 then
        (do TakeReset false; pure ())
      else pure ()
    if restore then (do X_set t.toNat 64 before; tail) else tail

private theorem writeRmr0_eq (t : BitVec 5) :
    AArch64_SysRegWrite 3 0 12 0 2 t.toNat =
      rawResetWrite t (fun el => AArch64_AutoGen_SysRegWrite el 3#2 0#3 12#4 2#3 0#4 t.toNat) := by
  have twelve : (BitVec.toNat (0xC#4)) = 12 := rfl
  simp only [AArch64_SysRegWrite, twelve, Int.reduceBEq, Int.reduceEq,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, pure_bind]
  rfl

private theorem writeRmr4_eq (t : BitVec 5) :
    AArch64_SysRegWrite 3 4 12 0 2 t.toNat =
      rawResetWrite t (fun el => AArch64_AutoGen_SysRegWrite el 3#2 4#3 12#4 2#3 0#4 t.toNat) := by
  have twelve : (BitVec.toNat (0xC#4)) = 12 := rfl
  simp only [AArch64_SysRegWrite, twelve, Int.reduceBEq, Int.reduceEq,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, pure_bind]
  rfl

private theorem writeRmr6_eq (t : BitVec 5) :
    AArch64_SysRegWrite 3 6 12 0 2 t.toNat =
      rawResetWrite t (fun el => AArch64_AutoGen_SysRegWrite el 3#2 6#3 12#4 2#3 0#4 t.toNat) := by
  have twelve : (BitVec.toNat (0xC#4)) = 12 := rfl
  simp only [AArch64_SysRegWrite, twelve, Int.reduceBEq, Int.reduceEq,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and,
    Bool.or_true, Bool.or_false, Bool.true_or, Bool.false_or,
    Bool.false_eq_true, ↓reduceIte, pure_bind]
  rfl

private theorem rawResetWrite_reject (t : BitVec 5) (body : BitVec 2 → SailM Unit)
    (s : State) (user : Debug.UserCtx s)
    (reject : ∀ u, u.regs.PSTATE.EL = 0#2 →
      body 0#2 u = .error (.User (.Error_Undefined ())) u) :
    rawResetWrite t body s = .error (.User (.Error_Undefined ()))
      (skipState ([2897] ++ pmuMaskSites s.regs ++ [2898, 2899]) s) := by
  let sites := pmuMaskSites s.regs
  obtain ⟨mask, hmask⟩ := pmuMask_run (bumpState 2897 s) user.el0 user.aarch64
    user.noAArch32Above user.aa64el0 user.pmuCounters
  change PMUCounterMask () (bumpState 2897 s) = .ok mask (skipState sites (bumpState 2897 s)) at hmask
  simp only [rawResetWrite, liftInt, liftBits, liftBool, enterLift]
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply, occLabel_run, PreSail.undefined_int_at,
    PreSail.chooseAt, pure, EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get,
    Regs.x_read64_total_spec _ _ t.isLt]
  rw [hmask]
  dsimp only
  let u := skipState sites (bumpState 2897 s)
  obtain ⟨v, hv⟩ := undef_pure (.bits 64) trivial (nextLabel 2898 u) (bumpState 2898 u)
  obtain ⟨b, hb⟩ := undef_pure .bool trivial (nextLabel 2899 (bumpState 2898 u)) (bumpState 2899 (bumpState 2898 u))
  simp only [IsaWitness.Std.Undef.run, u] at hv hb
  rw [hv]
  dsimp only
  rw [hb]
  dsimp only
  have hu : (bumpState 2899 (bumpState 2898 u)).regs = s.regs := skipState_regs sites _
  dsimp only [u] at hu
  simp only [hu, show (bumpState 2897 s).regs = s.regs from rfl, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte, exceptPureBind, Prod.fst]
  let after := bumpState 2899 (bumpState 2898 u)
  let tail : SailME Unit Unit :=
    if BitVec.setWidth 1 (BitVec.join1 [BitVec.access (rd64 t s.regs) 1]) == 1#1 then
      (do TakeReset false; pure ())
    else pure ()
  change SailME.run ((liftM (readReg Register.PSTATE) : SailME Unit ProcState) >>= fun pst =>
    (liftM (body pst.EL) : SailME Unit Unit) >>= fun _ => tail) after = _
  rw [enterLift]
  simp only [enterLift, Bind.bind, EStateM.bind, PreSail.readReg_apply, after, hu, pstate_get, user.el0]
  have final : skipState ([2897] ++ pmuMaskSites s.regs ++ [2898, 2899]) s = after := by
    simp only [skipState, after, u, sites, List.cons_append, List.nil_append, List.foldl_cons,
      List.foldl_append, List.foldl_nil]
  rw [final]
  change SailME.run ((liftM (body after.regs.PSTATE.EL) : SailME Unit Unit) >>= fun _ => tail) after = _
  rw [enterLift]
  have afterRegs : after.regs = s.regs := hu
  have stillEL0 : after.regs.PSTATE.EL = 0#2 := afterRegs.symm ▸ user.el0
  have denied := reject after stillEL0
  change EStateM.bind (body after.regs.PSTATE.EL) (fun _ => SailME.run tail) after = _
  simp only [stillEL0, EStateM.bind, denied]

private theorem sysRegWriteRmrEl1_el0 (t : BitVec 5) (s : State) (user : Debug.UserCtx s) :
    AArch64_SysRegWrite 3 0 12 0 2 t.toNat s = .error (.User (.Error_Undefined ()))
      (skipState ([2897] ++ pmuMaskSites s.regs ++ [2898, 2899]) s) := by
  rw [writeRmr0_eq]
  exact rawResetWrite_reject t _ s user (fun u hel => rmrRoute1_el0 0#2 t.toNat u hel)

private theorem sysRegWriteRmrEl2_el0 (t : BitVec 5) (s : State) (user : Debug.UserCtx s) :
    AArch64_SysRegWrite 3 4 12 0 2 t.toNat s = .error (.User (.Error_Undefined ()))
      (skipState ([2897] ++ pmuMaskSites s.regs ++ [2898, 2899]) s) := by
  rw [writeRmr4_eq]
  exact rawResetWrite_reject t _ s user (fun u hel => rmrRoute2_el0 0#2 t.toNat u hel)

private theorem sysRegWriteRmrEl3_el0 (t : BitVec 5) (s : State) (user : Debug.UserCtx s) :
    AArch64_SysRegWrite 3 6 12 0 2 t.toNat s = .error (.User (.Error_Undefined ()))
      (skipState ([2897] ++ pmuMaskSites s.regs ++ [2898, 2899]) s) := by
  rw [writeRmr6_eq]
  exact rawResetWrite_reject t _ s user (fun u hel => rmrRoute3_el0 0#2 t.toNat u hel)

/-- The only three MSR selectors accepted by the reset tail raise Undefined at EL0, with the register state unchanged
and the preceding choice occurrences advanced. -/
theorem sysRegWrite_resetSelectors_el0 (op1 : Int) (t : BitVec 5) (s : State)
    (user : Debug.UserCtx s) (selector : op1 = 0 ∨ op1 = 4 ∨ op1 = 6) :
    AArch64_SysRegWrite 3 op1 12 0 2 t.toNat s = .error (.User (.Error_Undefined ()))
      (skipState ([2897] ++ pmuMaskSites s.regs ++ [2898, 2899]) s) := by
  rcases selector with rfl | rfl | rfl
  · exact sysRegWriteRmrEl1_el0 t s user
  · exact sysRegWriteRmrEl2_el0 t s user
  · exact sysRegWriteRmrEl3_el0 t s user


end IsaWitness.Std.UserView.Decode
end
