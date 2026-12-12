/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Bind
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre3
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsReadSelection
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MrsReadSelection

/-! Decision 152: the `CCSIDR_EL1` / `CCSIDR2_EL1` read handlers never return normally at EL0 (they trap to EL1/EL2
under `FEAT_IDST`, else raise `Undefined`). Stated as `G` with normal-end post `False`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

/-- `AArch64_SystemAccessTrap` on an EL0-reachable class always ends in `ExceptionTaken`: any normal-end post. -/
theorem g_systemAccessTrap_any {Is Iw : State → Prop} (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (target : BitVec 2) (ec : Int) (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24)
    (hTarget : ∀ u, ExecInvW W sX u → target = 1#2 ∨ (target = 2#2 ∧ (Regime.el2Enabled u).1 = true)) :
    G (ExecInvW W sX) Is Iw (ExcTakenDone W sX) (AArch64_SystemAccessTrap target ec) := fun u hu => by
  have hEW := (execInv_iff.1 (execInvW_iff.1 hu).1).1
  have hT := hTarget u hu
  have hel : target = 1#2 ∨ target = 2#2 := hT.elim Or.inl (fun h2 => Or.inr h2.1)
  obtain ⟨tE, rec, hrun, hEp, _, hNoFar, hRec, _, hEdscr⟩ :=
    systemAccessTrap_call_from_s target ec u hEW.1 hEW.2.1.1 (encNeT16_of_execInvW hu) hEc hT
  rw [hrun]
  exact runOK2_taken (excTakenDone_of_receipt hW ha64 hu hel hEp hNoFar hRec hEdscr)

/-- `Undefined` at the unchanged state: any normal-end post. -/
theorem g_throwUndef_any {α : Type} {Is : State → Prop} :
    G (ExecInvW W sX) Is (ExecW sX) (ExcTakenDone W sX) (sailThrow (exception.Error_Undefined ()) : SailM α) := fun s hs =>
  (ps_throw (W := W) (sX := sX) (α := α) (exception.Error_Undefined ()) (by decide)) s hs

set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic|
  (ev_head AArch64_SystemAccessTrap; refine g_systemAccessTrap_any hFp ha64 _ _ ?_ ?_ <;> first | decide | sys_trap_side))
macro_rules | `(tactic| sys_step) => `(tactic| exact g_throwUndef_any)

set_option maxHeartbeats 2000000 in
theorem noOk_CCSIDR_EL1 (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hWd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (CCSIDR_EL1_SysRegRead_5f1582fb2f446af0 el op0 op1 CRn op2 CRm t) := by
  unfold CCSIDR_EL1_SysRegRead_5f1582fb2f446af0
  sys_steps

set_option maxHeartbeats 2000000 in
theorem noOk_CCSIDR2_EL1 (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hWd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (CCSIDR2_EL1_SysRegRead_7161997c851583ee el op0 op1 CRn op2 CRm t) := by
  unfold CCSIDR2_EL1_SysRegRead_7161997c851583ee
  sys_steps

set_option maxRecDepth 16000 in
/-- At the `CCSIDR_EL1` / `CCSIDR2_EL1` encodings the read dispatcher never returns normally from a strong state. -/
theorem noOk_autoGenRead_ccsidr (ctx : SysRegCtx W sX) (el : BitVec 2) (op2 : BitVec 3) (h2 : op2 = 0#3 ∨ op2 = 2#3)
    (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (AArch64_AutoGen_SysRegRead el 3#2 1#3 0#4 op2 0#4 t) := by
  rw [IsaWitness.Std.UserView.Decode.MrsDispatch.dispatch_eq]
  rcases h2 with rfl | rfl
  · rw [show IsaWitness.Std.UserView.Decode.MrsDispatch.selectedHandler 3#2 1#3 0#4 0#3 0#4 =
        some CCSIDR_EL1_SysRegRead_5f1582fb2f446af0 from rfl]
    exact noOk_CCSIDR_EL1 ctx.fp ctx.a64 ctx.wd ctx.t3 el 3#2 1#3 0#4 0#3 0#4 t
  · rw [show IsaWitness.Std.UserView.Decode.MrsDispatch.selectedHandler 3#2 1#3 0#4 2#3 0#4 =
        some CCSIDR2_EL1_SysRegRead_7161997c851583ee from rfl]
    exact noOk_CCSIDR2_EL1 ctx.fp ctx.a64 ctx.wd ctx.t3 el 3#2 1#3 0#4 2#3 0#4 t

/-- The read dispatcher's bind rule with the `CCSIDR` cut (decision 152): the code after the call may assume the
encoding is not `CCSIDR_EL1` / `CCSIDR2_EL1` (stated as `AArch64_SysRegRead`'s own test), since there the dispatcher
never returns normally at EL0. -/
theorem ge_sysRegRead_autoGen_bind_cc {ε β : Type} (ctx : SysRegCtx W sX) (hOpen : OpenRootsOK W sX)
    (hUnalloc : UnallocOK W sX) (el : BitVec 2) (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    {k : Unit → SailME ε β}
    (hk : ∀ v, ¬ (((((((op0 == 3) && (crn == 0)) && (op1 == 1)) && ((op2 == 0) || (op2 == 2))) && (crm == 0)) : Bool)
        = true) → GE (ExecW sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (k v)) :
    GE (ExecInvW W sX) (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
      (monadLift (AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0) (integer_subrange op1 2 0)
        (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t) >>= k) := by
  by_cases hc : (((((((op0 == 3) && (crn == 0)) && (op1 == 1)) && ((op2 == 0) || (op2 == 2))) && (crm == 0)) : Bool)
      = true)
  · simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, h2⟩, rfl⟩ := hc
    have h2' : integer_subrange op2 2 0 = 0#3 ∨ integer_subrange op2 2 0 = 2#3 := by
      rcases h2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    have e0 : integer_subrange (3 : Int) 1 0 = 3#2 := rfl
    have e1 : integer_subrange (1 : Int) 2 0 = 1#3 := rfl
    have e2 : integer_subrange (0 : Int) 3 0 = 0#4 := rfl
    rw [e0, e1, e2]
    exact ge_bind (ge_monadLift (noOk_autoGenRead_ccsidr ctx el _ h2' t)) (fun _ _ h => h.elim) (fun _ h => h.elim)
  · exact ge_bind (ge_monadLift (okT.ArmFull.Functions.AArch64_AutoGen_SysRegRead ctx hOpen hUnalloc el _ _ _ _ _ t ht))
      (fun v => hk v hc) (fun _ h => h)

end
end IsaWitness.Std.Cycle.Proof.SysGen
