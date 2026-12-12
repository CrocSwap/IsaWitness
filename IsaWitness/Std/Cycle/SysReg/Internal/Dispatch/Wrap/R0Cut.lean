/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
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


variable {W : Footprint} {sX : State}

/-- `AArch64_SystemAccessTrap` on an EL0-reachable class always ends in `ExceptionTaken`: any normal-end post. -/
private theorem ccTrap {Is Iw : State → Prop} (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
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
private theorem ccUndef {α : Type} {Is : State → Prop} :
    G (ExecInvW W sX) Is (ExecW sX) (ExcTakenDone W sX) (sailThrow (exception.Error_Undefined ()) : SailM α) := fun s hs =>
  (ps_throw (W := W) (sX := sX) (α := α) (exception.Error_Undefined ()) (by decide)) s hs

set_option hygiene false in
local macro_rules | `(tactic| sys_step) => `(tactic|
  (ev_head AArch64_SystemAccessTrap; refine ccTrap hFp ha64 _ _ ?_ ?_ <;> first | decide | sys_trap_side))
local macro_rules | `(tactic| sys_step) => `(tactic| exact ccUndef)

set_option maxHeartbeats 2000000 in
private theorem ccNoOk_CCSIDR_EL1 (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hWd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (CCSIDR_EL1_SysRegRead_5f1582fb2f446af0 el op0 op1 CRn op2 CRm t) := by
  unfold CCSIDR_EL1_SysRegRead_5f1582fb2f446af0
  sys_steps

set_option maxHeartbeats 2000000 in
private theorem ccNoOk_CCSIDR2_EL1 (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hWd : W.Pairwise Exception.Disj)
    (hT : EL3SysTrapsAt W sX) (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
    (CRm : BitVec 4) (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (CCSIDR2_EL1_SysRegRead_7161997c851583ee el op0 op1 CRn op2 CRm t) := by
  unfold CCSIDR2_EL1_SysRegRead_7161997c851583ee
  sys_steps

set_option maxRecDepth 16000 in
/-- At the `CCSIDR_EL1` / `CCSIDR2_EL1` encodings the read dispatcher never returns normally from a strong state. -/
public theorem read0_ccsidr (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hd : W.Pairwise Exception.Disj) (hT : EL3SysTrapsAt W sX) (el : BitVec 2) (op2 : BitVec 3) (h2 : op2 = 0#3 ∨ op2 = 2#3)
    (t : Int) :
    G (ExecInvW W sX) (fun _ => False) (ExecW sX) (ExcTakenDone W sX)
      (AArch64_AutoGen_SysRegRead el 3#2 1#3 0#4 op2 0#4 t) := by
  rw [IsaWitness.Std.UserView.Decode.MrsDispatch.dispatch_eq]
  rcases h2 with rfl | rfl
  · rw [show IsaWitness.Std.UserView.Decode.MrsDispatch.selectedHandler 3#2 1#3 0#4 0#3 0#4 =
        some CCSIDR_EL1_SysRegRead_5f1582fb2f446af0 from rfl]
    exact ccNoOk_CCSIDR_EL1 hFp ha64 hd hT el 3#2 1#3 0#4 0#3 0#4 t
  · rw [show IsaWitness.Std.UserView.Decode.MrsDispatch.selectedHandler 3#2 1#3 0#4 2#3 0#4 =
        some CCSIDR2_EL1_SysRegRead_7161997c851583ee from rfl]
    exact ccNoOk_CCSIDR2_EL1 hFp ha64 hd hT el 3#2 1#3 0#4 2#3 0#4 t
end IsaWitness.Std.Cycle.Proof.SysGen
