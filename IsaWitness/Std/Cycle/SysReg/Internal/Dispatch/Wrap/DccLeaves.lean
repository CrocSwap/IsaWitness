/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.DccRdTdcc
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Wrap.DccRdTdcc
import all IsaWitness.Std.Cycle.Proof.S3UserSysRegBase
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysPmuMask
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.DbgdtrWTdcc
import all IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.DbgdtrWTdcc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysSeedsExc
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysQB
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenHelpers
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenMdselr
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenSecState
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysCacheConfig
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenPre2
public import IsaWitness.Std.Cycle.SysReg.Internal.Dispatch.Defs
import all IsaWitness.Std.Arch.Exception.Internal.Run
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Proof.S3ExcCallsTransport

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- `MRS` of the EL0 debug-comms encoding `(2,3,0,4,0)` under `TdccOnAt`: the dispatcher traps, so the RXfull /
`EDSCR` post-processing never runs. -/
public theorem wrapRead_crn0_op2_p3_c4_o0 {W : Footprint} {sX : State} (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (_hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX)
    (_hP : PerfOffAt W sX) (_hS : SpmOffAt W sX) (hD : TdccOnAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (_hAG : ∀ el : BitVec 2, GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hk : crn = 0) (hv : op0 = 2) (hw : op1 = 3) (hq : crm = 4) (hz : op2 = 0) :
    GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  subst hk hv hw hq hz
  unfold _root_.ArmFull.Functions.AArch64_SysRegRead
  simp (config := { decide := true }) only [Int.cast_ofNat_Int, Int.reduceBEq, BitVec.reduceToNat, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_false, Bool.false_or, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine g_runSME ?_
  have hn : t.toNat < 2^5 := by omega
  have he : t = ((BitVec.ofNat 5 t.toNat).toNat : Int) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
  have hX : Ps W sX (X_read t 64) := he.symm ▸ ps_x_read64 W sX (BitVec.ofNat 5 t.toNat)
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_bind_same (ge_monadLift (g_of_ps hX)) (fun _ => ?_) (fun _ h => le_execW h)
  refine ge_bind_same (ge_monadLift (g_of_ps (ps_readReg _))) (fun ps => ?_) (fun _ h => le_execW h)
  refine ge_bind (Is := fun _ => False) (ge_monadLift ?_) (fun _ _ h => h.elim) (fun _ h => h.elim)
  · change G _ _ _ _ (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead ps.EL 2#2 3#3 0#4 0#3 4#4 t)
    simp only [AArch64_AutoGen_SysRegRead,
      AArch64_AutoGen_SysRegRead__seg0, AArch64_AutoGen_SysRegRead__seg1,
      AArch64_AutoGen_SysRegRead__seg2, AArch64_AutoGen_SysRegRead__seg3,
      AArch64_AutoGen_SysRegRead__seg4, AArch64_AutoGen_SysRegRead__seg5,
      AArch64_AutoGen_SysRegRead__seg6, AArch64_AutoGen_SysRegRead__seg7,
      AArch64_AutoGen_SysRegRead__seg8, BitVec.reduceBEq, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, Bool.true_and, ↓reduceIte, pure_bind]
    refine g_bind (Is := fun _ => False) (g_bind (Is := fun _ => False) ?_ (fun _ _ h => h.elim)) (fun _ _ h => h.elim)
    exact noOk_tdcc_DBGDTR_EL0_SysRegRead hFp ha64 _hd hT hD _ _ _ _ _ _ _

/-- `MRS` of the EL0 debug-comms encoding `(2,3,0,5,0)` under `TdccOnAt`: the dispatcher traps, so the RXfull /
`EDSCR` post-processing never runs. -/
public theorem wrapRead_crn0_op2_p3_c5_o0 {W : Footprint} {sX : State} (hFp : WriteFpOK W)
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (_hd : List.Pairwise Exception.Disj W) (hT : EL3SysTrapsAt W sX)
    (_hP : PerfOffAt W sX) (_hS : SpmOffAt W sX) (hD : TdccOnAt W sX)
    (op0 op1 crn crm op2 t : Int) (ht : 0 ≤ t ∧ t ≤ 31)
    (_hAG : ∀ el : BitVec 2, GT W sX (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead el (integer_subrange op0 1 0)
      (integer_subrange op1 2 0) (integer_subrange crn 3 0) (integer_subrange op2 2 0) (integer_subrange crm 3 0) t))
    (hk : crn = 0) (hv : op0 = 2) (hw : op1 = 3) (hq : crm = 5) (hz : op2 = 0) :
    GT W sX (_root_.ArmFull.Functions.AArch64_SysRegRead op0 op1 crn crm op2 t) := by
  subst hk hv hw hq hz
  unfold _root_.ArmFull.Functions.AArch64_SysRegRead
  simp (config := { decide := true }) only [Int.cast_ofNat_Int, Int.reduceBEq, BitVec.reduceToNat, Bool.and_false, Bool.false_and, Bool.and_true, Bool.true_and, Bool.or_false, Bool.false_or, pure_bind, Bool.false_eq_true, ↓reduceIte]
  refine g_runSME ?_
  have hn : t.toNat < 2^5 := by omega
  have he : t = ((BitVec.ofNat 5 t.toNat).toNat : Int) := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]; omega
  have hX : Ps W sX (X_read t 64) := he.symm ▸ ps_x_read64 W sX (BitVec.ofNat 5 t.toNat)
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_bind_same ?_ (fun _ => ?_) (fun _ h => le_execW h)
  · sys_steps
  refine ge_bind_same (ge_monadLift (g_of_ps hX)) (fun _ => ?_) (fun _ h => le_execW h)
  refine ge_bind_same (ge_monadLift (g_of_ps (ps_readReg _))) (fun ps => ?_) (fun _ h => le_execW h)
  refine ge_bind (Is := fun _ => False) (ge_monadLift ?_) (fun _ _ h => h.elim) (fun _ h => h.elim)
  · change G _ _ _ _ (_root_.ArmFull.Functions.AArch64_AutoGen_SysRegRead ps.EL 2#2 3#3 0#4 0#3 5#4 t)
    simp only [AArch64_AutoGen_SysRegRead,
      AArch64_AutoGen_SysRegRead__seg0, AArch64_AutoGen_SysRegRead__seg1,
      AArch64_AutoGen_SysRegRead__seg2, AArch64_AutoGen_SysRegRead__seg3,
      AArch64_AutoGen_SysRegRead__seg4, AArch64_AutoGen_SysRegRead__seg5,
      AArch64_AutoGen_SysRegRead__seg6, AArch64_AutoGen_SysRegRead__seg7,
      AArch64_AutoGen_SysRegRead__seg8, BitVec.reduceBEq, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, Bool.true_and, ↓reduceIte, pure_bind]
    refine g_bind (Is := fun _ => False) (g_bind (Is := fun _ => False) ?_ (fun _ _ h => h.elim)) (fun _ _ h => h.elim)
    exact noOk_tdcc_DBGDTRRX_EL0_SysRegRead hFp ha64 _hd hT hD _ _ _ _ _ _ _

end IsaWitness.Std.Cycle.Proof.SysGen
