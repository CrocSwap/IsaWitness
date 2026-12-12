/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.Zva
public import IsaWitness.Std.Cycle.Proof.DcVa.Kit
public import IsaWitness.Std.Cycle.Proof.S3SysCalls
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenArmPS
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenRun
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenProbe
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Cycle.Proof.DcVa.Kit
import all IsaWitness.Std.Cycle.Proof.S3SysCalls
import IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import IsaWitness.Std.Cycle.Proof.S3PacKeyed
import IsaWitness.Std.Cycle.Proof.S3ReadyExec
import IsaWitness.Std.Cycle.Proof.S3PartTaken

/-! # The EL0 DC ZVA leaf (decisions 195, 264)

`DC_ZVA_SysOpsWrite` from every strong call state: its trap gates are driven by `dc_steps` (the DC/IC leaf
driver), and `AArch64_MemZero` is `memZero_runOK2` (`DcVa.Zva`) under `DcZeroTranslateContract` and `ZvaStoreFrame`.
`zva_sysLeafOK` puts it in the gap's `SysLeafOK` shape from the gap context. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

variable {W : Footprint} {sX : State}

theorem g_memZero (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (hZB : ∀ u, ExecInvW W sX u → ZeroBlockWellFormed u.regs)
    (hT : DcZeroTranslateContract W sX) (hS : ZvaStoreFrame W sX) (regval : BitVec 64) :
    G (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (AArch64_MemZero regval .CacheType_Data) :=
  fun s hs => memZero_runOK2 hFp ha64 hB hM hZB hT hS regval s hs

set_option hygiene false in
macro_rules | `(tactic| sys_step) => `(tactic| (ev_head AArch64_MemZero; exact g_memZero hFp ha64 hB hM hZB hT hS _))

set_option maxHeartbeats 2000000 in
/-- `DC ZVA` from every strong call state, under the DCZero translation contract and the store frame. -/
theorem leaf_DC_ZVA (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (hZB : ∀ u, ExecInvW W sX u → ZeroBlockWellFormed u.regs)
    (hT : DcZeroTranslateContract W sX) (hS : ZvaStoreFrame W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    G (ExecInvW W sX) (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm t) := by
  unfold DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc
  dc_steps

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa

namespace IsaWitness.Std.Cycle.Proof.DcVa
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

/-- **The EL0 DC ZVA leaf (decisions 195, 264)**, in the gap's `SysLeafOK` shape, from the gap context and the two
named premises. -/
theorem zva_sysLeafOK (hC : GapCtx W sX) (hFp : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1)
    (hT : DcZeroTranslateContract W sX) (hS : ZvaStoreFrame W sX) :
    SysLeafOK W sX DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc := by
  have hB := dataMemoryBacked_of_gapCtx hC
  obtain ⟨_, _, _, _, _, _, _, H, hReach⟩ := hC.reach
  have hM := memPremises_reachExec H hReach H.memCfg
  unfold SysLeafOK
  intro el op0 op1 crn op2 crm t ht s hs
  exact runOK2_weaken_taken (fun _ => callTaken_of_done)
    (SysGen.DcVa.leaf_DC_ZVA hFp ha64 hB hM (fun _ hu => zeroBlock_of_gapCtx hC hu) hT hS
      el op0 op1 crn op2 crm t ht s hs)

end

end IsaWitness.Std.Cycle.Proof.DcVa
