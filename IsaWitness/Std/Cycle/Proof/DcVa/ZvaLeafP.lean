/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.Zva
public import IsaWitness.Std.Cycle.Proof.DcVa.Kit
public import IsaWitness.Std.Cycle.Proof.DcVa.KitStepsP
public import IsaWitness.Std.Cycle.Proof.DcVa.ZvaP
import all IsaWitness.Std.Cycle.Proof.DcVa.KitStepsP
import all IsaWitness.Std.Cycle.Proof.DcVa.KitIcP
import all IsaWitness.Std.Cycle.Proof.DcVa.KitDcP
import all IsaWitness.Std.Cycle.Proof.DcVa.KitDcHelpP
import all IsaWitness.Std.Cycle.Proof.DcVa.KitBaseP
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenStepP
import all IsaWitness.Std.Cycle.SysReg.Internal.Gen.S3SysGenP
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

/-! # The EL0 DC ZVA leaf in the census shape (SysInstrErrors item 6)

`DC_ZVA_SysOpsWrite` from every `ExecInvP` call state: the trap gates are driven by `dc_stepsP`, and
`AArch64_MemZero` is `memZero_runOK2P` (`DcVa.ZvaP`) under `DcZeroTranslateContractP` and `ZvaStoreFrame`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof.SysGen.DcVa
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem g_memZeroP (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (hZB : ∀ u, ExecInvW W sX u → ZeroBlockWellFormed u.regs)
    (hT : DcZeroTranslateContractP W sX) (hS : ZvaStoreFrame W sX) (regval : BitVec 64) :
    GP W sX (AArch64_MemZero regval .CacheType_Data) :=
  fun s hs => memZero_runOK2P hB hM hZB hT hS regval s hs

set_option hygiene false in
macro_rules | `(tactic| sys_stepP) => `(tactic| (ev_head AArch64_MemZero; exact g_memZeroP hB hM hZB hT hS _))

set_option maxHeartbeats 2000000 in
/-- `DC ZVA` from every census call state, under `DcZeroTranslateContractP` and the store frame. -/
theorem leaf_DC_ZVAP (hB : DataMemoryBacked sX)
    (hM : Mem.Store.MemPremises sX) (hZB : ∀ u, ExecInvW W sX u → ZeroBlockWellFormed u.regs)
    (hT : DcZeroTranslateContractP W sX) (hS : ZvaStoreFrame W sX)
    (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31) :
    GP W sX (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm t) := by
  unfold DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc
  dc_stepsP

end

end IsaWitness.Std.Cycle.Proof.SysGen.DcVa
