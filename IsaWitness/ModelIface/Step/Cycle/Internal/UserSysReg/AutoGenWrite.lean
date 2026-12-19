/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWriteKit
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWrite00
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWrite01
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWrite02
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWrite03
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWrite04
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWrite05
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWrite06
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegWrite07

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.AutoGenWrite
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3SysRegW.Facts03A]
  [IsaWitness.ModelIface.Step.S3SysRegW.Facts03B]

theorem autoGen_sysRegWrite_gt {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E) (ex : SysRegWriteExtra W sX)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31)
    (hUnalloc : GT W sX E
      (AArch64_UnallocatedSysRegAccess op0 op1 CRn op2 CRm false t)) :
    GT W sX E (AArch64_AutoGen_SysRegWrite el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegWrite
  exact seg_chain (SegWrite00.segWrite00_ok ctx ex el op0 op1 CRn op2 CRm t ht) <|
    seg_chain (SegWrite01.segWrite01_ok ctx ex el op0 op1 CRn op2 CRm t ht) <|
    seg_chain (SegWrite02.segWrite02_ok ctx ex el op0 op1 CRn op2 CRm t ht) <|
    seg_chain (SegWrite03.segWrite03_ok ctx ex el op0 op1 CRn op2 CRm t ht) <|
    seg_chain (SegWrite04.segWrite04_ok ctx ex el op0 op1 CRn op2 CRm t ht) <|
    seg_chain (SegWrite05.segWrite05_ok ctx ex el op0 op1 CRn op2 CRm t ht) <|
    seg_chain (SegWrite06.segWrite06_ok ctx ex el op0 op1 CRn op2 CRm t ht) <|
    SegWrite07.segWrite07_ok ctx ex el op0 op1 CRn op2 CRm t ht hUnalloc

end IsaWitness.ModelIface.Step.SysReg.Projected.AutoGenWrite
