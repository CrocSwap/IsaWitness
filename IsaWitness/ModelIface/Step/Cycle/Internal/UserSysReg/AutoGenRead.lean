/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegKit
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegRead00
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegRead01
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegRead02
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegRead03
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegRead04
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegRead05
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegRead06
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegRead07
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegRead08
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.SegRead09

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.AutoGenRead
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]

theorem autoGen_sysRegRead_gt {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E)
    (hd : ∀ s, ExecInvW W sX s → DebugResourcesWellFormed s.regs)
    (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3)
    (CRn : BitVec 4) (op2 : BitVec 3) (CRm : BitVec 4) (t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31)
    (hUnalloc : GT W sX E
      (AArch64_UnallocatedSysRegAccess op0 op1 CRn op2 CRm true t)) :
    GT W sX E (AArch64_AutoGen_SysRegRead el op0 op1 CRn op2 CRm t) := by
  unfold AArch64_AutoGen_SysRegRead
  exact seg_chain (SegRead00.segRead00_ok ctx el op0 op1 CRn op2 CRm t ht) <|
    seg_chain (SegRead01.segRead01_ok ctx hd el op0 op1 CRn op2 CRm t ht) <|
    seg_chain (SegRead02.segRead02_ok ctx el op0 op1 CRn op2 CRm t ht) <|
    seg_chain (SegRead03.segRead03_ok ctx el op0 op1 CRn op2 CRm t ht) <|
    seg_chain (SegRead04.segRead04_ok ctx el op0 op1 CRn op2 CRm t ht) <|
    seg_chain (SegRead05.segRead05_ok ctx el op0 op1 CRn op2 CRm t ht) <|
    seg_chain (SegRead06.segRead06_ok ctx hd el op0 op1 CRn op2 CRm t ht) <|
    seg_chain (SegRead07.segRead07_ok ctx el op0 op1 CRn op2 CRm t ht) <|
    seg_chain (SegRead08.segRead08_ok ctx el op0 op1 CRn op2 CRm t ht) <|
    SegRead09.segRead09_ok ctx el op0 op1 CRn op2 CRm t ht hUnalloc

end IsaWitness.ModelIface.Step.SysReg.Projected.AutoGenRead
