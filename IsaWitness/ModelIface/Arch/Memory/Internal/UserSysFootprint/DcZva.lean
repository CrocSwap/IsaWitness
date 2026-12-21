/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintCore
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.UserSysFootprint.Shared
public import IsaWitness.ModelIface.Arch.Memory.Internal.UserSysFootprint.Leaf.Csa
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Translate
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.AArch64_CheckTag
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.AArch64_TagCheckFault
public import
  IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.HandleExternalWriteAbort
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintFrames.Leaf.PhysMemWrite
public import IsaWitness.ModelIface.Arch.Memory.Internal.CallFootprintExtraFrames.SystemAccessTrap

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Core IsaWitness.Std.Mem.CallFootprintCore
    IsaWitness.Std.Mem.CallFootprintFrames
open IsaWitness.Std.Mem.CallFootprintExtraFrames IsaWitness.Std.Mem.HintFootprint
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.Mem.UserSysFootprint

omit hMF in
private theorem mem_sub_userSys : ∀ w ∈ memCallWrites, w ∈ userSysWrites := fun _ hw =>
  List.mem_append_left _ (List.mem_append_left _ hw)

theorem translate_us (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int) :
    ObservationFrame.Preserves userSysOutside (AArch64_TranslateAddress va acc aligned size) :=
  outside_mono mem_sub_userSys (translate_outside va acc aligned size)

theorem abort_us (va : BitVec 64) (f : FaultRecord) :
    ObservationFrame.Preserves userSysOutside (AArch64_Abort va f) :=
  outside_mono mem_sub_userSys (abort_outside va f)

theorem systemAccessTrap_us (el : BitVec 2) (ec : Int) :
    ObservationFrame.Preserves userSysOutside (AArch64_SystemAccessTrap el ec) :=
  outside_mono mem_sub_userSys (systemAccessTrap_outside el ec)

theorem a64CheckTag_us (x0 : AddressDescriptor) (x1 : AccessDescriptor) (x2 : BitVec 4) :
    ObservationFrame.Preserves userSysOutside (AArch64_CheckTag x0 x1 x2) :=
  outside_mono mem_sub_userSys (a64CheckTag_outside x0 x1 x2)

theorem a64TagCheckFault_us (x0 : BitVec 64) (x1 : AccessDescriptor) :
    ObservationFrame.Preserves userSysOutside (AArch64_TagCheckFault x0 x1) :=
  outside_mono mem_sub_userSys (a64TagCheckFault_outside x0 x1)

theorem handleExternalWriteAbort_us (x0 : PhysMemRetStatus) (x1 : AddressDescriptor) (x2 : Int)
    (x3 : AccessDescriptor) :
    ObservationFrame.Preserves userSysOutside (HandleExternalWriteAbort x0 x1 x2 x3) :=
  outside_mono mem_sub_userSys (handleExternalWriteAbort_outside x0 x1 x2 x3)

theorem physMemWrite_us (x0 : AddressDescriptor) (size : Nat) (x2 : AccessDescriptor)
    (x3 : Option ArmFull.TranslationInfo) (x4 : BitVec (8 * size)) :
    ObservationFrame.Preserves userSysOutside (PhysMemWrite x0 size x2 x3 x4) :=
  outside_mono mem_sub_userSys (physMemWrite_outside x0 size x2 x3 x4)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.Mem.UserSysFootprint.translate_us,IsaWitness.Std.Mem.UserSysFootprint.abort_us\
    ,IsaWitness.Std.Mem.UserSysFootprint.systemAccessTrap_us,IsaWitness.Std.Mem.UserSysFootprint.a\
    64CheckTag_us,IsaWitness.Std.Mem.UserSysFootprint.a64TagCheckFault_us,IsaWitness.Std.Mem.UserS\
    ysFootprint.handleExternalWriteAbort_us,IsaWitness.Std.Mem.UserSysFootprint.physMemWrite_us,Is\
    aWitness.Std.Mem.UserSysFootprint.us_brbe,IsaWitness.Std.Mem.UserSysFootprint.us_restoreTx,Isa\
    Witness.Std.Mem.UserSysFootprint.us_hintBranch,IsaWitness.Std.Mem.UserSysFootprint.us_branchAd\
    dr,IsaWitness.Std.Mem.UserSysFootprint.us_spe,IsaWitness.Std.Mem.UserSysFootprint.us_branchTo,\
    IsaWitness.Std.Mem.UserSysFootprint.us_xset,IsaWitness.Std.Mem.UserSysFootprint.us_failTx1,Isa\
    Witness.Std.Mem.UserSysFootprint.us_failTx,IsaWitness.Std.Mem.UserSysFootprint.us_cts,IsaWitne\
    ss.Std.Mem.UserSysFootprint.us_csa,IsaWitness.Std.Mem.UserSysFootprint.takeException_us,IsaWit\
    ness.Std.Mem.HintFootprint.writeReg_bBitVec_1,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBi\
    tVec_128,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_56,IsaWitness.Std.Mem.UserSysFoo\
    tprint.writeReg_bBitVec_16,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bBitVec_4,IsaWitness.S\
    td.Mem.UserSysFootprint.writeReg_bVector_BitVec_64_16,IsaWitness.Std.Mem.UserSysFootprint.writ\
    eReg_bVector_BitVec_64_4,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_64_7,IsaW\
    itness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_32_16,IsaWitness.Std.Mem.UserSysFootpr\
    int.writeReg_bVector_BitVec_32_4,IsaWitness.Std.Mem.UserSysFootprint.writeReg_bVector_BitVec_3\
    2_31,IsaWitness.Std.Mem.UserSysFootprint.writeReg_fZT0,IsaWitness.Std.Mem.CallFootprintCore.oc\
    cLabel_outside,IsaWitness.Std.Mem.CallFootprintCore.writeReg_gpr,IsaWitness.Std.Mem.CallFootpr\
    intCore.writeReg_PSTATE,IsaWitness.Std.Mem.CallFootprintCore.writeReg_Z,IsaWitness.Std.Mem.Cal\
    lFootprintCore.writeReg_P,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_2,IsaWitness.S\
    td.Mem.CallFootprintCore.writeReg_bBitVec_8,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBit\
    Vec_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bBitVec_64,IsaWitness.Std.Mem.CallFootpri\
    ntCore.writeReg_bBool,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bInt,IsaWitness.Std.Mem.Ca\
    llFootprintCore.writeReg_bOption_InterruptID,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVe\
    ctor_BitVec_64_32,IsaWitness.Std.Mem.CallFootprintCore.writeReg_bVector_BitVec_64_64,IsaWitnes\
    s.Std.Mem.CallFootprintCore.writeReg_bVector_Bool_32,IsaWitness.Std.Mem.CallFootprintCore.writ\
    eReg_BTypeNext,IsaWitness.Std.Mem.CallFootprintCore.writeReg_Branchtypetaken,IsaWitness.Std.Me\
    m.CallFootprintCore.writeReg_FPCR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_FPSR,IsaWitnes\
    s.Std.Mem.CallFootprintCore.writeReg_PMUEventAccumulator,IsaWitness.Std.Mem.CallFootprintCore.\
    writeReg_RC,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SPESampleOpType,IsaWitness.Std.Mem.C\
    allFootprintCore.writeReg_SP_EL0,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_EL1,IsaWitne\
    ss.Std.Mem.CallFootprintCore.writeReg_SP_EL2,IsaWitness.Std.Mem.CallFootprintCore.writeReg_SP_\
    EL3,IsaWitness.Std.Mem.CallFootprintCore.writeReg_TSTATE,IsaWitness.Std.Mem.CallFootprintCore.\
    writeReg_FFR,IsaWitness.Std.Mem.CallFootprintCore.writeReg_PC,IsaWitness.Std.Mem.CallFootprint\
    Core.writeReg_ZA,IsaWitness.Std.Mem.CallFootprintCore.writeReg_BranchTaken" in
source_projection_frame memZero_us :
  (fun (regval : BitVec 64) (cachetype : CacheType) => AArch64_MemZero regval cachetype)
  using userSysOutside

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option isawitness.sourceFrame.projectionFacts
    "IsaWitness.Std.Mem.UserSysFootprint.memZero_us,IsaWitness.Std.Mem.UserSysFootprint.systemAcce\
    ssTrap_us,IsaWitness.Std.Mem.UserSysFootprint.takeException_us,IsaWitness.Std.Mem.CallFootprin\
    tCore.occLabel_outside" in
source_projection_frame dcZvaWrite_us :
  (fun (el : BitVec 2) (op0 : BitVec 2) (op1 : BitVec 3) (CRn : BitVec 4) (op2 : BitVec 3)
      (CRm : BitVec 4) (t : Int) =>
    DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 CRn op2 CRm t) using userSysOutside

omit hMF in
private theorem preserves_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : ObservationFrame.Preserves userSysOutside m)
    (hk : ∀ a, ObservationFrame.Preserves userSysOutside (k a)) :
    ObservationFrame.Preserves userSysOutside (m >>= k) := by
  intro s
  have h1 := hm s
  cases h : m s with
  | ok a t =>
    simp only [bind, EStateM.bind, h]
    exact (hk a t).trans (by simpa [h, ObservationFrame.stateOf] using h1)
  | error e t =>
    simpa [bind, EStateM.bind, h, ObservationFrame.stateOf] using h1

omit hMF in
set_option maxRecDepth 8192 in
private theorem sysOpsWrite_dcZva (el : BitVec 2) (t : Int) :
    AArch64_AutoGen_SysOpsWrite el (integer_subrange (↑(1 : Nat)) 1 0)
      (integer_subrange (↑(3 : Nat)) 2 0)
      (integer_subrange (↑(7 : Nat)) 3 0) (integer_subrange (↑(1 : Nat)) 2 0)
      (integer_subrange (↑(4 : Nat)) 3 0) t =
    DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el (integer_subrange (↑(1 : Nat)) 1 0)
      (integer_subrange (↑(3 : Nat)) 2 0)
      (integer_subrange (↑(7 : Nat)) 3 0) (integer_subrange (↑(1 : Nat)) 2 0)
      (integer_subrange (↑(4 : Nat)) 3 0) t := by
  rfl

theorem dcZva_outside (t : BitVec 5) :
    ObservationFrame.Preserves userSysOutside (UserSysOp.dcZva t).run := by
  unfold UserSysOp.run execute_aarch64_instrs_system_sysops AArch64_SysInstr
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact preserves_bind (us_csa 1#2 3#3 7#4 4#4 1#3 t 0#1) fun _ =>
    preserves_bind (fun _ => rfl) fun ps => by
      rw [sysOpsWrite_dcZva]
      exact dcZvaWrite_us ps.EL _ _ _ _ _ _

end IsaWitness.Std.Mem.UserSysFootprint
