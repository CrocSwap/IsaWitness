/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.PcTrace
public import IsaWitness.ModelIface.Arch.Exception.Internal.BranchAddrCongr

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 (PC): frames for `AArch64_BranchAddr`'s read set (`baR`) along an observed entry. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

omit hMF in
/-- `baR` without the PSTATE fields (which the entry itself sets). -/
def xR (s : State) :=
  (s.regs.FeatureImpl, s.regs.bank_BitVec_64 .SCR_EL3, s.regs.bank_BitVec_32 .SCR,
      s.regs.bank_BitVec_64 .HCR_EL2,
   s.regs.bank_BitVec_64 .TCR_EL1, s.regs.bank_BitVec_64 .TCR_EL2, s.regs.bank_BitVec_64 .TCR_EL3)

source_projection_frame mz_xR : fun (el : BitVec 2) => MaybeZeroSVEUppers el using xR
source_projection_frame voBlock_xR : fun (el : BitVec 2) (off : Int) => voBlock el off using xR
source_projection_frame spsrBlock_xR : fun (el : BitVec 2) (rec : ExceptionRecord) =>
    spsrBlock el rec using xR
source_projection_frame seg4pre_xR : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (vo : Int) =>
  seg4pre el rec ret vo using xR
source_projection_frame head5_xR : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int)
  (spsr : BitVec 64) => head5 el rec ret off false false vo spsr using xR
source_projection_frame p5A_baR : p5A using baR
source_projection_frame nmi_baR : fun (el : BitVec 2) => nmiCond el using baR
source_projection_frame p5N_baR : fun (b : Bool) => p5N b using baR
source_projection_frame p5M_baR : fun (f : Bool) => p5M f using baR
source_projection_frame pan_baR : panCond using baR
source_projection_frame p5P_baR : fun (b : Bool) => p5P b using baR
source_projection_frame pstateTail_baR : pstateTail using baR
source_projection_frame vbar1_baR : VBAR_read__1 () using baR
source_projection_frame hint_baR : fun (bt : BranchType) => Hint_Branch bt using baR
source_projection_frame branchAddr_rmte : fun (va : BitVec 64) (el : BitVec 2) =>
    AArch64_BranchAddr va el using rmte

end IsaWitness.Std.Exception
