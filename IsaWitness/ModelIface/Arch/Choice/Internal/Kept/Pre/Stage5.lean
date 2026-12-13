/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P00
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P01
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P02
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P03
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P04
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P05
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P06
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P07
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P08
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P09
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P10
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P11
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P12
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S00P13
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S01P00
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S01P01
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S01P02
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S01P03
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S01P04
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S01P05
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S01P06
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S02P00
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S02P01
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S02P02
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S03P00
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S03P01
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S03P02
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S03P03
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S04P00
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.Pre.Stage3
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.Pre.Stage4
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.CSKeep.Tactic
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.Pre.Dbgdscr
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-! `CsAuto` lemmas `#cs_gen_stage` proves slowly or not at all (Kept stage 5): choiceState
projection frames bridged to `CsKeep`. `#prop_gen` skips a function whose lemma exists. -/

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs_ExtAbortToA64 :
  (fun (x0 : FaultRecord) =>
    ExtAbortToA64 x0) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.ExtAbortToA64
    (x0 : FaultRecord) :
    CsKeep (ExtAbortToA64 x0) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs_ExtAbortToA64 x0)

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs_AArch64_S2CheckPermissions :
  (fun (x0 : FaultRecord) (x1 : TTWState) (x2 : S2TTWParams) (x3 : AddressDescriptor) (x4 :
      AccessDescriptor) =>
    AArch64_S2CheckPermissions x0 x1 x2 x3 x4) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.AArch64_S2CheckPermissions
    (x0 : FaultRecord) (x1 : TTWState) (x2 : S2TTWParams) (x3 : AddressDescriptor) (x4 :
        AccessDescriptor) :
    CsKeep (AArch64_S2CheckPermissions x0 x1 x2 x3 x4) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs_AArch64_S2CheckPermissions x0 x1 x2 x3 x4)

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs_VDISR_EL2_SysRegWrite_22757a602e967277 :
  (fun (x0 : BitVec 2) (x1 : BitVec 2) (x2 : BitVec 3) (x3 : BitVec 4) (x4 : BitVec 3) (x5 :
      BitVec 4) (x6 : Int) =>
    VDISR_EL2_SysRegWrite_22757a602e967277 x0 x1 x2 x3 x4 x5 x6) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem
    IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.VDISR_EL2_SysRegWrite_22757a602e967277
    (x0 : BitVec 2) (x1 : BitVec 2) (x2 : BitVec 3) (x3 : BitVec 4) (x4 : BitVec 3) (x5 : BitVec
        4) (x6 : Int) :
    CsKeep (VDISR_EL2_SysRegWrite_22757a602e967277 x0 x1 x2 x3 x4 x5 x6) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs_VDISR_EL2_SysRegWrite_22757a602e967277 x0 x1 x2 x3 x4 x5 x6)

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs_VDISR_EL2_SysRegRead_07ff39acd959bbaf :
  (fun (x0 : BitVec 2) (x1 : BitVec 2) (x2 : BitVec 3) (x3 : BitVec 4) (x4 : BitVec 3) (x5 :
      BitVec 4) (x6 : Int) =>
    VDISR_EL2_SysRegRead_07ff39acd959bbaf x0 x1 x2 x3 x4 x5 x6) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.VDISR_EL2_SysRegRead_07ff39acd959bbaf
    (x0 : BitVec 2) (x1 : BitVec 2) (x2 : BitVec 3) (x3 : BitVec 4) (x4 : BitVec 3) (x5 : BitVec
        4) (x6 : Int) :
    CsKeep (VDISR_EL2_SysRegRead_07ff39acd959bbaf x0 x1 x2 x3 x4 x5 x6) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs_VDISR_EL2_SysRegRead_07ff39acd959bbaf x0 x1 x2 x3 x4 x5 x6)

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs_CurrentEL_SysRegRead_94be544516d41cc8 :
  (fun (x0 : BitVec 2) (x1 : BitVec 2) (x2 : BitVec 3) (x3 : BitVec 4) (x4 : BitVec 3) (x5 :
      BitVec 4) (x6 : Int) =>
    CurrentEL_SysRegRead_94be544516d41cc8 x0 x1 x2 x3 x4 x5 x6) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.CurrentEL_SysRegRead_94be544516d41cc8
    (x0 : BitVec 2) (x1 : BitVec 2) (x2 : BitVec 3) (x3 : BitVec 4) (x4 : BitVec 3) (x5 : BitVec
        4) (x6 : Int) :
    CsKeep (CurrentEL_SysRegRead_94be544516d41cc8 x0 x1 x2 x3 x4 x5 x6) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs_CurrentEL_SysRegRead_94be544516d41cc8 x0 x1 x2 x3 x4 x5 x6)

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs_AArch32_GenerateDebugExceptionsFrom :
  (fun (x0 : BitVec 2) (x1 : SecurityState) =>
    AArch32_GenerateDebugExceptionsFrom x0 x1) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.AArch32_GenerateDebugExceptionsFrom
    (x0 : BitVec 2) (x1 : SecurityState) :
    CsKeep (AArch32_GenerateDebugExceptionsFrom x0 x1) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs_AArch32_GenerateDebugExceptionsFrom x0 x1)
