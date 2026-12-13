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
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.CSKeep.Tactic
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.Pre.Dbgdscr
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-! `CsAuto` lemmas `#cs_gen_stage` proves slowly or not at all (Kept stage 2): choiceState
    projection
frames bridged to `CsKeep`. `#prop_gen` skips a function whose lemma exists. -/

open IsaWitness.Std.Kit.Closure.CS in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem
    IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg4
    (x0 : Bool) :
    CsKeep (AArch64_AutoGen_ArchitectureReset__seg4 x0) := by
  unfold _root_.ArmFull.Functions.AArch64_AutoGen_ArchitectureReset__seg4
  cs_free
  all_goals first
    | exact IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.HaveEL _
    | exact IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.MPAM3_EL3_read _
    | exact IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.MPAM3_EL3_write _
    | exact IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.__UNKNOWN_bits _
    | exact IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.IsFeatureImplemented _
    | exact IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.MPAM1_EL1_read _
    | exact IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.MPAM1_EL1_write _

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs_execute_aarch64_instrs_integer_conditional_compare_immediate :
  (fun (x0 : BitVec 4) (datasize : Nat) (x2 : BitVec 4) (x3 : BitVec datasize) (x4 : Nat) (x5 :
      Bool) =>
    execute_aarch64_instrs_integer_conditional_compare_immediate x0 datasize x2 x3 x4 x5) using
        csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem
    IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.execute_aarch64_instrs_integer_conditional_compare_immediate
    (x0 : BitVec 4) (datasize : Nat) (x2 : BitVec 4) (x3 : BitVec datasize) (x4 : Nat) (x5 : Bool) :
    CsKeep (execute_aarch64_instrs_integer_conditional_compare_immediate x0 datasize x2 x3 x4 x5)
        := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs_execute_aarch64_instrs_integer_conditional_compare_immediate x0
        datasize x2 x3 x4 x5)

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs_MPAM3_EL3_SysRegWrite_350da3ad09fd23ed :
  (fun (x0 : BitVec 2) (x1 : BitVec 2) (x2 : BitVec 3) (x3 : BitVec 4) (x4 : BitVec 3) (x5 :
      BitVec 4) (x6 : Int) =>
    MPAM3_EL3_SysRegWrite_350da3ad09fd23ed x0 x1 x2 x3 x4 x5 x6) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem
    IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.MPAM3_EL3_SysRegWrite_350da3ad09fd23ed
    (x0 : BitVec 2) (x1 : BitVec 2) (x2 : BitVec 3) (x3 : BitVec 4) (x4 : BitVec 3) (x5 : BitVec
        4) (x6 : Int) :
    CsKeep (MPAM3_EL3_SysRegWrite_350da3ad09fd23ed x0 x1 x2 x3 x4 x5 x6) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs_MPAM3_EL3_SysRegWrite_350da3ad09fd23ed x0 x1 x2 x3 x4 x5 x6)

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs_execute_aarch64_instrs_integer_conditional_compare_register :
  (fun (x0 : BitVec 4) (x1 : Nat) (x2 : BitVec 4) (x3 : Nat) (x4 : Nat) (x5 : Bool) =>
    execute_aarch64_instrs_integer_conditional_compare_register x0 x1 x2 x3 x4 x5) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem
    IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.execute_aarch64_instrs_integer_conditional_compare_register
    (x0 : BitVec 4) (x1 : Nat) (x2 : BitVec 4) (x3 : Nat) (x4 : Nat) (x5 : Bool) :
    CsKeep (execute_aarch64_instrs_integer_conditional_compare_register x0 x1 x2 x3 x4 x5) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs_execute_aarch64_instrs_integer_conditional_compare_register x0
        x1 x2 x3 x4 x5)

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs_execute_aarch64_instrs_integer_conditional_select :
  (fun (x0 : BitVec 4) (x1 : Nat) (x2 : Nat) (x3 : Bool) (x4 : Bool) (x5 : Nat) (x6 : Nat) =>
    execute_aarch64_instrs_integer_conditional_select x0 x1 x2 x3 x4 x5 x6) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem
    IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.execute_aarch64_instrs_integer_conditional_select
    (x0 : BitVec 4) (x1 : Nat) (x2 : Nat) (x3 : Bool) (x4 : Bool) (x5 : Nat) (x6 : Nat) :
    CsKeep (execute_aarch64_instrs_integer_conditional_select x0 x1 x2 x3 x4 x5 x6) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs_execute_aarch64_instrs_integer_conditional_select x0 x1 x2 x3
        x4 x5 x6)
