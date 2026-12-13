/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs_set_DBGDSCRext :
  (fun (x0 : BitVec 32) =>
    __set_DBGDSCRext x0) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.__set_DBGDSCRext
    (x0 : BitVec 32) :
    CsKeep (__set_DBGDSCRext x0) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs_set_DBGDSCRext x0)

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs_AArch32_ResetSpecialRegisters :
  (fun (x0 : Unit) =>
    AArch32_ResetSpecialRegisters x0) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.AArch32_ResetSpecialRegisters
    (x0 : Unit) :
    CsKeep (AArch32_ResetSpecialRegisters x0) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs_AArch32_ResetSpecialRegisters x0)

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs_ComputePACQARMA :
  (fun (x0 : BitVec 64) (x1 : BitVec 64) (x2 : BitVec 64) (x3 : BitVec 64) (x4 : Bool) =>
    ComputePACQARMA x0 x1 x2 x3 x4) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.ComputePACQARMA
    (x0 : BitVec 64) (x1 : BitVec 64) (x2 : BitVec 64) (x3 : BitVec 64) (x4 : Bool) :
    CsKeep (ComputePACQARMA x0 x1 x2 x3 x4) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs_ComputePACQARMA x0 x1 x2 x3 x4)

namespace IsaWitness.Std.Kit.KeptPre
set_option maxHeartbeats 2000000 in
source_projection_frame cs_AArch32_ReportHypEntry :
  (fun (x0 : ExceptionRecord) =>
    AArch32_ReportHypEntry x0) using csProj
end IsaWitness.Std.Kit.KeptPre
open IsaWitness.Std.Kit.Closure.CS in
theorem IsaWitness.Std.Kit.Closure.CS.CsAuto.ArmFull.Functions.AArch32_ReportHypEntry
    (x0 : ExceptionRecord) :
    CsKeep (AArch32_ReportHypEntry x0) := by
  exact IsaWitness.Std.Kit.KeptPre.csKeep_of_preserves
    (IsaWitness.Std.Kit.KeptPre.cs_AArch32_ReportHypEntry x0)
