/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Arch.Kit.UserView

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Branch profiling frames generated from the Sail call closures by `source_projection_frame`.
The observation pairs the architectural user registers with physical bytes and allocation tags. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Profiling

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 2048

omit hMF in
def observation (s : State) := (UserView.projRegs s, s.mem, s.tags)

theorem occLabel_frame (site : Nat) :
    Preserves observation (PreSail.occLabel site : SailM ChoiceLabel) :=
  fun _ => rfl

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Profiling.occLabel_frame" in
source_projection_frame speBranch_frame :
  (fun (target : BitVec 64) (bt : BranchType) (conditional taken : Bool) =>
    SPEBranch target bt conditional taken) using observation

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Profiling.occLabel_frame" in
source_projection_frame brbeBranch_frame :
  (fun (bt : BranchType) (conditional : Bool) (target : BitVec 64) =>
    BRBEBranch bt conditional target) using observation

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Profiling.occLabel_frame" in
source_projection_frame speSampleExtendedLoadStore_frame :
  (fun (ar excl at' : BitVec 1) (isLoad : Bool) => SPESampleExtendedLoadStore ar excl at' isLoad)
      using observation

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Profiling.occLabel_frame" in
source_projection_frame speSetDataVA_frame :
  (fun (va : BitVec 64) => SPESetDataVirtualAddress va) using observation

set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Profiling.occLabel_frame" in
source_projection_frame pmuEvent_frame :
  (fun (ev : BitVec 16) => PMUEvent ev) using observation

/-- A profiling call preserves the observation on every result, including errors. -/
theorem call_profile_preserves (op : ProfOp) : Preserves observation (Call.profile op).run := by
  cases op with
  | speBranch target bt cond taken => exact speBranch_frame target bt cond taken
  | brbeBranch bt cond target => exact brbeBranch_frame bt cond target
  | speSampleExtendedLoadStore ar ex at' l => exact speSampleExtendedLoadStore_frame ar ex at' l
  | speSetDataVA va => exact speSetDataVA_frame va
  | pmuEvent ev => exact pmuEvent_frame ev
  | speOnIsb pc =>
    change Preserves observation (ProfOp.speOnIsb pc).run
    rw [ProfOp.run_speOnIsb]
    exact speBranch_frame _ .BranchType_DIR false false

end IsaWitness.Std.Profiling
