/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.GcsPush
import IsaWitness.ModelIface.Core.P.Kit.Memory.Defs.GcsPush
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema

@[expose] public noncomputable section

/-! The GCS push keeps the branch's execution configuration on successful returns. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Memory

theorem config_occ (site : Nat) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves callConfig (PreSail.occLabel site : SailM
        ChoiceLabel) := by
  intro s a t h
  cases h
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.Memory.config_occ" in
source_success_projection_frame addGcsConfigFrame : (fun (v : BitVec 64) => AddGCSRecord v) using
    callConfig

theorem gcsPush_run (v : BitVec 64) (s : State) :
    (Call.mem (.gcsPush v)).run s = AddGCSRecord v s := rfl

end IsaWitness.Std.Memory
