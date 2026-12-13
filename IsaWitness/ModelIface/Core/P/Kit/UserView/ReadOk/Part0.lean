/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.GcsPush
public import IsaWitness.ModelIface.Core.P.Kit.ReadyBtiStep

@[expose] public noncomputable section

/-! Successful plain and pair reads keep the execution configuration (Kit
  `source_success_projection_frame`). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView

theorem readCfg_occ (site : Nat) :
    IsaWitness.Std.Kit.Core.SuccessFrame.Preserves readCfg (PreSail.occLabel site : SailM
        ChoiceLabel) := by
  intro s a t h
  cases h
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.UserView.readCfg_occ" in
source_success_projection_frame memRead_readCfg :
  (fun (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) => Mem_read va size acc) using readCfg

end IsaWitness.Std.UserView
