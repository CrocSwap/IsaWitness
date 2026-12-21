/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.SuccessFrame.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.UserView.ReadOk
import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.GcsPush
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

/- Shared checked leaves for plain, pair and 64-byte reads. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.UserView.readCfg_occ" in
source_success_projection_frame abort_readCfg :
  (fun (va : BitVec 64) (f : FaultRecord) => AArch64_Abort va f) using readCfg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.UserView.readCfg_occ,IsaWitness.Std.UserView.abort_readCfg" in
source_success_projection_frame translate_readCfg :
  (fun (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (size : Int) =>
    AArch64_TranslateAddress va acc aligned size) using readCfg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.UserView.readCfg_occ,IsaWitness.Std.UserView.abort_readCfg,\
  IsaWitness.Std.UserView.translate_readCfg" in
source_success_projection_frame memRead2_readCfg :
  (fun (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (pair : Bool) =>
    Mem_read__2 va size acc pair false) using readCfg

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.UserView.memRead2_readCfg" in
source_success_projection_frame memRead_readCfg :
  (fun (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) => Mem_read va size acc) using readCfg

end IsaWitness.Std.UserView
