/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemAddrTranslateCore4
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemDataCacheCore0
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemGcsSpecialCore0
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemMemZeroAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemInstrTactics
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemInstr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

theorem Leaf.ArmFull.Functions.DC_CIGDPAE_SysOpsWrite_8bfd8283adbf50a4 :
    prop_stmt% @_root_.ArmFull.Functions.DC_CIGDPAE_SysOpsWrite_8bfd8283adbf50a4
        (@Agreement IsaWitness.Std.UserView.ConcreteSystemInstrScope.direct) :=
      by
  intros
  unfold _root_.ArmFull.Functions.DC_CIGDPAE_SysOpsWrite_8bfd8283adbf50a4
  systemInstrStep


end
end IsaWitness.Std.UserView.ConcreteSystemInstr
