/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWritePmsFilterPart0
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWritePmsFilterPart1
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWritePmsFilterPart2
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWritePmsFilterPart3
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWritePmsFilterPart4
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWritePmsFilterPart5
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWritePmsFilterPart6
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteSystemWrite
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView.ConcreteSystemAgreement IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
set_option autoImplicit false
public section

theorem Leaf.ArmFull.Functions.__set_PMSNEVFR_EL1 (value : BitVec 64) :
    InScope (_root_.ArmFull.Functions.__set_PMSNEVFR_EL1 value) := by
  rw [eventFilterSource]
  refine eventFilterPart0_agreement _ _ (fun _ => ?_)
  refine eventFilterPart1_agreement _ _ (fun _ => ?_)
  refine eventFilterPart2_agreement _ _ (fun _ => ?_)
  refine eventFilterPart3_agreement _ _ (fun _ => ?_)
  refine eventFilterPart4_agreement _ _ (fun _ => ?_)
  refine eventFilterPart5_agreement _ _ (fun _ => ?_)
  refine eventFilterPart6_agreement _ _ (fun _ => ?_)
  systemWriteStep


end
end IsaWitness.Std.UserView.ConcreteSystemWrite
