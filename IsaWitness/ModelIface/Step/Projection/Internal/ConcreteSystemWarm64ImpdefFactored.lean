/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteTactics
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemImpdefProofs00
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemImpdefProofs01
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemImpdefProofs02
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemImpdefProofs03
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemImpdefProofs04
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemImpdefProofs05
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.UserView.ConcreteSystemAgreement
    IsaWitness.Std.Kit.Closure

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std.UserView.ConcreteSystemWrite IsaWitness.Std.Kit.Closure
set_option maxHeartbeats 2200000
set_option maxRecDepth 40000
public section
open ArmFull.Functions.SystemImpdefParts

theorem
    _root_.IsaWitness.Std.UserView.ConcreteSystemWrite.Leaf.ArmFull.Functions.AArch64_IMPDEFResets
    (u : Unit) : InScope (AArch64_IMPDEFResets u) := by
  cases u
  rw [exactSource]
  exact part0Agreement _
      (part1Agreement _
       (part2Agreement _
        (part3Agreement _
         (part4Agreement _
          (part5Agreement _
           (part6Agreement _
            (part7Agreement _
             (part8Agreement _
              (part9Agreement _
               (part10Agreement _
                (part11Agreement _
                 (part12Agreement _
                  (part13Agreement _
                   (part14Agreement _
                    (part15Agreement _
                     (part16Agreement _
                      (part17Agreement _
                       (part18Agreement _
                        (part19Agreement _
                         (part20Agreement _ (part21Agreement _
                             (part22Agreement))))))))))))))))))))))

end
