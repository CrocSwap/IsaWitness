/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Cycle.Interface.CycleStmt
public import IsaWitness.Cycle.Interface.Kit

@[expose] public section
noncomputable section

/-! [F] (D903): Step-layer prefix facts needed by `S3V2.PartPrefix`. -/
set_option autoImplicit false

namespace IsaWitness.ModelIface.Step.S3Prefix
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

class Facts : Prop where
  partPrefix_step :
    ∀ (s : State), StepReady s →
      ∀ (req : InterruptReq) (s0 s1 : State),
        cycleDraws s = .ok req s0 →
        TakePendingInterrupts req s0 = .ok false s1 →
        ∃ s2 drawn s3 s4,
          resetCheck s1 = .ok () s2 ∧
          userPrefix s2 = .ok drawn s3 ∧
          userFetchAddr s3 = .ok s.regs._PC s4

end IsaWitness.ModelIface.Step.S3Prefix
