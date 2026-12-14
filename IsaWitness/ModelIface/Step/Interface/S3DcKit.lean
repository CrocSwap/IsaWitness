/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.Outcome

@[expose] public noncomputable section
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Step.S3DcKit
set_option autoImplicit false

/-- [F] (D1009): Step-layer `ExecInvW` register-equality transport (independent of `events`). -/
class Facts : Prop where
  execInvW_same_regs :
    ∀ {W : Footprint} {sX s u : State},
      u.regs = s.regs → Cycle.TakenInv sX u → ExecInvW W sX s → ExecInvW W sX u

end IsaWitness.ModelIface.Step.S3DcKit
