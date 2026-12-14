/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Arch.Interface.Facts

@[expose] public noncomputable section
open Sail ArmFull
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Exception IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Step.S3Profile
set_option autoImplicit false

/-- [F] (D1026): Every `Call.profile op` succeeds and preserves `ExecInvW W sX` when
`CycleAmbient.tail ⊆ W`. -/
class Facts : Prop where
  profile_ok :
    ∀ (_ : ∀ (s t : State) (va : BitVec 64),
        Agree ArchFacts.translationControlLocs s.regs t.regs →
        Translate.cfgAt t va = Translate.cfgAt s va)
      {W : Footprint} {sX u : State},
      W.Pairwise Exception.Disj → ExecInvW W sX u →
      ∀ (op : ProfOp), (∀ l ∈ CycleAmbient.tail, l ∈ W) →
      ∃ t, (Call.profile op).run u = .ok () t ∧ ExecInvW W sX t

end IsaWitness.ModelIface.Step.S3Profile
