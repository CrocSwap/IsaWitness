/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BtiNoME

import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.UserView
open IsaWitness.Std.Forms.System

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

theorem dmb_execute_returns (x : Dmb.Fields) (s : State) :
    ∃ t, execute_aarch64_instrs_system_barriers_dmb (dmbParts x.crm).1 (dmbParts x.crm).2 s =
      .ok () t :=
  ⟨_, rfl⟩

/-- DMB emits the Sail barrier event after the checked end-of-decode route. -/
theorem dmb_noME {real : Type} [SailReal real] (x : Dmb.Fields) (s : State)
    (ready : UserReady Dmb.form s) (off : Debug.Off s)
    (taken : TakenBtiEdge
      (BtiStep.bumpsState [4096,
                           4097] {s with regs := Register.SEE.set Dmb.form.seeIndex s.regs})) :
    NoME (__DecodeExecute (real := real) .__A64 (Dmb.encode x)) s := by
  refine noME_a64_bti_at
    (body := fun x => execute_aarch64_instrs_system_barriers_dmb (dmbParts x.crm).1
     (dmbParts x.crm).2)
    x s ready off
    (Dmb.decode_eq real x s.regs._PC.toNat s (BtiStep.ready_see Dmb.form s ready)) ?_
        ((takenBtiEdge_iff _).1 taken)
  obtain ⟨t, success⟩ := dmb_execute_returns x _
  exact ⟨noME_of_ok success, by rw [success]; trivial⟩

end IsaWitness.Std.UserView.Decode
end
