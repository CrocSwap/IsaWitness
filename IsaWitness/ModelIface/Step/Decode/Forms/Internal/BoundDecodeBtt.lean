/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
    IsaWitness.Std.UserView.Btt

namespace IsaWitness.Std.UserView.Btt
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS
set_option maxRecDepth 14000 in
#btt_gen ArmFull.Functions.__ArmCertEndOfDecode

set_option autoImplicit false

/-- Transport a checked decoder program and its raw branch-state proof to the actual instruction. -/
theorem boundProgram_btt {real : Type} [SailReal real] {form : Form}
    (word : BitVec 32) (s : State) (step : StepReady s) (p : Prog) (t : State)
    (program : __DecodeA64 (real := real) s.regs._PC.toNat word s = p.run t)
    {raw : SailM Unit}
    (dispatch : __DecodeA64 (real := real) s.regs._PC.toNat word s =
      raw {s with regs := Register.SEE.set form.seeIndex s.regs})
    (kept : BttKeep raw) (checked : NoME p.run t ∧ NoSee (p.run t)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 word) s := by
  have result := (decodeExecute_eq_of_noSee word s step.off (program.symm ▸ checked.2)).trans
      dispatch
  intro started
  rw [result]
  exact toKeeps kept _ started

end IsaWitness.Std.UserView.Btt
end
