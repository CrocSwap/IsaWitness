/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.EodProgramNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.VectorAccessNoME
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false

def FpAccessEdge (s : State) : Prop :=
  NoME (AArch64_CheckFPEnabled ()) s ∧ NoSee (AArch64_CheckFPEnabled () s)

theorem fpAccessEdge_iff (s : State) : FpAccessEdge s ↔
    (NoME (AArch64_CheckFPEnabled ()) s ∧ NoSee (AArch64_CheckFPEnabled () s)) := Iff.rfl

theorem fpAccessEdge_of_returns (s t : State) (out : AArch64_CheckFPEnabled () s = .ok () t) :
    FpAccessEdge s :=
  (fpAccessEdge_iff s).2 ⟨noME_of_ok out, by rw [out]; trivial⟩

theorem fpCheckProgram_noME (p : Prog) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : FpAccessEdge s)
    (ordinary : ∀ t, AArch64_CheckFPEnabled () s = .ok () t →
      NoME p.run t ∧ NoSee (p.run t)) :
    NoME (checkFpen p).run s ∧ NoSee ((checkFpen p).run s) := by
  have eq := checkFpen_run p s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  exact outcomes_of_eq eq.symm (sailBind_noME_noSee _ _ _ ((fpAccessEdge_iff s).1 access)
    (fun v t h => by cases v; exact ordinary t h))


end IsaWitness.Std.UserView.Decode
end
