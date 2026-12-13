/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Step.Supply.Model.Agree
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
namespace IsaWitness.Std.BtiStep
variable {F : Type}
/-- The model's execute at EL0 equals the program. -/
@[expose]
def ExecEq (body : F → SailM Unit) (E : ExecSpec F) : Prop :=
  ∀ x (s : State), s.regs.PSTATE.EL = 0#2 → body x s = (E.prog x).run s

/-- A form's decode: through the binding, up to the end-of-decode check, then the family's execute.
    -/
@[expose]
def DecodeEq (enc : F → BitVec 32) (body : F → SailM Unit) (see : Int) (ks : List Nat) : Prop :=
  ∀ (real : Type) [SailReal real] (x : F) (pc : Int) (s : State),
    (Register.SEE.get s.regs <b see) = true →
    __DecodeA64 (real := real) pc (enc x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x)
        (bumpsState ks { s with regs := Register.SEE.set see s.regs })

/-! ## Satisfiability and coverage -/

end IsaWitness.Std.BtiStep
