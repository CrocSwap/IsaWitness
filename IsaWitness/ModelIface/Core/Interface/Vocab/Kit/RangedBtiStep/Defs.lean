/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Vocab.Model.BtiStep.Defs

@[expose] public noncomputable section

/-! Vocabulary moved from Core.P `Kit.RangedBtiStep.Defs` with the same names (D821/D822/D825):
shared by Core.P and Step. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep
set_option autoImplicit false

namespace IsaWitness.Std.RangedBtiStep
variable {F : Type}
def DecodeEq (enc : F → BitVec 32) (body : F → SailM Unit) (f : Form) (ks : List Nat) : Prop :=
  ∀ (real : Type) [SailReal real] (x : F) (pc : Int) (s : State),
    UserReady f s →
    __DecodeA64 (real := real) pc (enc x) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => body x)
        (bumpsState ks { s with regs := Register.SEE.set f.seeIndex s.regs })
end IsaWitness.Std.RangedBtiStep

namespace IsaWitness.Std.RangedBtiStep
variable {F : Type}
noncomputable def floorState (floor : Int) (bti : Bool) : State :=
  { readyState bti with regs := Register.SEE.set floor (readyState bti).regs }
end IsaWitness.Std.RangedBtiStep
