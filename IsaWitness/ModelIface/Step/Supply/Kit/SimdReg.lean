/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg.Defs

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option autoImplicit false
open IsaWitness.Std.SimdReg
open IsaWitness.Std
namespace IsaWitness.ModelIface.Step.Supply.Kit.SimdReg
theorem readV_run (i : Fin 32) (n : Nat) (hn : Width n) (s : State) :
    V_read i.val n s = .ok (readV i n s.regs) s := by
  have hi : (i.val : Int) ≤ 31 := by omega
  unfold Width at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;>
    simp [V_read, readV, ArmFull.assert, PreSail.assert, hi, bind, EStateM.bind, pure,
      EStateM.pure, PreSail.readReg_apply, Sail.Int.toNatChecked, Int.toNatChecked, i.isLt]

end IsaWitness.ModelIface.Step.Supply.Kit.SimdReg

namespace IsaWitness.Std.SimdReg
export IsaWitness.ModelIface.Step.Supply.Kit.SimdReg (readV_run)
end IsaWitness.Std.SimdReg
