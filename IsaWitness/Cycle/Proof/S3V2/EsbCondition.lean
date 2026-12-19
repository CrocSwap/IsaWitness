/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs

@[expose] public noncomputable section
namespace IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- The three register facts at an `ESB` call state. -/
def EsbCallFacts (r : Regs) : Prop :=
  (Register.PSTATE.get r).A = 0#1 ∧
  (SimdAccess.el2At r && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get r) == 0#1 &&
    _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get r) == 1#1 &&
    _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get r) == 1#1) = false ∧
  _get_EDSCR_Type_INTdis (Register._EDSCR.get r) = 0#2

end IsaWitness.Std.Cycle.Proof
