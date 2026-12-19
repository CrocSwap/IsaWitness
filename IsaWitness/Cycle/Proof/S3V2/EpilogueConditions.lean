/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.Base.Interface.Regime

@[expose] public noncomputable section
namespace IsaWitness.Std.UserView
open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess
set_option autoImplicit false

/-- The debug-routing facts used when the step-advance flag is set. -/
def CycleEndRouting (s : State) : Prop :=
  featureAt s.regs .FEAT_RME = false ∧
  haveEL s.regs EL3 = true ∧
  _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 ∧
  noAArch32Above s.regs ∧ featureAt s.regs .FEAT_AA64EL0 = true ∧
  (s.regs.PSTATE.EL = EL2 → el2At s.regs = true) ∧
  _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1

/-- The sample and software-step readiness required by the actual epilogue. -/
def CycleEpilogueReady (s : State) : Prop :=
  Register.SPESampleInFlight.get s.regs = false ∧
    (s.regs.ShouldAdvanceSS = true → CycleEndRouting s)

end IsaWitness.Std.UserView
