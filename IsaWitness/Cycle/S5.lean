/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Vocab

@[expose] public section

/-! # Cycle.S5: foundational (statements only; text verbatim from the
signed-statement reference set, theorems restated as `Prop`s). -/

set_option autoImplicit false

-- source: IsaWitness/Std/Cycle/Proof/S5EndOfInstr.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Regime

/-- **S5 (signed name; S5 amended by Doug 2026-12-09).**
Exact signed S5 signature with the NonSecure software-step scope (`hssStep`) stated explicitly. -/
def s5_endOfInstruction_stmt : Prop :=
  ∀ (s : State)
    (hcfg : Cfg s)
    (hel0 : s.regs.PSTATE.EL = 0#2)
    (_ha64 : s.regs.PSTATE.nRW = 0#1)
    (henc : ArmFull.Register.__ThisInstrEnc.get s.regs = .__A64)
    (hnoIT : ArmFull.Register.ShouldAdvanceIT.get s.regs = false)
    (hssStep : ArmFull.Register.ShouldAdvanceSS.get s.regs = true →
      featureAt s.regs .FEAT_RME = false ∧
      haveEL s.regs ArmFull.Functions.EL3 = true ∧
      ArmFull.Functions._get_SCR_EL3_Type_NS (ArmFull.Register.SCR_EL3.get s.regs) = 1#1 ∧
      noAArch32Above s.regs ∧
      featureAt s.regs .FEAT_AA64EL0 = true),
    ∃ t : State, endOfInstruction s = .ok () t ∧ EndOfInstructionPost s t

end IsaWitness.Std.Cycle.Proof
