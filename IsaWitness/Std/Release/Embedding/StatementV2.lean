/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.Defs
public import IsaWitness.Std.Release.Embedding.RegisterV1

open IsaWitness.Std IsaWitness.Std.Release.Embedding
namespace IsaWitness.Std.Release

/-- Instruction setup with the fetched guarded-page bit preserves the chip and OS premises on the original memory. -/
@[expose] public def InstructionSetupV2 : Prop :=
  ∀ (s : State) (w : BitVec 32) (gp : Bool), ChipPremises s → OsMaintainedPremises s →
    let t := { s with regs := ArmFull.Register.InGuardedPage.set gp (embedReg.set w s.regs) }
    ChipPremises t ∧ OsMaintainedPremises t

end IsaWitness.Std.Release
