/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Schema
open Sail ArmFull IsaWitness.Std
namespace IsaWitness.Std.Release.Embedding
/-- Install the current word and reset the two flags used while executing it. -/
@[expose] public def embedReg : Sail.ConcurrencyInterfaceV1.RegisterRef Regs (BitVec 32) where
  get := fun r => r.bank_BitVec_32 .__ThisInstr
  set := fun w r => { r with bank_BitVec_32 := r.bank_BitVec_32.set .__ThisInstr w, __BranchTaken := false,
                              BTypeNext := 0#2 }
end IsaWitness.Std.Release.Embedding
