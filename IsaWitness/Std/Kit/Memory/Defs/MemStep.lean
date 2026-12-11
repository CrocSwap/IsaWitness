/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Model.BtiStep
public import IsaWitness.Std.Model.Regime

@[expose] public section

/-! # Step theorems for memory forms

`BtiStep.ExecEq` hands the family's execute only `EL = EL0`. A memory form's execute also builds an access
descriptor (`Memory.AccDescEL0`), whose run needs AArch64 state, no AArch32 above EL0, AArch64 EL0 and a valid
security encoding: all in `UserReady`, and all kept by the decode (which sets `SEE` and advances draw sites only).
`ExecEqM` is `ExecEq` with those facts (`MemReady`); `spec_step` gives the same `BtiStep.spec` its step theorem. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.BtiStep IsaWitness.Std.Regime
set_option autoImplicit false

namespace IsaWitness.Std.MemStep

variable {F : Type}

/-- The readiness facts a memory form's execute uses. -/
structure MemReady (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  nRW : s.regs.PSTATE.nRW = 0#1
  noAArch32Above : noAArch32Above s.regs
  aa64el0 : featureAt s.regs .FEAT_AA64EL0 = true
  securityEncoding : SecurityEncodingValid s.regs
  implementationParameters : ImplementationParametersWellFormed s.regs

/-- The model's execute equals the program on states with the memory readiness facts. -/
def ExecEqM (body : F → SailM Unit) (E : ExecSpec F) : Prop :=
  ∀ x (s : State), MemReady s → body x s = (E.prog x).run s

end IsaWitness.Std.MemStep

