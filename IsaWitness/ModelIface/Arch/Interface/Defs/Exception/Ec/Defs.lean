/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Stmts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.Drive
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Exception.Ec.Defs` that ArchFacts
statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
set_option autoImplicit false
set_option maxHeartbeats 200000
/-- **E5 v2 (statement).** For an AArch64 source below the target level and an A64 / A32 (not T16)
encoding,
`AArch64_ExceptionClass` returns the table's class and IL = 1. -/
def ExceptionClassLowerV2 : Prop :=
  ∀ (e : Exception) (ec : Nat) (el : BitVec 2) (s : State), ecLower e = some ec →
    s.regs.PSTATE.EL.toNat < el.toNat → Query (UsingAArch32 ()) s false →
    s.regs.«__ThisInstrEnc» ≠ .__T16 →
    QueryD (AArch64_ExceptionClass e el) s ((ec : Int), 1#1)

end IsaWitness.Std.Exception
