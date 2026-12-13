/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Stmts
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.Arch.Interface.Exception.Drive
public import ArmFull
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.Exception.Defs.IntHook` that
ArchFacts statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.Exception
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
set_option autoImplicit false
set_option maxHeartbeats 1000000
/-- From any state register-equal to `s0`, `X` behaves as some `Y` with `P Y` run at a state
register-equal to
`s0`. -/
def LeadFrom {α : Type} (s0 : State) (X : SailM α) (t : State) (P : SailM α → Prop) : Prop :=
  Same s0 t → ∃ (Y : SailM α) (s' : State), P Y ∧ Same s0 s' ∧ X t = Y s'

/-- The six modeled AArch64 interrupt entries. -/
def interruptEntries (esb : Bool) : List (SailM Unit) :=
  [AArch64_TakeVirtualFIQException (), AArch64_TakeVirtualIRQException (),
      AArch64_TakeVirtualSErrorException (),
   AArch64_TakePhysicalFIQException (), AArch64_TakePhysicalIRQException (),
       AArch64_TakePhysicalSErrorException esb]

end IsaWitness.Std.Exception
