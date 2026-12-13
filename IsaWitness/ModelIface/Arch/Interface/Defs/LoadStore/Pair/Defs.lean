/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D693): the definitions of v10 `IsaWitness.Std.Arch.LoadStore.Pair.Defs` that ArchFacts
statements
mention, verbatim; split out by splitArchDefs.py. The theorems stay in `Arch` beside them. -/

namespace IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem
open IsaWitness.Std.LdstKit

set_option autoImplicit false
/-- Data accesses at EL0 are big-endian when the EL0 regime's `SCTLR.E0E` is set. -/
def bigEnd (r : Regs) : Bool := _get_SCTLRType_E0E (sctlr0 r) != 0#1

def bigEndState (s : State) : State := bumpState 667 (skipState (regime0Sites s.regs) (bumpState 739
    s))

end IsaWitness.Std.LdstKit
