/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model
@[expose] public noncomputable section

/-! Arch [F] (D825): `osec`, moved verbatim from `Arch.Exception.Defs.Only` so the
`ArchFacts.Exception.Internal.NoUserFrames` statements can name it (single owner, D821). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false

/-- `OSECCR_EL1`, the register the catch check reads its controls from. -/
def osec (s : State) : BitVec 64 := s.regs.bank_BitVec_64 .OSECCR_EL1

end IsaWitness.Std.Exception
