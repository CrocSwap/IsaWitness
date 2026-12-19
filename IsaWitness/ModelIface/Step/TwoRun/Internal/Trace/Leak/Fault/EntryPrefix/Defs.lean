/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.Std.Exception.Iesb
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- Verbatim from `Arch.Exception.Defs.Only` (not in the Arch interface). -/
def osec (s : State) : BitVec 64 := s.regs.bank_BitVec_64 .OSECCR_EL1

end IsaWitness.Std.Exception.Iesb
