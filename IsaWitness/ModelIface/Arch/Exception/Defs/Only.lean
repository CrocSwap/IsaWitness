module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Prefix
public import IsaWitness.ModelIface.Arch.Exception.Internal.Step1
public import IsaWitness.ModelIface.Arch.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Exception.Internal.NoUserTail
public import IsaWitness.ModelIface.Arch.Exception.Internal.Catch
public import IsaWitness.ModelIface.Arch.Exception.Defs.Run

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.Only` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.Only`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option maxRecDepth 100000
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000

/-- `OSECCR_EL1`, the register the catch check reads its controls from. -/
def osec (s : State) : BitVec 64 := s.regs.bank_BitVec_64 .OSECCR_EL1

end IsaWitness.Std.Exception
