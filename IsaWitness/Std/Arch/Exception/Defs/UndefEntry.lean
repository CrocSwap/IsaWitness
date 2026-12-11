module
public import IsaWitness.Std.Arch.Exception.Defs.Svc
public import IsaWitness.Std.Arch.Exception.Internal.Irq
public import IsaWitness.Std.Model.EndOfDecode

/-! Definitions of `IsaWitness.Std.Arch.Exception.Internal.UndefEntry` (charter H6: definition-only module; the proofs stay in `IsaWitness.Std.Arch.Exception.Internal.UndefEntry`). -/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false

/-- The target level of an EL0 UNDEFINED entry. -/
def undefTarget (el2En tge : Bool) : BitVec 2 := if el2En && tge then EL2 else EL1

end IsaWitness.Std.Exception
