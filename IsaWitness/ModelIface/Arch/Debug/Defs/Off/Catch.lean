module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Defs.Off.Base
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S12P00

/-! Definitions of `IsaWitness.Std.Arch.Debug.Internal.Off.Catch` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Debug.Internal.Off.Catch`). -/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

/-- The architectural EDECCR value (what `EDECCR_read` returns). -/
abbrev edeccrValue (s : State) : BitVec 32 :=
  BitVec.updateSubrange (s.regs.bank_BitVec_32 Bank_BitVec_32._EDECCR) 31 0
    (BitVec.slice (s.regs.bank_BitVec_64 Bank_BitVec_64.OSECCR_EL1) 0 32)

end IsaWitness.Std.Debug.Off
