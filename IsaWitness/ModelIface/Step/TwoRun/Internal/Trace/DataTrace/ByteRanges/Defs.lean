/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBytes

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

def VaRange (w : Bool) (va : BitVec 64) (n : Nat) (b : VByte) : Prop :=
  b.1 = w ∧ ∃ i, i < n ∧ b.2 = some (va + BitVec.ofNat 64 i).toNat

end IsaWitness.Std.Leak
