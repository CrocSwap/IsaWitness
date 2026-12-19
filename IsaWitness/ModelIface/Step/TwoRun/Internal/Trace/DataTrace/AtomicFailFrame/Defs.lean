/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
namespace IsaWitness.Std.Leak.TypedMem
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

def atomicCmpFail {k : Nat} (op : MemAtomicOp) (cmp old : BitVec k) : Bool :=
  match op with
  | .MemAtomicOp_CAS | .MemAtomicOp_GCSSS1 => cmp != old
  | _ => false

end IsaWitness.Std.Leak.TypedMem
