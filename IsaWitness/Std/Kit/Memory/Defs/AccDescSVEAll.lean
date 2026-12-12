/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Mem
set_option autoImplicit false

/-- `CreateAccDescSVE`'s descriptor at EL0, any streaming mode: the SIMD&FP descriptor with the kind `SVE` and the
`contiguous` flag. -/
def accSVEV2 (memop : MemOp) (nontemporal contiguous tagchecked : Bool) (seed : AccessDescriptor) (r : Regs) :
    AccessDescriptor :=
  { accASIMD0 memop nontemporal tagchecked seed r with acctype := .AccessType_SVE, contiguous := contiguous }

/-- `CreateAccDescSVE` as a program form, any streaming mode. -/
def accSVEProgV2 (memop : MemOp) (nontemporal contiguous tagchecked : Bool) (k : AccessDescriptor → Prog) : Prog :=
  .choose 769 (.model .AccessDescriptor) fun seed =>
    .skip accVectorSites (.peek (accSVEV2 memop nontemporal contiguous tagchecked seed) k)

end IsaWitness.Std.Mem
