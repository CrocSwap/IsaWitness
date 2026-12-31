/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Fn.M0049

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.ReadKind
set_option autoImplicit false

def nt (d : AccessDescriptor) : Bool :=
  d.nontemporal && d.read && !(d.mops || d.exclusive || d.atomicop)

def scalar (d : AccessDescriptor) : Explicit_access_kind :=
  ⟨if d.exclusive then .AV_exclusive else
      if d.atomicop then (if d.noret then .AV_atomic_rmw_noret else .AV_atomic_rmw) else .AV_plain,
    if d.acqpc then .AS_acq_rcpc else
      if d.acqsc || d.relsc then .AS_rel_or_acq else .AS_normal⟩

/-- A view of the four affected arms. The remaining cases use the original function. -/
def selected (d : AccessDescriptor) (mark : Bool) : Access_kind arm_acc_type :=
  match d.acctype with
  | .AccessType_GPR => if mark then .AK_arch (.SAcc_NT_GPR ()) else .AK_explicit (scalar d)
  | .AccessType_ASIMD =>
    .AK_arch (if mark then .SAcc_NT_ASIMD d.streamingsve else .SAcc_ASIMD d.streamingsve)
  | .AccessType_SVE =>
    .AK_arch (if mark then .SAcc_NT_SVE d.streamingsve else .SAcc_SVE d.streamingsve)
  | .AccessType_SME =>
    .AK_arch (if mark then .SAcc_NT_SME d.streamingsve else .SAcc_SME d.streamingsve)
  | _ => AccessDescriptor_to_Access_kind d

end IsaWitness.ReadKind
