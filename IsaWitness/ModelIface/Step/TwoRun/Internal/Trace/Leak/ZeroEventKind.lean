/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.UserView
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.SveDataEvent

/-!
# `ZeroEventKind` (D1043, v10 `Leak.ZeroEventKind`)

DCZero physical memory events are never SVE data events.
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false

theorem accKind_dcZero_not_sve {acc : AccessDescriptor} (hk : acc.acctype = .AccessType_DCZero)
    (b : Bool) :
    AccessDescriptor_to_Access_kind acc ≠ .AK_arch (.SAcc_SVE b) := by
  simp [AccessDescriptor_to_Access_kind, hk]

theorem sveDataEvent_dcZero_write {acc : AccessDescriptor} (hk : acc.acctype = .AccessType_DCZero)
    (pa n : Nat) (va : Option Nat) (v : Option (BitVec (8 * n))) (tag : Bool) :
    sveDataEvent (.memWrite pa n va (AccessDescriptor_to_Access_kind acc) v tag) = false := by
  simp [sveDataEvent, AccessDescriptor_to_Access_kind, hk]

theorem sveDataEvent_dcZero_read {acc : AccessDescriptor} (hk : acc.acctype = .AccessType_DCZero)
    (pa n : Nat) (va : Option Nat) (tag : Bool) :
    sveDataEvent (.memRead pa n va (AccessDescriptor_to_Access_kind acc) tag) = false := by
  simp [sveDataEvent, AccessDescriptor_to_Access_kind, hk]

/-- The event of a DCZero `write_request` is not an SVE data event. -/
theorem sveDataEvent_dcZero_request {acc : AccessDescriptor} (hk : acc.acctype = .AccessType_DCZero)
    {n : Nat} (ti : Option TranslationInfo) (va : BitVec 64) (pa : BitVec 56) (v : BitVec (8 * n)) :
    let req := write_request acc ti n va pa v
    sveDataEvent (.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value
      req.tag) = false := by
  simp [sveDataEvent, write_request, AccessDescriptor_to_Access_kind, hk]

end IsaWitness.Std.Leak
