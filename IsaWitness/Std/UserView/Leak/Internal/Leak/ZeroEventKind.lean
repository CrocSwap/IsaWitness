/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
import all IsaWitness.Std.UserView.Leak.Internal.Leak.SveDataEvent

/-! # D369/A26: DCZero physical events are not SVE

The access kind of a DCZero access descriptor (`AccessDescriptor_to_Access_kind` at acctype `DCZero`) is not an
SVE architectural kind (`accKind_dcZero_not_sve`), whatever the other descriptor fields are. So no read or write
event carrying it is an SVE data event (`sveDataEvent_dcZero_write`, `sveDataEvent_dcZero_read`), and neither is
the event of a `write_request` built from it (`sveDataEvent_dcZero_request`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

theorem accKind_dcZero_not_sve {acc : AccessDescriptor} (hk : acc.acctype = .AccessType_DCZero) (b : Bool) :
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
    sveDataEvent (.memWrite req.pa.toNat n (req.va.map (·.toNat)) req.access_kind req.value req.tag) = false := by
  simp [sveDataEvent, write_request, AccessDescriptor_to_Access_kind, hk]

end
end IsaWitness.Std.Leak
