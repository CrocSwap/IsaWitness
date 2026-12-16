/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.ReadLogged
public import IsaWitness.Std.MemModel.Bridge.Exec
public section
/-!
# O-StxrFail (named OPEN obligation, Lane CO stage C2): a failed store-exclusive logs no write

Definitions ONLY. Stage C2 pairs a load-exclusive with a store-exclusive only through the
store's explicit write bytes (`Conformance.runLxsxMT`), so it relies on: a store-exclusive whose
monitor check fails logs no explicit write.

In ArmFull (`execute_aarch64_instrs_memory_exclusive_single`, `MemOp_STORE`), the store is
`Mem_set` inside `if AArch64_ExclusiveMonitorsPass address dbytes then ... else ...`, and the
monitor outcome is a model choice (`IsExclusiveLocal` / `IsExclusiveGlobal` are
`undefined_bool_at`). The status register does NOT identify failure: on success the status is
`ExclusiveMonitorsStatus ()`, itself an undefined bit, so "status = 1 ⇒ no write" would be unsound.
The obligation is therefore stated on the code of the failure path: every function the STORE
path runs outside the `then` branch logs no explicit write (`NoExplicitWrite`, a property closed
under bind, the shape the `#prop_gen` closure generator proves over a cone). Translation-table
walks inside `AArch64_ExclusiveMonitorsPass` may log `AK_ttw` writes (hardware AF/DBM updates);
those are not explicit (`armCls` maps them to `none`) and are allowed.

Plan to discharge: run the closure generator for `NoExplicitWrite` over the cone of
`AArch64_ExclusiveMonitorsPass` (the large part: `AArch64_TranslateAddress`), plus the small
leaf functions, then compose along the `do` block (bind: events append).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)

namespace IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false

/-- A logged event is an explicit memory write (a valued `memWrite` that the Arm classifier
`Thread.armCls` counts as an explicit access). -/
@[expose] def IsExplicitWrite : Sail.ConcurrencyInterfaceV1.Event → Prop
  | .memWrite _ _ _ kd (some _) _ => (Thread.armCls kd).isSome = true
  | _ => False

/-- A computation logs no explicit memory write, from any state. -/
@[expose] def NoExplicitWrite {α : Type} (p : M α) : Prop :=
  ∀ s : St, ∀ e ∈ newEvents s (p s), ¬ IsExplicitWrite e

/-- **O-StxrFail (OPEN)**: every function that the `MemOp_STORE` path of
`execute_aarch64_instrs_memory_exclusive_single` runs outside the `then` branch of its monitor
check logs no explicit write: the monitor check itself, the failure branch
(`SPESetDataVirtualAddress`, the `SPESampleInFlight` read), and the address/data/status
plumbing before and after it (register access, SP alignment, access descriptor, endianness,
unknown/undefined values, choice labels, assertions). -/
@[expose] def StxrFailPathNoExplicitWrite : Prop :=
  (∀ (address : BitVec 64) (size : Int),
    NoExplicitWrite (AArch64_ExclusiveMonitorsPass address size)) ∧
  (∀ address : BitVec 64, NoExplicitWrite (SPESetDataVirtualAddress address)) ∧
  NoExplicitWrite (readReg ArmFull.Register.SPESampleInFlight) ∧
  (∀ (n : Int) (width : Nat), NoExplicitWrite (X_read n width)) ∧
  (∀ (n : Int) (width : Nat) (v : BitVec width), NoExplicitWrite (X_set n width v)) ∧
  NoExplicitWrite (SP_read ()) ∧ NoExplicitWrite (CheckSPAlignment ()) ∧
  (∀ (memop : MemOp) (acqrel tagchecked : Bool),
    NoExplicitWrite (CreateAccDescExLDST memop acqrel tagchecked)) ∧
  (∀ acctype : AccessType, NoExplicitWrite (BigEndian acctype)) ∧
  (∀ n : Nat, NoExplicitWrite (__UNKNOWN_bits n)) ∧
  (∀ n : Nat, NoExplicitWrite (Sail.ConcurrencyInterfaceV1.PreSail.occLabel n : SailM _)) ∧
  (∀ (l : Sail.ConcurrencyInterfaceV1.ChoiceLabel) (n : Nat),
    NoExplicitWrite (Sail.ConcurrencyInterfaceV1.PreSail.undefined_bitvector_at l n : SailM _)) ∧
  (∀ (b : Bool) (msg : String), NoExplicitWrite (ArmFull.assert b msg))

end IsaWitness.Std.MemModel.Bridge
