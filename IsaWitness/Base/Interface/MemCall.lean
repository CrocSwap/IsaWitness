/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section

/-!
# The model's virtual-address memory interface (draft for review, P0)

An A64 instruction's semantics reaches memory only through a fixed set of model functions (a census
of the 329 `execute_aarch64_*` functions: the 72 that reach physical memory or translation call
exactly the functions below). A per-form step theorem states its memory accesses as calls of this
interface, in program order, with every argument given exactly. Translation, alignment splitting,
tag checking, watchpoints and the order inside a pair access are the model's own behaviour inside
the call. They are not restated here; facts about them belong to a separate module.

`Call.run` is the model function itself (each case holds by `rfl`), so the vocabulary adds no
semantics that would need an equivalence proof. It is the memory part of the step schema's fixed
call vocabulary (`IsaWitness.Std.Call.mem`). System-register operations are not memory calls; they
are `IsaWitness.Std.SysOp`.
-/

namespace IsaWitness.Std.Mem
open IsaWitness.ModelIface
set_option autoImplicit false
open IsaWitness.ModelIface.Model

/-- One call into the model's VA memory interface. Every argument of the model function is a field;
the access kind is the full `AccessDescriptor`. -/
inductive Call : Type → Type
  /-- `Mem_read va size acc` -/
  | read (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) : Call (BitVec (size * 8))
  /-- `Mem_read__1 va size acc ispair` -/
  | readP (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair : Bool) : Call (BitVec
      (size * 8))
  /-- `Mem_set va size acc v` -/
  | write (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (v : BitVec (size * 8)) : Call Unit
  /-- `Mem_set__1 va size acc ispair v` -/
  | writeP (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair : Bool) (v : BitVec (size
      * 8)) : Call Unit
  /-- `Mem_set__2 va size acc ispair highestAddressfirst v` -/
  | writePO (va : BitVec 64) (size : Nat) (acc : AccessDescriptor) (ispair hi : Bool) (v : BitVec
      (size * 8)) :
      Call Unit
  /-- `MemAtomic va cmp op acc` (the operation is `acc.modop`) -/
  | atomic {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor) : Call (BitVec k)
  /-- `MemAtomicRCW va cmp op acc` -/
  | atomicRCW {k : Nat} (va : BitVec 64) (cmp op : BitVec k) (acc : AccessDescriptor) : Call (BitVec
      4 × BitVec k)
  /-- `AArch64_MemTag_read va acc` -/
  | tagRead (va : BitVec 64) (acc : AccessDescriptor) : Call (BitVec 4)
  /-- `AArch64_MemTag_set va acc tag` -/
  | tagWrite (va : BitVec 64) (acc : AccessDescriptor) (tag : BitVec 4) : Call Unit
  /-- `MemLoad64B va acc` -/
  | load64B (va : BitVec 64) (acc : AccessDescriptor) : Call (BitVec 512)
  /-- `MemStore64B va v acc` -/
  | store64B (va : BitVec 64) (v : BitVec 512) (acc : AccessDescriptor) : Call Unit
  /-- `MemStore64BWithRet va v acc` -/
  | store64BRet (va : BitVec 64) (v : BitVec 512) (acc : AccessDescriptor) : Call (BitVec 64)
  /-- `AArch64_SetExclusiveMonitors va size` -/
  | setExclusive (va : BitVec 64) (size : Int) : Call Unit
  /-- `AArch64_ExclusiveMonitorsPass va size` -/
  | exclusivePass (va : BitVec 64) (size : Int) : Call Bool
  /-- `AddGCSRecord v` (push to the Guarded Control Stack) -/
  | gcsPush (v : BitVec 64) : Call Unit
  /-- `LoadCheckGCSRecord v kind` (pop and check) -/
  | gcsPop (v : BitVec 64) (kind : GCSInstruction) : Call (BitVec 64)

/-- The meaning of a call: the model function, applied to the call's arguments. -/
def Call.run : {α : Type} → Call α → SailM α
  | _, .read va size acc => Mem_read va size acc
  | _, .readP va size acc p => Mem_read__1 va size acc p
  | _, .write va size acc v => Mem_set va size acc v
  | _, .writeP va size acc p v => Mem_set__1 va size acc p v
  | _, .writePO va size acc p hi v => Mem_set__2 va size acc p hi v
  | _, .atomic va cmp op acc => MemAtomic va cmp op acc
  | _, .atomicRCW va cmp op acc => MemAtomicRCW va cmp op acc
  | _, .tagRead va acc => AArch64_MemTag_read va acc
  | _, .tagWrite va acc tag => AArch64_MemTag_set va acc tag
  | _, .load64B va acc => MemLoad64B va acc
  | _, .store64B va v acc => MemStore64B va v acc
  | _, .store64BRet va v acc => MemStore64BWithRet va v acc
  | _, .setExclusive va size => AArch64_SetExclusiveMonitors va size
  | _, .exclusivePass va size => AArch64_ExclusiveMonitorsPass va size
  | _, .gcsPush v => AddGCSRecord v
  | _, .gcsPop v kind => LoadCheckGCSRecord v kind


end IsaWitness.Std.Mem
