/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.SveV1.MCalls
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedMemDefs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBind

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open Leak UserView
set_option autoImplicit false

def MemV1 : {α : Type} → Mem.Call α → Prop
  | _, .read _ _ acc => acc.el = EL0 ∧ isReleaseAccType acc
  | _, .readP _ _ acc _ => acc.el = EL0 ∧ isReleaseAccType acc
  | _, .write _ size acc _ => acc.el = EL0 ∧ isReleaseAccType acc ∧ SizeOK size
  | _, .writeP _ size acc _ _ => acc.el = EL0 ∧ isReleaseAccType acc ∧ SizeOK size
  | _, .writePO _ size acc _ _ _ => acc.el = EL0 ∧ isReleaseAccType acc ∧ SizeOK size
  | _, .setExclusive _ _ => True
  | _, .exclusivePass _ _ => True
  | _, _ => False

def MemV1S {α : Type} (c : Mem.Call α) : Prop := MemV1 c ∨ SveByteCall c

structure ByteDescriptor (a : AccessDescriptor) (store : Bool) : Prop where
  kind : a.acctype = .AccessType_SVE
  dir : a.write = store ∧ a.read = !store
  ordinary : a.atomicop = false ∧ a.rcw = false ∧ a.exclusive = false ∧
    a.acqsc = false ∧ a.acqpc = false ∧ a.relsc = false
  plain : a.nonfault = false ∧ a.firstfault = false ∧ a.ls64 = false ∧
    a.tagaccess = false ∧ a.a32lsmd = false
  mode : a.nontemporal = false ∧ a.contiguous = true ∧ a.pan = true

private theorem initialFields {s u : State} {b : AccessDescriptor}
    (init : NewAccDesc .AccessType_SVE s = .ok b u) :
    b.acctype = .AccessType_SVE ∧
    (b.atomicop = false ∧ b.rcw = false ∧ b.exclusive = false ∧
      b.acqsc = false ∧ b.acqpc = false ∧ b.relsc = false) ∧
    (b.nonfault = false ∧ b.firstfault = false ∧ b.ls64 = false ∧
      b.tagaccess = false ∧ b.a32lsmd = false) := by
  unfold NewAccDesc at init
  obtain ⟨_, _, _, init⟩ := bind_ok_elim init
  obtain ⟨_, _, _, init⟩ := bind_ok_elim init
  obtain ⟨_, _, _, init⟩ := bind_ok_elim init
  obtain ⟨_, _, _, init⟩ := bind_ok_elim init
  obtain ⟨_, _, _, init⟩ := bind_ok_elim init
  obtain ⟨rfl, _⟩ := pure_ok_elim init
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

/-- Descriptor formation permits streaming and both tag-check choices. -/
theorem createdByte {s t : State} {a : AccessDescriptor} {store tag : Bool}
    (run : CreateAccDescSVE (if store then .MemOp_STORE else .MemOp_LOAD) false true tag s =
      .ok a t) : ByteDescriptor a store ∧ (a.streamingsve = false → a.tagchecked = tag) := by
  unfold CreateAccDescSVE at run
  obtain ⟨b, u, init, run⟩ := bind_ok_elim run
  obtain ⟨kind, ord, plain⟩ := initialFields init
  obtain ⟨stream, _, _, run⟩ := bind_ok_elim run
  obtain ⟨disable, _, imp, run⟩ := bind_ok_elim run
  obtain ⟨_, _, _, run⟩ := bind_ok_elim run
  obtain ⟨rfl, _⟩ := pure_ok_elim run
  have dir : ((if store then MemOp.MemOp_STORE else .MemOp_LOAD) == .MemOp_STORE) =
      store ∧ ((if store then MemOp.MemOp_STORE else .MemOp_LOAD) == .MemOp_LOAD) =
      (!store) := by cases store <;> exact ⟨rfl, rfl⟩
  have noTag : stream = false → disable = false := by
    intro hz
    subst stream
    dsimp only at imp
    simp only [Bool.false_eq_true, ↓reduceIte] at imp
    exact (pure_ok_elim imp).1
  cases disable
  · exact ⟨⟨kind, dir, ord, plain, rfl, rfl, rfl⟩, fun _ => rfl⟩
  · exact ⟨⟨kind, dir, ord, plain, rfl, rfl, rfl⟩, fun hz =>
      (Bool.false_ne_true (noTag hz).symm).elim⟩

open Cycle Cycle.Proof

/-- The reached descriptor supplies the additional Q clause and memory-call scope. -/
theorem ByteDescriptor.calls {a : AccessDescriptor} {store : Bool} (d : ByteDescriptor a store)
    (s : State) (va : BitVec 64) (v : BitVec 8)
    (el : a.el = EL0) (ss : a.ss = SecurityState.SS_NonSecure)
    (tx : a.transactional = false) :
    if store then
      PartTakenQV3 s (.mem (.write va 1 a v)) ∧ MemV1S (.write va 1 a v)
    else
      PartTakenQV3 s (.mem (.read va 1 a)) ∧ MemV1S (.read va 1 a) := by
  obtain ⟨op, rc, ex, sc, pc, rel⟩ := d.ordinary
  have q : byteQ s 1 a store :=
    ⟨rfl, d.kind, d.dir.1, d.dir.2, op, rc, ex, sc, pc, rel, .inr el, .inr ss, .inr tx,
      d.plain⟩
  cases store <;> exact ⟨Or.inr q, Or.inr ⟨rfl, el, d.kind⟩⟩

end IsaWitness.Std.SveV1
