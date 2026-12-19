/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.FlatDefs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadContract

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
theorem writeVAs_accBytes_read (va : BitVec 64) (k : Nat) : writeVAs (accBytes [(false, va, k)]) =
  [] := by
  simp [writeVAs, accBytes, List.filterMap_map, Function.comp_def]

namespace TypedMem.ReadContract
variable {D : State → Prop} (o : TypedMem.ReadContract D)
include o
theorem memRead_doneCut_of_events {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
  {pair : Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair) (hdis : D s)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (ev : EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes [(false, va, n)]) :
    MemDoneCut s t [(false, va, n)] [] ∧
      ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) := by
  obtain ⟨vals, same⟩ := o.flat hR hdis hrun
  refine ⟨⟨ev.1, Nat.le_refl _, ?_, ?_, ?_⟩, vals⟩
  · intro b; rw [List.take_length]; exact ev.2 b
  · rw [List.take_length, writeVAs_accBytes_read]; rfl
  · intro q hq b hz
    simp only [lastWrite, List.reverse_nil, List.find?_nil, Option.map_none]
    have bit : q.getLsbD 55 = false := by
      rw [BitVec.getLsbD, Nat.testBit_lt_two_pow (by omega)]
    rw [← same q bit]; exact hz

end TypedMem.ReadContract

variable (o : TypedMem.ReadOpen)
include o
theorem memRead_doneCut_of_events {s t : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
  {pair : Bool}
    {v : BitVec (n * 8)} (hR : ReadReady s va acc n pair) (hdis : DescDisjoint s)
    (hrun : (Mem.Call.readP va n acc pair).run s = .ok v t ∨
      (pair = false ∧ (Mem.Call.read va n acc).run s = .ok (cast (by rfl) v) t))
    (ev : EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes [(false, va, n)]) :
    MemDoneCut s t [(false, va, n)] [] ∧
      ∀ i < n, el0ReadByte? s (va + BitVec.ofNat 64 i) = some (v.extractLsb' (8 * i) 8) :=
  TypedMem.ReadContract.memRead_doneCut_of_events o.asContract hR hdis hrun ev

end IsaWitness.Std.Leak
