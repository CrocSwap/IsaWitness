/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.Sve.S3ByteWalkTrace
public import IsaWitness.Std.UserView.Leak.Internal.Leak.SveByteSingle
import all IsaWitness.Std.Cycle.Proof.S3TypedSingleBytes
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1RRel2

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak.Sve
set_option autoImplicit false
variable {W : Footprint} {sX s t : State} {va : BitVec 64} {acc : AccessDescriptor} {v : BitVec (1 * 8)}

public theorem read_trace (hq : SveByteReadQ s 1 acc)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s) (hr : Mem_read va 1 acc s = .ok v t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, 1, false)] := by
  have hmem := memPremises_of_execInvW ram inv mem
  obtain ⟨u, m, w, reg, memEq, ev, ran, last⟩ := read_byte_single hmem.lse2 hr
  obtain ⟨c, scope⟩ := sveByteReadQ_scope ram inv hq va
  have kind : DataKind acc.acctype := .inr (.inr hq.2.1)
  have walk := walk_trace scope kind (.inl hq.2.2.2.1) ram inv wb (TypedMem.controls ram inv host) true
  obtain ⟨hp, hd⟩ := single_read_trace va 1 acc true false u m w kind
    (by rw [reg]; exact hmem.noMTE2) (by rw [reg]; exact TypedMem.noTme inv)
    (by rw [reg]; exact inv.1.1.1.1.off.speIdle)
    (fun a b ad h1 h2 => walk a b ad (h1.trans reg) (h2.trans memEq)) ran
  have he : t.events = m.events := last
  refine ⟨((EventsPrefix.of_eq ev).trans hp).trans (EventsPrefix.of_eq he), ?_⟩
  have same : eventDelta s t = eventDelta u m := by unfold eventDelta; rw [ev, he]
  rw [same, hd]

public theorem write_trace (hq : SveByteWriteQ s 1 acc)
    (ram : DataMemoryBacked sX) (mem : Mem.Store.MemPremises sX)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20)
    (wb : WBMap sX) (inv : ExecInvW W sX s) (hr : Mem_set va 1 acc v s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, 1, true)] := by
  have hmem := memPremises_of_execInvW ram inv mem
  obtain ⟨u, w, reg, memEq, ev, ran⟩ := write_byte_single hmem.lse2 hr
  obtain ⟨c, scope⟩ := sveByteWriteQ_scope ram inv hq va
  have kind : DataKind acc.acctype := .inr (.inr hq.2.1)
  have walk := walk_trace scope kind (.inr hq.2.2.1) ram inv wb (TypedMem.controls ram inv host) true
  obtain ⟨hp, hd⟩ := single_write_trace va 1 acc true false w u t kind
    (by rw [reg]; exact hmem.noMTE2) (by rw [reg]; exact TypedMem.noTme inv)
    (by rw [reg]; exact inv.1.1.1.1.off.speIdle)
    (fun a b ad h1 h2 => walk a b ad (h1.trans reg) (h2.trans memEq)) ran
  have he : t.events = t.events := rfl
  refine ⟨((EventsPrefix.of_eq ev).trans hp).trans (EventsPrefix.of_eq he), ?_⟩
  have same : eventDelta s t = eventDelta u t := by unfold eventDelta; rw [ev]
  rw [same, hd]

end IsaWitness.Std.Leak.Sve
