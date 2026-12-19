/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedSingleNoSve
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutCall
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TraceBind
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.ExclusiveMonitor

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
open IsaWitness.Std.Mem.ExclusiveMonitor
namespace IsaWitness.Std.Leak
set_option autoImplicit false
namespace TypedMem

theorem passAt_silent [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusiveMonitor.Facts]
    (ad : AddressDescriptor) {s t : State} {b : Bool} (h : passAt ad s = .ok b t) :
    t.events = s.events ∧ t.mem = s.mem ∧ t.regs = s.regs := by
  rw [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusiveMonitor.Facts.passAt_run] at h
  dsimp only at h
  split at h <;> cases h <;> exact ⟨rfl, rfl, rfl⟩

theorem silent_events_cutV3 {s t : State}
    (pref : EventsPrefix s t)
    (h3 : dataVATraceV3 (eventDelta s t) = [])
    (hframe : ∀ q : BitVec 64, q.toNat < 2 ^ 55 → ∀ b,
      el0ReadByte? t q = some b → el0ReadByte? s q = some b) :
    MemFaultCutV3 s t [] 0 [] ∧ Cycle.Proof.NoSveDataEventsV2 (eventDelta s t) := by
  have len := dataVATraceV3_length (eventDelta s t)
  rw [h3, List.length_nil] at len
  have h2 := List.length_eq_zero_iff.mp (show (dataVATraceV2 (eventDelta s t)).length = 0 by omega)
  have hns : Cycle.Proof.NoSveDataEventsV2 (eventDelta s t) :=
    noSveDataEventsV2_trace.mpr (h3.trans h2.symm)
  refine ⟨⟨⟨pref, Nat.le_refl _, ?_, ?_, ?_⟩, ?_⟩, hns⟩
  · intro b; simp [runBytes, h2, traceBytes, accBytes]
  · simp [accBytes, writeVAs]
  · intro q hq b hb; exact hframe q hq b hb
  · intro b; simp [runBytesV3, h3, traceBytes, accBytes]

theorem setMonitor_traceV3 {s t : State} {va : BitVec 64} {n : Int}
    (h : setMonitor va n s = .ok () t)
    (hchk : ∀ u v, addressCheck .MemOp_LOAD va n (fun _ => pure ()) u = .ok () v →
      EventsPrefix u v ∧ dataVATraceV3 (eventDelta u v) = []) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
    dataVATraceV2 (eventDelta s t) = [] ∧ Cycle.Proof.NoSveDataEventsV2 (eventDelta s t) := by
  unfold setMonitor at h
  obtain ⟨_, u, hw, hc⟩ := bind_ok_elim h
  have hev : u.events = s.events := by
    simp only [writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet] at hw
    cases hw; rfl
  obtain ⟨pref, h3⟩ := hchk u t hc
  have pref' : EventsPrefix s t := (EventsPrefix.of_eq hev).trans pref
  have h3' : dataVATraceV3 (eventDelta s t) = [] := by
    simpa [eventDelta, hev] using h3
  have len := dataVATraceV3_length (eventDelta s t)
  rw [h3', List.length_nil] at len
  have h2 := List.length_eq_zero_iff.mp (show (dataVATraceV2 (eventDelta s t)).length = 0 by omega)
  exact ⟨pref', h3', h2, noSveDataEventsV2_trace.mpr (h3'.trans h2.symm)⟩

theorem passMonitor_traceV3 [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.ExclusiveMonitor.Facts]
    {s t : State} {va : BitVec 64} {n : Int} {b : Bool}
    (h : passMonitor va n s = .ok b t)
    (hchk : addressCheck .MemOp_STORE va n (fun d => do
        if IsFault d then AArch64_Abort va d.fault
        passAt d) s = .ok b t →
      ∃ u0 ad0, EventsPrefix s u0 ∧ dataVATraceV3 (eventDelta s u0) = [] ∧
        passAt ad0 u0 = .ok b t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧
    dataVATraceV2 (eventDelta s t) = [] ∧ Cycle.Proof.NoSveDataEventsV2 (eventDelta s t) := by
  obtain ⟨u0, ad0, pref, h3, hp⟩ := hchk h
  obtain ⟨hev, _, _⟩ := passAt_silent ad0 hp
  have pref' : EventsPrefix s t := pref.trans (EventsPrefix.of_eq hev)
  have h3' : dataVATraceV3 (eventDelta s t) = [] := by
    simpa [eventDelta, hev] using h3
  have len := dataVATraceV3_length (eventDelta s t)
  rw [h3', List.length_nil] at len
  have h2 := List.length_eq_zero_iff.mp (show (dataVATraceV2 (eventDelta s t)).length = 0 by omega)
  exact ⟨pref', h3', h2, noSveDataEventsV2_trace.mpr (h3'.trans h2.symm)⟩

theorem coupleSetExclusive
    {H : Handler} {s t f g : State} {va : BitVec 64} {n : Nat}
    {op : State → Call Unit} {k : Unit → Prog}
    (flatOp : op f = .mem (.setExclusive va n))
    (cut : MemFaultCutV3 s t [] 0 [])
    (real : (op s).run s = .ok () t) (flat : H (op f) f = .ok () g)
    (next : CutCoupled H plainAccsR plainWritesR (k ()) t g) :
    CutCoupled H plainAccsR plainWritesR (.call op k) s f := by
  refine CutCoupled.call_ok (c := op) (k := k) (H := H) flat real ?_ next
  rw [flatOp]
  exact cut.1

theorem coupleExclusivePass
    {H : Handler} {s t f g : State} {va : BitVec 64} {n : Nat} {b : Bool}
    {op : State → Call Bool} {k : Bool → Prog}
    (flatOp : op f = .mem (.exclusivePass va n))
    (cut : MemFaultCutV3 s t [] 0 [])
    (real : (op s).run s = .ok b t) (flat : H (op f) f = .ok b g)
    (next : CutCoupled H plainAccsR plainWritesR (k b) t g) :
    CutCoupled H plainAccsR plainWritesR (.call op k) s f := by
  refine CutCoupled.call_ok (c := op) (k := k) (H := H) flat real ?_ next
  rw [flatOp]
  exact cut.1

end TypedMem
end IsaWitness.Std.Leak
