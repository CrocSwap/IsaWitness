/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutV3Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false

theorem runBytesV3_eq {s t : State} (h : NoSveData s t) : runBytesV3 s t = runBytes s t := by
  unfold runBytesV3 runBytes
  rw [(projectionsV3_eq_V2 h).1]

theorem bytesV3_of_bytes {s t : State} {P : VByte → Prop} (h : NoSveData s t)
    (hb : ∀ b, b ∈ runBytes s t ↔ P b) : ∀ b, b ∈ runBytesV3 s t ↔ P b := by
  rw [runBytesV3_eq h]; exact hb

theorem eventsV3_of_events {s t : State} {L : List (Bool × BitVec 64 × Nat)} (h : NoSveData s t)
    (ev : EventsPrefix s t ∧ ∀ b, b ∈ runBytes s t ↔ b ∈ accBytes L) :
    EventsPrefix s t ∧ ∀ b, b ∈ runBytesV3 s t ↔ b ∈ accBytes L :=
  ⟨ev.1, bytesV3_of_bytes h ev.2⟩

theorem MemFaultCut.toV3 {s t : State} {L n Wr} (h : MemFaultCut s t L n Wr) (hs : NoSveData s t) :
    MemFaultCutV3 s t L n Wr :=
  ⟨h, bytesV3_of_bytes hs h.bytes⟩

theorem MemDoneCut.toV3 {s t : State} {L Wr} (h : MemDoneCut s t L Wr) (hs : NoSveData s t) :
    MemFaultCutV3 s t L (accBytes L).length Wr :=
  MemFaultCut.toV3 h hs

theorem MemAbortCut.toV3 {s t : State} {L n Wr} (h : MemAbortCut s t L n Wr) (hs : NoSveData s t) :
    MemFaultCutV3 s t L n Wr ∧ n < (accBytes L).length :=
  ⟨MemFaultCut.toV3 h.1 hs, h.2⟩

theorem OrderedCut.toV3 {s : State} {r : EStateM.Result (Sail.Error exception) State Unit} {L ws}
    (h : OrderedCut s r L ws) (hs : NoSveData s (Kit.Core.ObservationFrame.stateOf r)) :
      OrderedCutV3 s r L ws := by
  cases r with
  | ok _ t => exact MemDoneCut.toV3 h hs
  | error e t =>
    obtain ⟨he, n, wr, hc, hp⟩ := h
    obtain ⟨hc3, hn⟩ := MemAbortCut.toV3 hc hs
    exact ⟨he, n, wr, hc3, hn, hp⟩

end IsaWitness.Std.Leak
