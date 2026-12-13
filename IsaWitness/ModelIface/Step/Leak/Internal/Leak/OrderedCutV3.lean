/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.OrderedCutV3Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.ObservationFrame.Defs
public import IsaWitness.ModelIface.Step.Shims

/-! # D369/A46: lifting events and cuts to the V3 data trace

With no SVE data event in the run, the V3 data trace is the V2 one (`projectionsV3_eq_V2`), so every
    byte fact
stated over `runBytes` holds over `runBytesV3`: the successful-call event agreement, `MemFaultCut`,
    the done and
abort cuts, and `OrderedCut`. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

theorem runBytesV3_eq {s t : State} (h : NoSveData s t) : runBytesV3 s t = runBytes s t := by
  unfold runBytesV3 runBytes
  rw [(projectionsV3_eq_V2 h).1]

/-- Any byte agreement over `runBytes` (e.g. the successful-call events of `Rel2.memCallV1R_bytes`)
    holds over V3. -/
theorem bytesV3_of_bytes {s t : State} {P : VByte → Prop} (h : NoSveData s t)
    (hb : ∀ b, b ∈ runBytes s t ↔ P b) : ∀ b, b ∈ runBytesV3 s t ↔ P b := by
  rw [runBytesV3_eq h]; exact hb

/-- Successful-call events: prefix and V3 byte agreement. -/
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
        OrderedCutV3 s r L ws :=
      by
  cases r with
  | ok _ t => exact MemDoneCut.toV3 h hs
  | error e t =>
    obtain ⟨he, n, wr, hc, hp⟩ := h
    obtain ⟨hc3, hn⟩ := MemAbortCut.toV3 hc hs
    exact ⟨he, n, wr, hc3, hn, hp⟩

end

end IsaWitness.Std.Leak
