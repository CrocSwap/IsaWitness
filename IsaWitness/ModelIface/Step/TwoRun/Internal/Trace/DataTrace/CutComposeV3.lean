/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutCompose
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutV3Defs

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

theorem runBytesV3_split {s m t : State} (h1 : EventsPrefix s m) (h2 : EventsPrefix m t) :
    runBytesV3 s t = runBytesV3 s m ++ runBytesV3 m t := by
  simp only [runBytesV3, EventsPrefix.eventDelta_append h1 h2, dataVATraceV3_append, traceBytes,
    List.flatMap_append]

theorem MemFaultCutV3.mem_iff {s t : State} {L k W} (h : MemFaultCutV3 s t L k W) (b : VByte) :
    b ∈ runBytesV3 s t ↔ b ∈ runBytes s t :=
  (h.2 b).trans (h.1.bytes b).symm

theorem MemFaultCutV3.after_done {s t z : State} {L K k W V}
    (h : MemFaultCutV3 s t L (accBytes L).length W) (g : MemFaultCutV3 t z K k V) :
    MemFaultCutV3 s z (L ++ K) ((accBytes L).length + k) (W ++ V) := by
  have cut := MemFaultCut.after_done h.1 g.1
  refine ⟨cut, fun b => Iff.trans ?_ (cut.bytes b)⟩
  rw [runBytesV3_split h.1.events g.1.events, runBytes_split h.1.events g.1.events,
    List.mem_append, List.mem_append, h.mem_iff, g.mem_iff]

theorem MemFaultCutV3.suffix {s t : State} {L k W}
    (h : MemFaultCutV3 s t L k W) (lt : k < (accBytes L).length)
    (K : List (Bool × BitVec 64 × Nat)) :
    MemFaultCutV3 s t (L ++ K) k W ∧ k < (accBytes (L ++ K)).length := by
  have cut := MemAbortCut.suffix ⟨h.1, lt⟩ K
  exact ⟨⟨cut.1, fun b => (h.mem_iff b).trans (cut.1.bytes b)⟩, cut.2⟩

theorem OrderedCutV3.prepend {s u : State} {r L K ws vs}
    (hd : MemFaultCutV3 s u L (accBytes L).length ws)
    (hc : OrderedCutV3 u r K vs) : OrderedCutV3 s r (L ++ K) (ws ++ vs) := by
  cases r with
  | ok =>
    unfold OrderedCutV3
    rw [accBytes_split, List.length_append]
    exact hd.after_done hc
  | error =>
    obtain ⟨he, n, wr, ha, lt, rest, rfl⟩ := hc
    exact ⟨he, _, _, hd.after_done ha, by rw [accBytes_split, List.length_append]; omega,
      rest, List.append_assoc ..⟩

theorem OrderedCutV3.before {s u : State} {r K vs} (hd : MemFaultCutV3 s u [] 0 [])
    (hc : OrderedCutV3 u r K vs) : OrderedCutV3 s r K vs :=
  OrderedCutV3.prepend hd hc

end IsaWitness.Std.Leak
