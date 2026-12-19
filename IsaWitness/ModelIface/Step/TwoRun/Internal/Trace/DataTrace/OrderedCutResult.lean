/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.OrderedCutLift
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.NoSveBridge

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
theorem MemFaultCut.take_writes {s t L n wr ws} (h : MemFaultCut s t L n wr)
    (hp : wr <+: ws) : ws.take (writeVAs ((accBytes L).take n)).length = wr := by
  obtain ⟨tail, rfl⟩ := hp
  rw [← h.order, List.length_map, List.take_left]

theorem CutCoupled.done {H : Handler} {A : AccFnR} {W : WriteFnR} {p : Prog} {s f t : State}
    (h : CutCoupled H A W p s f) (hr : Prog.runWith (fun c => c.run) p s = .ok () t) :
    MemDoneCut s t (accLogR H A p f) (writeLogR H W p f) := by
  have hc := h.ordered
  rw [hr] at hc
  exact hc

theorem CutCoupled.abort {H : Handler} {A : AccFnR} {W : WriteFnR} {p : Prog} {s f t : State}
    (h : CutCoupled H A W p s f)
    (hr : Prog.runWith (fun c => c.run) p s = .error (.User (.Error_ExceptionTaken ())) t) :
    ∃ n, MemAbortCut s t (accLogR H A p f) n
      ((writeLogR H W p f).take (writeVAs ((accBytes (accLogR H A p f)).take n)).length) := by
  have hc := h.ordered
  rw [hr] at hc
  obtain ⟨-, n, wr, ha, hp⟩ := hc
  exact ⟨n, by rw [ha.1.take_writes hp]; exact ha⟩

theorem CutCoupled.orderedV3 {H : Handler} {A : AccFnR} {W : WriteFnR} {p : Prog} {s f : State}
    (h : CutCoupled H A W p s f)
    (hs : Cycle.Proof.NoSveDataEventsV2 (eventDelta s
      (Kit.Core.ObservationFrame.stateOf (Prog.runWith (fun c => c.run) p s)))) :
    OrderedCutV3 s (Prog.runWith (fun c => c.run) p s) (accLogR H A p f) (writeLogR H W p f) :=
  h.ordered.toV3_of_noSveDataEventsV2 hs

end IsaWitness.Std.Leak
