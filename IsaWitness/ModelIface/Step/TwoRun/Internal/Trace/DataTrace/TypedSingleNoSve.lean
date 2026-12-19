/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.NoSveBridge
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.NoSveAppend
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ByteRanges

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
namespace TypedMem

theorem single_noSve {s t : State} {va : BitVec 64} {n : Nat} {w : Bool}
    (h3 : dataVATraceV3 (eventDelta s t) = [(some va.toNat, n, w)])
    (h2 : dataVATraceV2 (eventDelta s t) = [(some va.toNat, n, w)]) :
    Cycle.Proof.NoSveDataEventsV2 (eventDelta s t) ∧ runBytesV3 s t = runBytes s t ∧
      ∀ b, b ∈ runBytesV3 s t ↔ b ∈ accBytes [(w, va, n)] := by
  have he := h3.trans h2.symm
  refine ⟨noSveDataEventsV2_trace.mpr he, (runBytesV3_eq_iff_of_traceEq he).2, fun b => ?_⟩
  rw [runBytesV3, h3, traceBytes_one, accBytes_one]

theorem quiet_before {s u t : State} (pref : EventsPrefix s u) (post : EventsPrefix u t)
    (quiet : dataVATraceV3 (eventDelta s u) = []) :
    dataVATraceV3 (eventDelta s t) = dataVATraceV3 (eventDelta u t) ∧
    dataVATraceV2 (eventDelta s t) = dataVATraceV2 (eventDelta u t) := by
  have len := dataVATraceV3_length (eventDelta s u)
  rw [quiet, List.length_nil] at len
  have h2 := List.length_eq_zero_iff.mp (show (dataVATraceV2 (eventDelta s u)).length = 0 by omega)
  rw [pref.eventDelta_append post, dataVATraceV3_append, dataVATraceV2_append, quiet, h2]
  exact ⟨rfl, rfl⟩

end TypedMem
end IsaWitness.Std.Leak
