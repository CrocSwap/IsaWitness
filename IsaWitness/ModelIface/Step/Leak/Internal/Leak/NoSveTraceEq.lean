/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Leak.Internal.Leak.OrderedCutV3Defs
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV2
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.CycleExplicitV3
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.DataVATraceV3
import IsaWitness.ModelIface.Step.Leak.Internal.Leak.SveDataEvent
public import IsaWitness.ModelIface.Step.Shims

/-! # D369/A46: no SVE data event iff the V2 and V3 data traces agree

V3 counts exactly the SVE data events on top of V2. So the V3 trace length is the V2 length plus the
    number of SVE
data events (`dataVATraceV3_length`), and equal traces leave none (`noSveData_of_traceEq`). With
`projectionsV3_eq_V2` this is an equivalence (`noSveData_iff_traceEq`). -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Leak
set_option autoImplicit false

public section

theorem dataVATrace_single_length (e : Event) :
    (dataVATraceV3 [e]).length = (dataVATraceV2 [e]).length + (if sveDataEvent e then 1 else 0) :=
      by
  cases e with
  | memRead _ _ _ k _ | memWrite _ _ _ k _ _ =>
    cases k with
    | AK_arch a => cases a <;> rfl
    | _ => rfl
  | _ => rfl

theorem dataVATraceV3_length (es : List Event) :
    (dataVATraceV3 es).length = (dataVATraceV2 es).length + (es.filter sveDataEvent).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [show e :: es = [e] ++ es from rfl, dataVATraceV3_append, dataVATraceV2_append, List.length_append,
      List.length_append, dataVATrace_single_length, ih, List.filter_append, List.length_append]
    cases h : sveDataEvent e <;> simp [h] <;> omega

/-- **Equal V2/V3 data traces mean no SVE data event.** -/
theorem noSveData_of_traceEq {s t : State}
    (h : dataVATraceV3 (eventDelta s t) = dataVATraceV2 (eventDelta s t)) : NoSveData s t := by
  have hl := dataVATraceV3_length (eventDelta s t)
  rw [h] at hl
  have h0 : ((eventDelta s t).filter sveDataEvent).length = 0 := by omega
  intro e he
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff] at h0
  simpa using h0 e he

theorem noSveData_iff_traceEq {s t : State} :
    NoSveData s t ↔ dataVATraceV3 (eventDelta s t) = dataVATraceV2 (eventDelta s t) :=
  ⟨fun h => (projectionsV3_eq_V2 h).1, noSveData_of_traceEq⟩

/-- The `runBytes` form: equal V2/V3 run bytes from equal traces. -/
theorem runBytesV3_eq_iff_of_traceEq {s t : State}
    (h : dataVATraceV3 (eventDelta s t) = dataVATraceV2 (eventDelta s t)) :
    NoSveData s t ∧ runBytesV3 s t = runBytes s t :=
  ⟨noSveData_of_traceEq h, by unfold runBytesV3 runBytes; rw [h]⟩

end

end IsaWitness.Std.Leak
