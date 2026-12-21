/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.UserIrqEvents
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.OrderedCutV3Defs
import IsaWitness.ModelIface.Step.Cycle.Internal.L4.IrqNoDataV3
import IsaWitness.ModelIface.Step.Cycle.Internal.L3A.SyncEndNoDataV3
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.EventsPrefix
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat
public import IsaWitness.Cycle.Interface.SveV1.MExit

public section
namespace IsaWitness.Std.SveV1
open Sail ArmFull ArmFull.Functions UserView Leak
open IsaWitness.ModelIface.Step.Cycle.L3A
set_option autoImplicit false

variable {s x z u t : State}

theorem Quiet.ofEvents (eq : t.events = s.events) : Quiet dataVATraceV3 s t :=
  ⟨[], by rw [eq, List.append_nil], rfl⟩

theorem Quiet.around (pre : Quiet dataVATraceV3 s x) (body : EventsPrefix x z)
    (post : Quiet dataVATraceV3 z t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = dataVATraceV3 (eventDelta x z) := by
  obtain ⟨xs, left, a⟩ := pre
  obtain ⟨ys, right, b⟩ := post
  have l := EventsPrefix.of_append left
  have r := EventsPrefix.of_append right
  refine ⟨(l.trans body).trans r, ?_⟩
  rw [(l.trans body).eventDelta_append r, l.eventDelta_append body,
    dataVATraceV3_append, dataVATraceV3_append, eventDelta_of_append left,
    eventDelta_of_append right, a, b, List.nil_append, List.append_nil]

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- The post-exception user epilogue cannot add any data observation. Only its
SPE-idle component is needed from cycle epilogue readiness. -/
theorem takenEvents (idle : Register.SPESampleInFlight.get z.regs = false)
    (done : userEnd z = .ok () t) :
    EventsPrefix z t ∧ dataVATraceV3 (eventDelta z t) = [] := by
  obtain ⟨δ, eq, h⟩ := Quiet.ofEvents (userEnd_events idle done)
  exact ⟨EventsPrefix.of_append eq, by rw [eventDelta_of_append eq, h]⟩

theorem lateEvents (pre : Quiet dataVATraceV3 s x) (body : EventsPrefix x z)
    (idle : Register.SPESampleInFlight.get z.regs = false)
    (done : userEnd z = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = dataVATraceV3 (eventDelta x z) :=
  pre.around body (Quiet.ofEvents (userEnd_events idle done))

theorem retireEvents (pre : Quiet dataVATraceV3 s x) (body : EventsPrefix x z)
    (step : StepReady z) (pmu : retireEvent z = .ok () u) (done : userEnd u = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = dataVATraceV3 (eventDelta x z) := by
  obtain ⟨⟨δ, eq⟩, _, empty⟩ := retire_noDataV3 step pmu done
  exact pre.around body ⟨δ, eq, by rw [← eventDelta_of_append eq]; exact empty⟩

open IsaWitness.Chip IsaWitness.Chip.GB10 Cycle Exception.SvcDecode
variable [IsaWitness.ModelIface.Arch.UserIrqEvents.Facts]

theorem pollEvents {c : Translate.Cfg} {acc : AccessDescriptor} {req : InterruptReq}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (taken : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    EventsPrefix s t ∧ NoSveData s t ∧ dataVATraceV3 (eventDelta s t) = [] := by
  have phase : CycleExecReady s :=
    ⟨⟨H.ready.cfg.debugOff, ⟨H.ready.el0, H.ready.aarch64, H.ready.noAArch32Above,
      H.ready.securityEncoding, H.ready.aa64el0, H.ready.census.pmuCounters⟩,
      H.ready.cfg.cycleReady, H.hnoReset⟩, H.nonSecure⟩
  obtain ⟨i, m, _⟩ := matched
  have nmi := m.2.2 .FEAT_NMI false (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  have ras := m.2.2 .FEAT_RAS true (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  exact IsaWitness.ModelIface.Step.Cycle.L4.takePending_noDataV3 phase
    ⟨H.syncCfg.1, nmi, H.syncCfg.2.1, ras⟩ taken

/-- The preempt field follows from the existing cycle result and the matched poll. -/
theorem preemptQuiet {inv : Inventory} (cy : CycleFacts inv)
    (real : Type) [SailReal real] {w : BitVec 32} {k : DeltaKey}
    (start : TransferStart k s w)
    (run : (__TopLevel (real := real) () : SailM Unit) s = .ok () t)
    (absent : cycleA64Word s = none) : Quiet dataVATraceV3 s t := by
  obtain ⟨_, _, h⟩ := start.fetch
  obtain ⟨_, ok, _, path⟩ := cy real h start.matched start.aligned start.view k start.hit
  rw [run] at ok
  cases ok
  rcases path with ⟨_, req, _, taken⟩ | ⟨seen, _⟩
  · obtain ⟨⟨δ, eq⟩, _, quiet⟩ := pollEvents h start.matched taken
    exact ⟨δ, eq, by rw [← eventDelta_of_append eq]; exact quiet⟩
  · rw [absent] at seen
    cases seen

end IsaWitness.Std.SveV1
