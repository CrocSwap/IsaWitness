/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TraceBytes
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.EventsPrefix

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.EventsPrefix
set_option autoImplicit false

theorem eventDelta_append :
    ∀ {s m t : IsaWitness.Std.State},
      IsaWitness.Std.Leak.EventsPrefix s m →
        IsaWitness.Std.Leak.EventsPrefix m t →
          Eq.{1} (IsaWitness.Std.Leak.eventDelta s t)
            (HAppend.hAppend.{0, 0, 0} (IsaWitness.Std.Leak.eventDelta s m)
              (IsaWitness.Std.Leak.eventDelta m t)) :=
  @_root_.IsaWitness.Std.Leak.EventsPrefix.eventDelta_append

theorem of_append :
    ∀ {s t : IsaWitness.Std.State} {δ : List.{0} Sail.ConcurrencyInterfaceV1.Event},
      Eq.{1} (Array.toList.{0} t.events)
          (HAppend.hAppend.{0, 0, 0} (Array.toList.{0} s.events) δ) →
        IsaWitness.Std.Leak.EventsPrefix s t :=
  @_root_.IsaWitness.Std.Leak.EventsPrefix.of_append

theorem of_eq :
    ∀ {s t : IsaWitness.Std.State}, Eq.{1} t.events s.events → IsaWitness.Std.Leak.EventsPrefix s t :=
  @_root_.IsaWitness.Std.Leak.EventsPrefix.of_eq

theorem refl :
    ∀ (s : IsaWitness.Std.State), IsaWitness.Std.Leak.EventsPrefix s s :=
  @_root_.IsaWitness.Std.Leak.EventsPrefix.refl

theorem trans :
    ∀ {s m t : IsaWitness.Std.State},
      IsaWitness.Std.Leak.EventsPrefix s m →
        IsaWitness.Std.Leak.EventsPrefix m t → IsaWitness.Std.Leak.EventsPrefix s t :=
  @_root_.IsaWitness.Std.Leak.EventsPrefix.trans

theorem eventDelta_of_append :
    ∀ {s t : IsaWitness.Std.State} {δ : List.{0} Sail.ConcurrencyInterfaceV1.Event},
      Eq.{1} (Array.toList.{0} t.events)
          (HAppend.hAppend.{0, 0, 0} (Array.toList.{0} s.events) δ) →
        Eq.{1} (IsaWitness.Std.Leak.eventDelta s t) δ :=
  @_root_.IsaWitness.Std.Leak.eventDelta_of_append

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.EventsPrefix
