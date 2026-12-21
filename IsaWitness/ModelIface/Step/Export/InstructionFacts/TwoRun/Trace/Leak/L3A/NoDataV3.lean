/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.NoDataV3.Defs
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.NoDataV3

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.NoDataV3
set_option autoImplicit false

theorem noDataV3_of_events_eq :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s t : IsaWitness.Std.State},
      Eq.{1} t.events s.events →
        And (IsaWitness.ModelIface.Step.Leak.L3A.EventsPrefix s t)
          (And (IsaWitness.ModelIface.Step.Leak.L3A.NoSveData s t)
            (Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s t))
              List.nil.{0})) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.noDataV3_of_events_eq

theorem noDataV3_trans :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] {s u t : IsaWitness.Std.State},
      And (IsaWitness.ModelIface.Step.Leak.L3A.EventsPrefix s u)
          (And (IsaWitness.ModelIface.Step.Leak.L3A.NoSveData s u)
            (Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s u))
              List.nil.{0})) →
        And (IsaWitness.ModelIface.Step.Leak.L3A.EventsPrefix u t)
            (And (IsaWitness.ModelIface.Step.Leak.L3A.NoSveData u t)
              (Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta u t))
                List.nil.{0})) →
          And (IsaWitness.ModelIface.Step.Leak.L3A.EventsPrefix s t)
            (And (IsaWitness.ModelIface.Step.Leak.L3A.NoSveData s t)
              (Eq.{1} (IsaWitness.Std.Leak.dataVATraceV3 (IsaWitness.Std.Leak.eventDelta s t))
                List.nil.{0})) :=
  @_root_.IsaWitness.ModelIface.Step.Leak.L3A.noDataV3_trans

theorem else_eq.{u} :
    ∀ [inst : Sail.ConcurrencyInterfaceV1.Arch]
      {motive : Sail.ConcurrencyInterfaceV1.Event → Sort u} (t : Sail.ConcurrencyInterfaceV1.Event)
      (memRead :
        (pa size : Nat) →
          (va : Option.{0} Nat) →
            (kind : Sail.ConcurrencyInterfaceV1.Access_kind inst.arch_ak) →
              (tag : Bool) →
                motive (Sail.ConcurrencyInterfaceV1.Event.memRead pa size va kind tag))
      (memWrite :
        (pa size : Nat) →
          (va : Option.{0} Nat) →
            (kind : Sail.ConcurrencyInterfaceV1.Access_kind inst.arch_ak) →
              (value : Option.{0} (BitVec (HMul.hMul.{0, 0, 0} (8 : Nat) size))) →
                (tag : Option.{0} Bool) →
                  motive (Sail.ConcurrencyInterfaceV1.Event.memWrite pa size va kind value tag))
      («else» : Nat.hasNotBit (nat_lit 768) t.ctorIdx → motive t)
      (h : Nat.hasNotBit (nat_lit 768) t.ctorIdx),
      Eq.{u} (IsaWitness.Std.Leak.dataVATraceV3._sparseCasesOn_1.{u} t memRead memWrite «else»)
        («else» h) :=
  @_root_.IsaWitness.Std.Leak.dataVATraceV3._sparseCasesOn_1.else_eq.{u}

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.Leak.L3A.NoDataV3
