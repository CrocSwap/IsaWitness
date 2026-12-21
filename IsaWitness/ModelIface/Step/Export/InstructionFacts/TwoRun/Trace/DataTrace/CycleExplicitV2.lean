/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.CycleExplicitV2.Defs
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV2

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CycleExplicitV2
set_option autoImplicit false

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
      Eq.{u} (IsaWitness.Std.Leak.dataVATraceV2._sparseCasesOn_1.{u} t memRead memWrite «else»)
        («else» h) :=
  @_root_.IsaWitness.Std.Leak.dataVATraceV2._sparseCasesOn_1.else_eq.{u}

theorem dataVATraceV2_append :
    ∀ (l1 l2 : List.{0} Sail.ConcurrencyInterfaceV1.Event),
      Eq.{1} (IsaWitness.Std.Leak.dataVATraceV2 (HAppend.hAppend.{0, 0, 0} l1 l2))
        (HAppend.hAppend.{0, 0, 0} (IsaWitness.Std.Leak.dataVATraceV2 l1)
          (IsaWitness.Std.Leak.dataVATraceV2 l2)) :=
  @_root_.IsaWitness.Std.Leak.dataVATraceV2_append

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.CycleExplicitV2
