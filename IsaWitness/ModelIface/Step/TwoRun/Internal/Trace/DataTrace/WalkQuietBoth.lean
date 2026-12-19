/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.S3TypedWalkTraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.WalkV3.Address

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.Leak
set_option autoImplicit false

private theorem quietOne {e : Event} (h : dataVATraceV3 [e] = []) :
    dataVATraceV2 [e] = [] := by
  cases e with
  | memRead _ _ _ k _ | memWrite _ _ _ k _ _ =>
    cases k with
    | AK_arch a => cases a <;> first | rfl | contradiction
    | _ => first | rfl | contradiction
  | _ => rfl

theorem quietV2_of_quietV3 {es : List Event} (h : dataVATraceV3 es = []) :
    dataVATraceV2 es = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change dataVATraceV3 ([e] ++ es) = [] at h
    rw [dataVATraceV3_append, List.append_eq_nil_iff] at h
    change dataVATraceV2 ([e] ++ es) = []
    rw [dataVATraceV2_append, quietOne h.1, ih h.2, List.nil_append]

theorem walkEventsOfRegs [IsaWitness.ModelIface.Step.StepFacts]
    {s u m : State} (ctrl : V3Scope.TScope s) (hr : u.regs = s.regs)
    {va : BitVec 64} {acc : AccessDescriptor} {aligned : Bool} {size : Int}
    {ad : AddressDescriptor} (el : acc.el = EL0)
    (run : AArch64_TranslateAddress va acc aligned size u = .ok ad m) :
    EventsPrefix u m ∧ ∀ e ∈ eventDelta u m, WalkEventV3 e := by
  have h : V3Scope.TScope u := by apply V3Scope.TScope.ofRegs ctrl <;> rw [hr]
  exact translateAddress_walkEventV3 va acc aligned size el u m ad
    h.1.1 h.1.2 h.2.1 h.2.2.1 h.2.2.2 run

end IsaWitness.Std.Leak
