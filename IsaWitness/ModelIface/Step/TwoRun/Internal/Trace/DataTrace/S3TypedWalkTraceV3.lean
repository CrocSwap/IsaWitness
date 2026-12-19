/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedMemDefs
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.WalkEventV3
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.NoSveBridge

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Translate
namespace IsaWitness.Std.Leak
set_option autoImplicit false
namespace Sve
theorem quiet {es : List Event} (he : ∀ e ∈ es, WalkEventV3 e)
    (off : ∀ e ∈ es, ∀ pa n va k tag, e = .memRead pa n va k tag → pa >>> 16 ≠ GIC_BASE.toNat) :
    dataVATraceV3 es = [] := by
  induction es with
  | nil => exact dataVATraceV3_nil
  | cons e es ih =>
    have h : dataVATraceV3 [e] = [] := by
      rcases he e List.mem_cons_self with g | h
      · cases e with
        | memRead pa n va k tag => exact (off _ List.mem_cons_self pa n va k tag rfl g).elim
        | _ => cases g
      · exact h
    change dataVATraceV3 ([e] ++ es) = []
    rw [dataVATraceV3_append, h, List.nil_append]
    exact ih (fun x hx => he x (List.mem_cons_of_mem _ hx)) (fun x hx => off x (List.mem_cons_of_mem
      _ hx))

end Sve

theorem TypedMem.Access.walk_eventsV3 {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {wr : Bool} (a : TypedMem.Access va n acc wr) {s : State} (ram : Cycle.DataMemoryBacked s)
    {c : Cfg} (cfg : cfgAt s va = some c) (aligned : Bool) {es : List Event}
    (walk : ∀ e ∈ es, WalkEventV3 e)
    (reads : ∀ pa k len v tag, Event.memRead pa len v k tag ∈ es →
      pa ∈ (translate c (memOf s) (accessOf acc aligned) va).reads) :
    dataVATraceV3 es = [] := by
  have nf : (accessOf acc aligned).fetch = false := by
    unfold accessOf
    rcases a.release.1 with h | h <;> rw [h] <;> rfl
  apply Sve.quiet walk
  rintro _ he pa len v k tag rfl
  have hb := ram.walkBacked va c cfg _ nf pa (reads _ _ _ _ _ he) 0 (by decide)
  exact beq_eq_false_iff_ne.mp (Bool.or_eq_false_iff.mp hb.2).1

end IsaWitness.Std.Leak
