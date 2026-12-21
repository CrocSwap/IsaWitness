/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Trace.WalkV3.Scope.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.Walk.Pair.Defs
public import IsaWitness.ModelIface.Step.Interface.Observation
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Step.Interface.CT.Event
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Translate
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.WalkQuietBoth

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak
namespace IsaWitness.Std.CT
set_option autoImplicit false

private theorem redact (e : Event) : slot (eraseValue e) = slot e := by
  cases e with
  | memWrite _ _ _ k _ _ => cases k <;> rfl
  | _ => rfl

theorem slots_of_erased {es fs : List Event}
    (h : es.map eraseValue = fs.map eraseValue) : es.map slot = fs.map slot := by
  have eq := congrArg (List.map slot) h
  simpa only [List.map_map, Function.comp_def, redact] using eq

variable [IsaWitness.ModelIface.Step.StepFacts]
variable {s t u v : State} {va : BitVec 64} {acc : AccessDescriptor}
variable {aligned : Bool} {n : Int} {a b : AddressDescriptor}

/-- Prefix integrity is obtained from the successful calls themselves. -/
theorem walkPrefix (ctrl : V3Scope.TScope s) (el : acc.el = EL0)
    (run : AArch64_TranslateAddress va acc aligned n s = .ok a u) :
    AppendsEvents s u (eventDelta s u) := by
  obtain ⟨⟨es, he⟩, _⟩ := walkEventsOfRegs ctrl rfl el run
  rw [eventDelta_of_appends (events := es) he]
  exact he

/-- Preserve ordered slots including unsuccessful coverage checks. Only the left
translation's descriptor reads require a memory agreement proof. -/
theorem walkSlots (cs : V3Scope.TScope s) (ct : V3Scope.TScope t)
    (el : acc.el = EL0) (pair : WalkPair s t)
    (left : AArch64_TranslateAddress va acc aligned n s = .ok a u)
    (right : AArch64_TranslateAddress va acc aligned n t = .ok b v)
    (agree : ReadsAgree s t (eventDelta s u)) :
    a = b ∧ AppendsEvents s u (eventDelta s u) ∧ AppendsEvents t v (eventDelta t v) ∧
    (eventDelta s u).map slot = (eventDelta t v).map slot ∧ WalkPairAfter s t u v := by
  have walk := walkLeak_of_releaseControls V3Scope.TScope (fun _ h => h.2)
  obtain ⟨eq, events, regs, oracle, occ, memory⟩ :=
    walk s t va acc aligned n a b u v cs cs.1.1 cs.1.2 el pair.regs pair.oracle
      pair.occurrences left right agree
  exact ⟨eq, walkPrefix cs el left, walkPrefix ct el right, slots_of_erased events,
    ⟨regs, oracle, occ⟩, memory⟩

theorem walkCuts (cs : V3Scope.TScope s) (ct : V3Scope.TScope t)
    (el : acc.el = EL0) (pair : WalkPair s t)
    (left : AArch64_TranslateAddress va acc aligned n s = .ok a u)
    (right : AArch64_TranslateAddress va acc aligned n t = .ok b v)
    (agree : ReadsAgree s t (eventDelta s u)) (ok : Covered (eventDelta s u)) :
    a = b ∧ Cut s u (eventDelta s u) ∧ Cut t v (eventDelta t v) ∧
    (eventDelta s u).map slot = (eventDelta t v).map slot ∧ WalkPairAfter s t u v := by
  obtain ⟨eq, pre, post, slots, out⟩ := walkSlots cs ct el pair left right agree
  exact ⟨eq, ⟨pre, ok⟩, ⟨post, by rw [Covered, ← slots]; exact ok⟩, slots, out⟩

end IsaWitness.Std.CT
