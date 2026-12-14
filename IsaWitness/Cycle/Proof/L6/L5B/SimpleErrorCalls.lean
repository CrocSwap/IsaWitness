/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L5B.BtiErrorCalls
public import IsaWitness.Cycle.Proof.L6.L5B.AlignErrorCalls
public import IsaWitness.Cycle.Proof.L6.L5B.AccessErrorCalls
public import IsaWitness.Cycle.Proof.L6.L5B.CensusFaultDefs
public import IsaWitness.Cycle.Proof.L6.L5B.PreGuardSets

@[expose] public noncomputable section

/-! # L6 Lane L5B (`M3`): `SimpleErrorCalls` — `SimpleErrorForm` & `simpleErrorCalls` (D1124) -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Cycle.Proof.L6.L5B
set_option autoImplicit false

/-- A form witness whose calls stay within `simpleErrorKinds` and whose cases satisfy
`ErrorOrder`. -/
def SimpleErrorForm {f : Form} (w : FormWitness f) : Prop :=
  (∀ k ∈ w.effects.calls, k ∈ simpleErrorKinds) ∧
  ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, ErrorOrder (cs.prog real x)

theorem simpleErrorCalls {Q : ∀ {α : Type}, State → Call α → Prop} {E : State → Prop}
    {W : Footprint} {r : State} {term : ∀ {α : Type}, Call α → Prop}
    (hBti : ErrorCalls @Q E W [.branchTargetException] r @term)
    (hAlign : ErrorCalls @Q E W alignCallKinds r @term)
    (hAccess : ErrorCalls @Q E W accessCallKinds r @term) :
    ErrorCalls @Q E W simpleErrorKinds r @term := by
  have hsub : ∀ k ∈ simpleErrorKinds,
      k ∈ [.branchTargetException] ++ (alignCallKinds ++ accessCallKinds) := by
    intro k hk
    simp only [simpleErrorKinds, alignCallKinds, accessCallKinds, List.mem_cons,
      List.not_mem_nil, List.mem_append, or_false] at hk ⊢
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  intro α a u hm hi hq
  exact ErrorCalls.subset hsub (ErrorCalls.append hBti
    (ErrorCalls.append hAlign hAccess)) a u hm hi hq

theorem simpleErrorForm_to_census {f : Form} {w : FormWitness f} (h : SimpleErrorForm w) :
    CensusFaultForm w := by
  refine ⟨?_, ?_, h.2⟩
  · intro k hk hbad
    have hm := h.1 k hk
    simp only [simpleErrorKinds, censusExcludedCalls, List.mem_cons, List.not_mem_nil,
      or_false] at hm hbad
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at hbad
  · intro htake
    have hm := h.1 .takeException htake
    simp [simpleErrorKinds] at hm

end IsaWitness.Cycle.Proof.L6.L5B
