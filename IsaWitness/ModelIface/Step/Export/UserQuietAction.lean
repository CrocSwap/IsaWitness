/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.NoDataV3.Defs
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import ArmFull.SpecializationV1
public import IsaWitness.ModelIface.Step.UserQuietActionDefs
public import Sail.Common
public import ArmFull.Defs
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Internal.UserQuietActionDefs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.NoDataV3

/-! V3 data silence for non-memory actions, with both possible Sail outcomes. -/

@[expose] public noncomputable section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Leak
open IsaWitness.ModelIface.Step.Leak.L3A
namespace IsaWitness.ModelIface.Step.Export.UserQuiet
set_option autoImplicit false

variable {α β : Type}

theorem ReadOnly.readReg (r : ArmFull.RegisterRef α) : ReadOnly (ArmFull.readReg r) :=
  fun _ => rfl

theorem ReadOnly.get : ReadOnly (get : SailM State) := fun _ => rfl

theorem ReadOnly.pure (v : α) : ReadOnly (pure v : SailM α) := fun _ => rfl

theorem ReadOnly.throw (e : Sail.Error exception) : ReadOnly (throw e : SailM α) :=
  fun _ => rfl

theorem ReadOnly.bind {m : SailM α} {k : α → SailM β} (hm : ReadOnly m)
    (hk : ∀ v, ReadOnly (k v)) : ReadOnly (m >>= k) := by
  intro s
  specialize hm s
  change (match EStateM.bind m k s with
    | .ok _ t | .error _ t => t.events = s.events)
  unfold EStateM.bind
  cases h : m s <;> rw [h] at hm
  · rename_i v t
    change t.events = s.events at hm
    simp only
    have ht := hk v t
    cases he : k v t <;> rw [he] at ht <;> exact Eq.trans ht hm
  · exact hm

variable [IsaWitness.ModelIface.Step.StepFacts]

theorem quietActionV3 {m : SailM α} (h : ReadOnly m) (s : State) :
    (∀ v t, m s = .ok v t →
      t.events = s.events ∧ EventsPrefix s t ∧ NoSveData s t ∧
        dataVATraceV3 (eventDelta s t) = []) ∧
    (∀ e t, m s = .error e t →
      t.events = s.events ∧ EventsPrefix s t ∧ NoSveData s t ∧
        dataVATraceV3 (eventDelta s t) = []) := by
  specialize h s
  constructor <;> intro _ t run <;> rw [run] at h <;>
    exact ⟨h, noDataV3_of_events_eq h⟩

end IsaWitness.ModelIface.Step.Export.UserQuiet
