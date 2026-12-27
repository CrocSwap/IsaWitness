/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Release.Export.TwoRunInterruptHostReads

/-! Follow one successful reference run of an effect program from a related
actual state. Register functions see the agreed locations only, with EL2 in control on both sides,
so both runs take the same branches and make the same calls. A call of the actual run may
end in an exception that the reference did not take. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Interrupt.Replay
open IsaWitness.Std IsaWitness.ModelIface.Model
set_option autoImplicit false

section
variable {ε σ α β : Type} {x : EStateM ε σ α} {f : α → EStateM ε σ β} {s t : σ}

theorem bindEq {v : α} (h : x s = .ok v t) : (x >>= f) s = f v t := by
  change EStateM.bind x f s = _
  unfold EStateM.bind
  rw [h]

end

theorem occMemory {site : Nat} {r r' : State} {l : ChoiceLabel}
    (h : (PreSail.occLabel site : SailM ChoiceLabel) r = .ok l r') : r'.mem = r.mem := by
  unfold PreSail.occLabel at h
  cases h
  rfl

variable {Rel : State → State → Prop}
  {Stop : State → State → State → exception → State → Prop}
  {R W : List Loc} {okCall : {α : Type} → State → Call α → Prop}

/-- Skipping draw sites always succeeds. -/
theorem skipRun : ∀ (ks : List Nat) (a : State), ∃ b, skipSites ks a = .ok () b := by
  intro ks
  induction ks with
  | nil => exact fun a => ⟨a,rfl⟩
  | cons k ks ih =>
    intro a
    have one : ∃ l b, (PreSail.occLabel k : SailM ChoiceLabel) a = .ok l b := by
      unfold PreSail.occLabel
      exact ⟨_,_,rfl⟩
    obtain ⟨_,b,eq⟩ := one
    obtain ⟨c,rest⟩ := ih b
    exact ⟨c,(bindEq (f := fun _ => skipSites ks) eq).trans rest⟩

end IsaWitness.Release.Export.Interrupt.Replay
end
