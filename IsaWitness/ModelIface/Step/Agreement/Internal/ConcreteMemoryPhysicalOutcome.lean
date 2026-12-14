/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteMemoryDescriptorAgreement
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
namespace IsaWitness.Std.UserView.ConcreteMemoryPhysicalOutcome

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

public section

def SuccessProperty {α : Type} (P : α → Prop) (p : SailM α) : Prop :=
  ∀ s t r, p s = .ok r t → P r

theorem successPure {α : Type} {P : α → Prop} {a : α} (ha : P a) : SuccessProperty P (pure a) := by
  intro s t r hr
  change EStateM.Result.ok a s = .ok r t at hr
  cases hr
  exact ha

theorem successBind {α β : Type} {P : β → Prop} {p : SailM α} {k : α → SailM β}
    (hk : ∀ a, SuccessProperty P (k a)) : SuccessProperty P (p >>= k) := by
  intro s t r hr
  cases hp : p s with
  | ok a u => exact hk a u t r (by simpa only [Bind.bind, EStateM.bind, hp] using hr)
  | error err u =>
    simp only [Bind.bind, EStateM.bind, hp] at hr
    cases hr

theorem successBindKnown {α β : Type} {P : α → Prop} {Q : β → Prop}
    {p : SailM α} {k : α → SailM β} (hp : SuccessProperty P p)
    (hk : ∀ a, P a → SuccessProperty Q (k a)) : SuccessProperty Q (p >>= k) := by
  intro s t r hr
  cases hb : p s with
  | ok a u => exact hk a (hp s u a hb) u t r (by simpa only [Bind.bind, EStateM.bind, hb] using hr)
  | error err u =>
    simp only [Bind.bind, EStateM.bind, hb] at hr
    cases hr

theorem successIte {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {p q : SailM α}
    (hp : SuccessProperty P p) (hq : SuccessProperty P q) : SuccessProperty P (if c then p else q)
        :=
      by
  split <;> assumption

theorem bindOnSuccess {α β : Type} {V : List Loc} {p : SailM α} {k : α → SailM β}
    {P : α → Prop} (hp : SuccessProperty P p) (agree : ActionAgreement V SameNonRegs p)
    (next : ∀ a, P a → ActionAgreement V SameNonRegs (k a)) :
    ActionAgreement V SameNonRegs (p >>= k) := by
  intro s t ha hm
  have h := agree s t ha hm
  cases hs : p s with
  | ok a u =>
    cases ht : p t with
    | error err v => simp only [hs, ht, ResRel] at h
    | ok b v =>
      simp only [hs, ht, ResRel] at h
      obtain ⟨rfl, same, related⟩ := h
      simpa only [Bind.bind, EStateM.bind, hs, ht] using next a (hp s u a hs) u v same related
  | error err u =>
    cases ht : p t with
    | ok b v => simp only [hs, ht, ResRel] at h
    | error err' v =>
      simpa only [Bind.bind, EStateM.bind, hs, ht, ResRel] using h

theorem scopedBindOnSuccess {α β : Type} {reads : List Loc}
    {p : SailM α} {k : α → SailM β} {P : α → Prop}
    (hp : SuccessProperty P p) (agree : ActionRequires reads p)
    (next : ∀ a, P a → ActionRequires reads (k a)) :
    ActionRequires reads (p >>= k) := by
  unfold ActionRequires
  intro V mem
  exact bindOnSuccess hp (actionRequires_run agree mem)
    (fun a h => actionRequires_run (next a h) mem)

theorem successMap {α β : Type} {p : SailM α} {f : α → β} {P : α → Prop} {Q : β → Prop}
    (hp : SuccessProperty P p) (implies : ∀ a, P a → Q (f a)) :
    SuccessProperty Q (f <$> p) := by
  change SuccessProperty Q (p >>= fun a => pure (f a))
  exact successBindKnown hp (fun a ha => successPure (implies a ha))

private def isOkay {α ε : Type} (r : Result α ε) : Prop :=
  ∃ a, r = .Ok a

private theorem transportReadOkay {n va pa : Nat} {ts : Type}
    (req : Mem_read_request n va (BitVec pa) ts Arch.arch_ak) :
    SuccessProperty isOkay (show SailM _ from PreSail.sail_mem_read req) := by
  unfold PreSail.sail_mem_read
  refine successBind (fun _ => successBind (fun v => ?_))
  exact successPure ⟨v, rfl⟩

private theorem transportWriteOkay {n va pa : Nat} {ts : Type}
    (req : Mem_write_request n va (BitVec pa) ts Arch.arch_ak) :
    SuccessProperty isOkay (show SailM _ from PreSail.sail_mem_write req) := by
  unfold PreSail.sail_mem_write
  refine successBind (fun _ => ?_)
  cases h : req.value
  all_goals
    simp only [h]
    refine successBind (fun v => ?_)
    exact successPure ⟨some v, rfl⟩

theorem readStatus (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (info : Option TranslationInfo) :
    SuccessProperty (fun v => v.1.statuscode = .Fault_None) (PhysMemRead ad n acc info) := by
  unfold PhysMemRead
  refine successIte (successBind (fun _ => successPure rfl)) (successIte (successPure rfl) ?_)
  refine successBindKnown (transportReadOkay _) (fun r h => ?_)
  obtain ⟨_, rfl⟩ := h
  exact successPure rfl

theorem writeStatus (ad : AddressDescriptor) (n : Nat) (acc : AccessDescriptor)
    (info : Option TranslationInfo) (data : BitVec (8 * n)) :
    SuccessProperty (fun v => v.statuscode = .Fault_None) (PhysMemWrite ad n acc info data) := by
  unfold PhysMemWrite
  refine successIte (successBind (fun _ => successPure rfl)) (successIte (successPure rfl) ?_)
  refine successBindKnown (transportWriteOkay _) (fun r h => ?_)
  obtain ⟨_, rfl⟩ := h
  exact successPure rfl


end
end IsaWitness.Std.UserView.ConcreteMemoryPhysicalOutcome
