/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleProof
public import IsaWitness.Base.Tools.STwoRun

/-!
# `ModelIface.Step.TwoRun.CycleDecode`: pairing `__DecodeExecute` (D1678, C6 b2.1)

* `SPairAt.tryCatch`: a `sailTryCatch` pairs when the body pairs and the handler pairs from every
  error-related pair (the same error in both runs); model errors other than `.User` are rethrown.
* `decodeRun_spair`: the model's decode run (`decodeRun`: `__DecodeA64` at `_PC`, and on `SEE`
  the model's own retry `ExecuteA64`) pairs, given pairings of the body and of the retry.
* `decodeExecute_spair`: `__DecodeExecute .__A64 w` pairs when neither run is halted (it is then
  `decodeRun w`: `decodeExecuteA64`). The body pairing is the per-form rules' job (b2.2).
Not a CT0 claim.
-/

public section
namespace IsaWitness.ModelIface.Step.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.TwoRun
set_option autoImplicit false

variable {er : Event → Event}

/-- `sailTryCatch` pairs when the body and the handler (from the error-end relation) pair. -/
theorem SPairAt.tryCatch {α β : Type} {Se Se₂ S' : SLab} {V : α → β → Prop}
    {m : SailM α} {m' : SailM β} {h : exception → SailM α} {h' : exception → SailM β}
    {s s' : State} (hle : Se.Le Se₂) (hm : SPairAt er Se S' V m m' s s')
    (hh : ∀ e t t', SLow Se t t' → SPairAt er Se₂ S' V (h e) (h' e) t t') :
    SPairAt er Se₂ S' V (sailTryCatch m h) (sailTryCatch m' h') s s' := by
  unfold SPairAt at hm ⊢
  show SResRel er Se₂ S' V s s' (EStateM.tryCatch m _ s) (EStateM.tryCatch m' _ s')
  simp only [EStateM.tryCatch]
  cases h₁ : m s with
  | ok a t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at hm; exact hm
    | error e t' => rw [h₁, h₂] at hm; exact hm.elim
  | error e t => cases h₂ : m' s' with
    | ok b t' => rw [h₁, h₂] at hm; exact hm.elim
    | error e' t' =>
      rw [h₁, h₂] at hm
      obtain ⟨rfl, ho, hl⟩ := hm
      cases e with
      | User u => exact SResRel.prefix ho (hh u _ _ hl)
      | _ => exact ⟨rfl, ho, hle _ _ hl⟩

variable {real : Type} [SailReal real]

/-- The decode body: `__DecodeA64` at the current `_PC`. -/
@[expose] noncomputable def decodeBody (w : BitVec 32) : SailM Unit := do
  let pc ← (( do readReg _PC ) : SailM (BitVec 64))
  __DecodeA64 (real := real) (BitVec.toNat pc) w

/-- The model's decode run pairs, given its body and its `SEE` retry pair. -/
theorem decodeRun_spair {S Se Se₂ S' : SLab} (w : BitVec 32) (hle : Se.Le Se₂)
    (hbody : SPairM er S Se S' Eq (decodeBody (real := real) w) (decodeBody (real := real) w))
    (hretry : SPairM er Se Se₂ S' Eq (ExecuteA64 (real := real) w)
      (ExecuteA64 (real := real) w)) :
    SPairM er S Se₂ S' Eq (decodeRun (real := real) w) (decodeRun (real := real) w) := by
  intro s s' hs
  refine SPairAt.tryCatch hle (hbody s s' hs) fun e t t' ht => ?_
  by_cases hsee : IsSEE e = true
  · simp only [hsee, ↓reduceIte]
    exact hretry t t' ht
  · simp only [hsee, Bool.false_eq_true, ↓reduceIte]
    exact ⟨rfl, SameObs.nil rfl rfl, hle _ _ ht⟩

variable [IsaWitness.ModelIface.Step.StepFacts]

/-- `__DecodeExecute .__A64 w` pairs when neither run is halted. -/
theorem decodeExecute_spair {S Se Se₂ S' : SLab} (w : BitVec 32) (hle : Se.Le Se₂)
    (hhalt : ∀ s, S.sinv s → haltedAt s.regs = false)
    (hbody : SPairM er S Se S' Eq (decodeBody (real := real) w) (decodeBody (real := real) w))
    (hretry : SPairM er Se Se₂ S' Eq (ExecuteA64 (real := real) w)
      (ExecuteA64 (real := real) w)) :
    SPairM er S Se₂ S' Eq (__DecodeExecute (real := real) .__A64 w)
      (__DecodeExecute (real := real) .__A64 w) := by
  intro s s' hs
  unfold SPairAt
  rw [decodeExecuteA64 real w s (hhalt s hs.2.1), decodeExecuteA64 real w s' (hhalt s' hs.2.2)]
  exact decodeRun_spair w hle hbody hretry s s' hs

end IsaWitness.ModelIface.Step.TwoRun
