/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.ProjStep
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# The projection theorem for the model's decode-execute

`witness_projStep`: for a form bundle `W : FormWitness form`
    (v2.4: `W.step : W.spec.Step`, lawful or not), a
liftable effect list and a call interpretation whose handler is Sail's own
    (`I.H c = c.run` for every call), two runs of the
model's `__DecodeA64` on the form's encoding, from ready states that agree on `V` and are
    `M`-related, end related.
The carrier carries `SailReal.Laws` (needed when `W.spec.lawful`; harmless otherwise).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
noncomputable section

/-- Runs agree for pointwise-equal handlers. -/
theorem Prog.runWith_congr {H H' : Handler} (e : ∀ {α : Type} (c : Call α), H c = H' c) (p : Prog)
    (s : State) :
    Prog.runWith H p s = Prog.runWith H' p s := by
  induction p generalizing s with
  | done => rfl
  | setRegs g fp k ih => simp only [Prog.runWith, ih]
  | bump site k ih => simp only [Prog.runWith, ih]
  | skip ks k ih => simp only [Prog.runWith, ih]
  | peek f k ih => simp only [Prog.runWith, ih]
  | choose site u k ih =>
    unfold Prog.runWith
    rcases u.run (nextLabel site s) (bumpState site s) with ⟨v, t⟩ | ⟨e, t⟩
    · exact ih v t
    · rfl
  | test c t e iht ihe => simp only [Prog.runWith]; split <;> simp only [iht, ihe]
  | call c k ih =>
    unfold Prog.runWith
    rw [e (c s)]
    rcases H' (c s) s with ⟨v, t⟩ | ⟨e, t⟩
    · exact ih v t
    · rfl
  | raise e => rfl

/-- A form's step theorem in its lawful form, whichever form `W.step` takes. -/
theorem FormWitness.stepLawful {form : Form} (W : FormWitness form) : StepTheoremLawful W.spec := by
  have h := W.step
  unfold FormSpec.Step at h
  split at h
  · exact h
  · exact StepTheorem.lawful h

/-- **The projection theorem for the model's decode-execute.** -/
theorem witness_projStep (P : LiftProfile) {form : Form} (W : FormWitness form)
    (h : liftable P W.spec W.effects = true)
    (hfr : ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
      (c.prog real x).FramesOK)
    {V : List Loc} (I : Interp V P.calls)
        (hH : ∀ {α : Type} (c : Call α), I.H c = c.run)
    (hV : ∀ l ∈ readClass P W.spec, l ∈ V) (hov : OverlapOK V (writeClass P)) :
    ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : W.spec.Fields)
        (pc : Int)
      (s s' : State), UserReady form s → UserReady form s' → c.ctx.Holds s.regs → c.ctx.Holds
          s'.regs →
      Agree V s.regs s'.regs → I.M s s' →
      ResRel V I.M ((__DecodeA64 (real := real) pc (W.spec.encode x) : SailM Unit) s)
        ((__DecodeA64 (real := real) pc (W.spec.encode x) : SailM Unit) s') := by
  intro c hc real _ _ x pc s s' hr hr' hx hx' ha hm
  have hs := FormWitness.stepLawful W c hc real x pc
  rw [hs s hr hx, hs s' hr' hx', Prog.run_eq_runWith, Prog.run_eq_runWith,
    ← Prog.runWith_congr hH, ← Prog.runWith_congr hH]
  exact liftable_projStep P W.spec W.effects h I hV hov hfr c hc real x s s' ha hm

end
end IsaWitness.Std.UserView

