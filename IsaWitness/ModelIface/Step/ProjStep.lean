/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.ProjStep.Defs
import IsaWitness.ModelIface.Step.ProjStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.UserView.LocAlg.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Copy
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg.Comm.Field
public import IsaWitness.ModelIface.Step.Kit.UserView.Liftable
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# The generic projection theorem for effect programs, over any call interpretation

`Prog.runWith H` runs an effect program with the calls interpreted by `H`; `Prog.run` is the
    instance
`H := Call.run` (Sail's sequential semantics), `Prog.run_eq_runWith`. `projStep` is stated for an
    arbitrary
interpretation `I : Interp V cs`
    (a handler with congruence facts for the allowed call kinds `cs`, relative to a
relation `M` on the non-register
    state): two runs of a program from states that agree on the registers `V` and are
`M`-related end with equal values or equal errors, agree on `V` and are `M`-related. The weak-memory
    layer plugs in a
different `Interp` without touching the per-form facts; the sequential memory through the Translate
    view is one
instance.

Hypotheses on the program: it reads only `R ⊆ V` (`Prog.Reads`, schema), writes only `W` with
    `OverlapOK V W`
(`Prog.Writes`), and calls only kinds in `cs` (`Prog.Calls`). The proof is one induction over the
    program.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
noncomputable section

/-- The schema's run is the run with Sail's own call semantics. -/
theorem Prog.run_eq_runWith (p : Prog) (s : State) : p.run s = Prog.runWith (fun c => c.run) p s :=
  by
  induction p generalizing s with
  | done => rfl
  | setRegs g fp k ih => simp only [Prog.run_setRegs, Prog.runWith, ih]
  | bump site k ih => simp only [Prog.run_bump, Prog.runWith, ih]
  | skip ks k ih => simp only [Prog.run_skip, Prog.runWith, ih]
  | peek f k ih => simp only [Prog.run_peek, Prog.runWith, ih]
  | choose site u k ih =>
    rw [Prog.run_choose]; unfold Prog.runWith
    rcases u.run (nextLabel site s) (bumpState site s) with ⟨v, t⟩ | ⟨e, t⟩
    · exact ih v t
    · rfl
  | test c t e iht ihe => simp only [Prog.run_test, Prog.runWith]; split <;> simp only [iht, ihe]
  | call c k ih =>
    rw [Prog.run_call]; unfold Prog.runWith
    rcases (c s).run s with ⟨v, t⟩ | ⟨e, t⟩
    · exact ih v t
    · rfl
  | raise e => rfl

theorem agree_mono' {ls ls' : List Loc} (h : ∀ l ∈ ls, l ∈ ls') {r r' : Regs} (a : Agree ls' r r') :
    Agree ls r r' :=
  fun l hl => a l (h l hl)

/-- **The generic projection theorem.** -/
theorem projStep {V : List Loc} {cs : List CallKind} (I : Interp V cs) {R W : List Loc}
    (hRV : ∀ l ∈ R, l ∈ V) (hov : OverlapOK V W) (p : Prog) (hr : p.Reads R) (hw : p.Writes W)
    (hc : p.Calls cs) (hf : p.FramesOK) (s s' : State) (ha : Agree V s.regs s'.regs)
    (hm : I.M s s') :
    ResRel V I.M (Prog.runWith I.H p s) (Prog.runWith I.H p s') := by
  induction hr generalizing s s' with
  | done => exact ⟨rfl, ha, hm⟩
  | @setRegs g fp k hg _ ih =>
    cases hw with | setRegs hfp hw =>
    cases hc with | setRegs hc =>
    cases hf with | setRegs hfr hf =>
    simp only [Prog.runWith]
    exact ih hw hc hf _ _ (agree_frame hfp hov (hfr s) (hfr s') ha (hg s s' _ _ (agree_mono' hRV ha)
      (agree_mono' hRV ha))) (I.M_regs _ _ _ _ hm)
  | @bump site k _ ih =>
    cases hw with | bump hw =>
    cases hc with | bump hc =>
    cases hf with | bump hf =>
    simp only [Prog.runWith]
    exact ih hw hc hf (bumpState site s) (bumpState site s') ha (I.M_bump site s s' hm).1
  | @skip ks k hks _ ih =>
    cases hw with | skip hw =>
    cases hc with | skip hc =>
    cases hf with | skip hf =>
    simp only [Prog.runWith]
    rw [hks s.regs s'.regs (agree_mono' hRV ha)]
    exact ih hw hc hf _ _ (by simpa [skipState_regs] using ha) (I.M_skip _ s s' hm)
  | @peek α f k hpk _ ih =>
    cases hw with | peek hw =>
    cases hc with | peek hc =>
    cases hf with | peek hf =>
    simp only [Prog.runWith]
    rw [hpk s.regs s'.regs (agree_mono' hRV ha)]
    exact ih _ (hw _) (hc _) (hf _) s s' ha hm
  | @choose α site u k _ ih =>
    cases hw with | choose hw =>
    cases hc with | choose hc =>
    cases hf with | choose hf =>
    simp only [Prog.runWith]
    obtain ⟨hmb, hl⟩ := I.M_bump site s s' hm
    rw [hl]
    have hu := I.undef u (nextLabel site s') (bumpState site s) (bumpState site s') ha hmb
    rcases h1 : u.run (nextLabel site s') (bumpState site s) with ⟨v, t⟩ | ⟨e, t⟩ <;>
    rcases h2 : u.run (nextLabel site s') (bumpState site s') with ⟨v', t'⟩ | ⟨e', t'⟩ <;>
      rw [h1, h2] at hu <;> simp only [ResRel] at hu
    all_goals first
      | (obtain ⟨rfl, ha', hm'⟩ := hu; exact ih _ (hw _) (hc _) (hf _) _ _ ha' hm')
      | (obtain ⟨rfl, ha', hm'⟩ := hu; exact ⟨rfl, ha', hm'⟩)
  | @test c t e hcond _ _ iht ihe =>
    cases hw with | test hwt hwe =>
    cases hc with | test hct hce =>
    cases hf with | test hft hfe =>
    simp only [Prog.runWith]
    rw [hcond s s' (agree_mono' hRV ha)]
    split
    · exact iht hwt hct hft s s' ha hm
    · exact ihe hwe hce hfe s s' ha hm
  | @call α c k hcall _ ih =>
    cases hw with | call hw =>
    cases hc with | call hkind hc =>
    cases hf with | call hf =>
    simp only [Prog.runWith]
    rw [hcall s s' (agree_mono' hRV ha)]
    have hh := I.call (c s') (hkind s') s s' ha hm
    rcases h1 : I.H (c s') s with ⟨v, t⟩ | ⟨e, t⟩ <;>
    rcases h2 : I.H (c s') s' with ⟨v', t'⟩ | ⟨e', t'⟩ <;>
      rw [h1, h2] at hh <;> simp only [ResRel] at hh
    all_goals first
      | (obtain ⟨rfl, ha', hm'⟩ := hh; exact ih _ (hw _) (hc _) (hf _) _ _ ha' hm')
      | (obtain ⟨rfl, ha', hm'⟩ := hh; exact ⟨rfl, ha', hm'⟩)
  | @raise e he =>
    simp only [Prog.runWith, ResRel]
    exact ⟨by rw [he s s' (agree_mono' hRV ha)], ha, hm⟩

/-- **Per form.** A liftable form's case programs satisfy the projection theorem under every
    interpretation of the
profile's call kinds, for any agreement list `V` covering the read class and overlapping the write
    class only
exactly. With `Prog.run_eq_runWith` and the form's `StepTheorem`, the sequential instance speaks
    about the model's
own decode-execute. -/
theorem liftable_projStep (P : LiftProfile) {form : Form} (S : FormSpec form) (E : FormEffects S)
    (h : liftable P S E = true) {V : List Loc} (I : Interp V P.calls)
        (hV : ∀ l ∈ readClass P S, l ∈ V)
    (hov : OverlapOK V (writeClass P))
    (hF : ∀ c ∈ S.cases, ∀ (real : Type) [SailReal real] (x : S.Fields),
      (c.prog real x).FramesOK) :
    ∀ c ∈ S.cases, ∀ (real : Type) [SailReal real] (x : S.Fields) (s s' : State), Agree V s.regs
        s'.regs →
      I.M s s' → ResRel V I.M (Prog.runWith I.H (c.prog real x) s)
          (Prog.runWith I.H (c.prog real x) s') :=
        by
  intro c hc real _ x s s' ha hm
  have hl := liftable_sound P S E h
  exact projStep I hV hov _ (hl.reads c hc real x) (hl.writes c hc real x) (hl.calls c hc real x)
      (hF c hc real x) s s' ha hm

end
end IsaWitness.Std.UserView

