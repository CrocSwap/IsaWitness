/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.ProjStep
import all IsaWitness.Std.UserView.Projection.Internal.ConcreteInterpAgreement
import all IsaWitness.Std.UserView.ProjStep.Defs

@[expose] public section

/-!
# `projStepHet`: the projection theorem across two call interpretations

`projStep` compares two runs of one program under ONE handler. A refinement compares a run under one handler (Sail's
own call semantics, `Call.run`) with a run under another (a flat memory model, say). `InterpHet V cs` packages two
handlers `H₁`, `H₂`, a relation `M` on the non-register state, and three conditions on the LEFT run, each required
only where the left run actually reaches it (`Prog.RunOn`):
* `P s c`: a call `c` made from `s` (from states agreeing on `V` and `M`-related, it gives related results);
* `D site u s`: a draw of `u` at `site` from `s` (each side draws at its own label; a flat model coupled to the
  model's draws can exclude the probes it does not reproduce, e.g. an exclusive-pass probe);
* `G s x`: a register write from `s` to new registers `x` (`M` survives it; a memory relation that depends on the
  translation registers can require them unchanged).
`projStepHet`: if the left run meets all three (`Prog.RunOn`), the two runs end related. `projStep` is the instance
`H₁ = H₂`, all conditions `True` (`InterpHet.ofInterp`, `projStep_of_het`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
noncomputable section

/-- The run of `p` from `s` under `H` meets the call condition `P`, the draw condition `D` and the register-write
condition `G` at every call, draw and register write it reaches (each at the state it is made from). -/
def Prog.RunOn (H : Handler) (P : ∀ {α : Type}, State → Call α → Prop)
    (D : ∀ {α : Type}, Nat → Undef α → State → Prop) (G : State → Regs → Prop) : Prog → State → Prop
  | .done, _ => True
  | .setRegs g _ _ k, s => G s (g s s.regs) ∧ Prog.RunOn H P D G k { s with regs := g s s.regs }
  | .bump site k, s => Prog.RunOn H P D G k (bumpState site s)
  | .skip ks k, s => Prog.RunOn H P D G k (skipState (ks s.regs) s)
  | .peek f k, s => Prog.RunOn H P D G (k (f s.regs)) s
  | .choose site u k, s =>
    D site u s ∧ match u.run (nextLabel site s) (bumpState site s) with
      | .ok v s' => Prog.RunOn H P D G (k v) s'
      | .error _ _ => True
  | .test c t e, s => if c s then Prog.RunOn H P D G t s else Prog.RunOn H P D G e s
  | .call c k, s =>
    P s (c s) ∧ match H (c s) s with
      | .ok v s' => Prog.RunOn H P D G (k v) s'
      | .error _ _ => True
  | .raise _, _ => True

/-- Two interpretations of the call vocabulary related by `M` on the non-register state, for the calls of kinds `cs`,
under the left-run conditions `P` (calls), `D` (draws) and `G` (register writes). -/
structure InterpHet (V : List Loc) (cs : List CallKind) where
  H₁ : Handler
  H₂ : Handler
  M : State → State → Prop
  P : ∀ {α : Type}, State → Call α → Prop
  D : ∀ {α : Type}, Nat → Undef α → State → Prop
  G : State → Regs → Prop
  /-- A register write the left run makes (`G s x`) to registers agreeing on `V` with the right's keeps `M`. -/
  M_regs : ∀ s s' (x y : Regs), M s s' → G s x → Agree V x y → M { s with regs := x } { s' with regs := y }
  M_bump : ∀ site s s', M s s' → M (bumpState site s) (bumpState site s')
  M_skip : ∀ ks s s', M s s' → M (skipState ks s) (skipState ks s')
  /-- A draw at `site`: each side draws at its own next label (the choice states may differ, e.g. a flat model
  coupled to the model's final draw), from the bumped states. -/
  undef : ∀ {α : Type} (u : Undef α) (site : Nat) (s s' : State), Agree V s.regs s'.regs → M s s' → D site u s →
    ResRel V M (u.run (nextLabel site s) (bumpState site s)) (u.run (nextLabel site s') (bumpState site s'))
  call : ∀ {α : Type} (c : Call α), c.kind ∈ cs → ∀ s s' : State, Agree V s.regs s'.regs → M s s' → P s c →
    ResRel V M (H₁ c s) (H₂ c s')

/-- **The projection theorem across two interpretations.** -/
theorem projStepHet {V : List Loc} {cs : List CallKind} (I : InterpHet V cs) {R W : List Loc}
    (hRV : ∀ l ∈ R, l ∈ V) (hov : OverlapOK V W) (p : Prog) (hr : p.Reads R) (hw : p.Writes W)
    (hc : p.Calls cs) (s s' : State) (ha : Agree V s.regs s'.regs) (hm : I.M s s')
    (hP : Prog.RunOn I.H₁ I.P I.D I.G p s) :
    ResRel V I.M (Prog.runWith I.H₁ p s) (Prog.runWith I.H₂ p s') := by
  induction hr generalizing s s' with
  | done => exact ⟨rfl, ha, hm⟩
  | @setRegs g fp fr k hg _ ih =>
    cases hw with | setRegs hfp hw =>
    cases hc with | setRegs hc =>
    simp only [Prog.runWith]
    simp only [Prog.RunOn] at hP
    obtain ⟨hG, hP⟩ := hP
    have ha' := agree_frame hfp hov (fr s) (fr s') ha (hg s s' _ _ (agree_mono' hRV ha) (agree_mono' hRV ha))
    exact ih hw hc _ _ ha' (I.M_regs _ _ _ _ hm hG ha') hP
  | @bump site k _ ih =>
    cases hw with | bump hw =>
    cases hc with | bump hc =>
    simp only [Prog.runWith]
    simp only [Prog.RunOn] at hP
    exact ih hw hc (bumpState site s) (bumpState site s') ha (I.M_bump site s s' hm) hP
  | @skip ks k hks _ ih =>
    cases hw with | skip hw =>
    cases hc with | skip hc =>
    simp only [Prog.runWith]
    simp only [Prog.RunOn] at hP
    rw [hks s.regs s'.regs (agree_mono' hRV ha)] at hP ⊢
    exact ih hw hc _ _ (by simpa [skipState_regs] using ha) (I.M_skip _ s s' hm) hP
  | @peek α f k hf _ ih =>
    cases hw with | peek hw =>
    cases hc with | peek hc =>
    simp only [Prog.runWith]
    simp only [Prog.RunOn] at hP
    rw [hf s.regs s'.regs (agree_mono' hRV ha)] at hP ⊢
    exact ih _ (hw _) (hc _) s s' ha hm hP
  | @choose α site u k _ ih =>
    cases hw with | choose hw =>
    cases hc with | choose hc =>
    simp only [Prog.runWith]
    simp only [Prog.RunOn] at hP
    obtain ⟨hD, hP⟩ := hP
    have hu := I.undef u site s s' ha hm hD
    rcases h1 : u.run (nextLabel site s) (bumpState site s) with ⟨v, t⟩ | ⟨e, t⟩ <;>
    rcases h2 : u.run (nextLabel site s') (bumpState site s') with ⟨v', t'⟩ | ⟨e', t'⟩ <;>
      rw [h1, h2] at hu <;> rw [h1] at hP <;> simp only [ResRel] at hu
    all_goals first
      | (obtain ⟨rfl, ha', hm'⟩ := hu; exact ih _ (hw _) (hc _) _ _ ha' hm' hP)
      | (obtain ⟨rfl, ha', hm'⟩ := hu; exact ⟨rfl, ha', hm'⟩)
  | @test c t e hcond _ _ iht ihe =>
    cases hw with | test hwt hwe =>
    cases hc with | test hct hce =>
    simp only [Prog.runWith]
    simp only [Prog.RunOn] at hP
    rw [hcond s s' (agree_mono' hRV ha)] at hP ⊢
    split
    · next h => simp only [h, ite_true] at hP; exact iht hwt hct s s' ha hm hP
    · next h => simp only [h, Bool.false_eq_true, ite_false] at hP; exact ihe hwe hce s s' ha hm hP
  | @call α c k hcall _ ih =>
    cases hw with | call hw =>
    cases hc with | call hkind hc =>
    simp only [Prog.runWith]
    simp only [Prog.RunOn] at hP
    rw [hcall s s' (agree_mono' hRV ha)] at hP ⊢
    obtain ⟨hPc, hP⟩ := hP
    have hh := I.call (c s') (hkind s') s s' ha hm hPc
    rcases h1 : I.H₁ (c s') s with ⟨v, t⟩ | ⟨e, t⟩ <;>
    rcases h2 : I.H₂ (c s') s' with ⟨v', t'⟩ | ⟨e', t'⟩ <;>
      rw [h1, h2] at hh <;> rw [h1] at hP <;> simp only [ResRel] at hh
    all_goals first
      | (obtain ⟨rfl, ha', hm'⟩ := hh; exact ih _ (hw _) (hc _) _ _ ha' hm' hP)
      | (obtain ⟨rfl, ha', hm'⟩ := hh; exact ⟨rfl, ha', hm'⟩)
  | @raise e he =>
    simp only [Prog.runWith, ResRel]
    exact ⟨by rw [he s s' (agree_mono' hRV ha)], ha, hm⟩

/-- One interpretation, seen as two equal ones with the trivial call condition. -/
def InterpHet.ofInterp {V : List Loc} {cs : List CallKind} (I : Interp V cs) : InterpHet V cs where
  H₁ := I.H
  H₂ := I.H
  M := I.M
  P := fun _ _ => True
  D := fun _ _ _ => True
  G := fun _ _ => True
  M_regs := fun s s' x y h _ _ => I.M_regs s s' x y h
  M_bump := fun site s s' h => (I.M_bump site s s' h).1
  M_skip := I.M_skip
  undef := fun u site s s' ha hm _ => by
    rw [(I.M_bump site s s' hm).2]
    exact I.undef u _ _ _ ha (I.M_bump site s s' hm).1
  call := fun c hk s s' ha hm _ => I.call c hk s s' ha hm

/-- The trivial conditions hold along every run. -/
theorem Prog.runOn_true (H : Handler) (p : Prog) (s : State) :
    Prog.RunOn H (fun _ _ => True) (fun _ _ _ => True) (fun _ _ => True) p s := by
  induction p generalizing s with
  | done => trivial
  | setRegs g fp fr k ih => exact ⟨trivial, ih _⟩
  | bump site k ih => exact ih _
  | skip ks k ih => exact ih _
  | peek f k ih => exact ih _ _
  | choose site u k ih =>
    simp only [Prog.RunOn]
    refine ⟨trivial, ?_⟩
    split
    · exact ih _ _
    · trivial
  | test c t e iht ihe =>
    simp only [Prog.RunOn]
    split
    · exact iht _
    · exact ihe _
  | call c k ih =>
    simp only [Prog.RunOn]
    refine ⟨trivial, ?_⟩
    split
    · exact ih _ _
    · trivial
  | raise e => trivial

/-- `projStep` is the one-handler instance (consistency check of the generalization). -/
theorem projStep_of_het {V : List Loc} {cs : List CallKind} (I : Interp V cs) {R W : List Loc}
    (hRV : ∀ l ∈ R, l ∈ V) (hov : OverlapOK V W) (p : Prog) (hr : p.Reads R) (hw : p.Writes W)
    (hc : p.Calls cs) (s s' : State) (ha : Agree V s.regs s'.regs) (hm : I.M s s') :
    ResRel V I.M (Prog.runWith I.H p s) (Prog.runWith I.H p s') :=
  projStepHet (InterpHet.ofInterp I) hRV hov p hr hw hc s s' ha hm (Prog.runOn_true I.H p s)

/-- **Satisfiability witness**: `InterpHet.ofInterp` of the model's own interpretation (`sailInterp`, both handlers
`Call.run`, `M = SameNonRegs`) with no call kinds. -/
private def InterpHet.diag : InterpHet [] [] :=
  InterpHet.ofInterp (ConcreteInterpAgreement.sailInterp (V := []) (kinds := []) (fun _ h => nomatch h))

/-- The hypotheses of `projStepHet` are jointly met (the empty program, equal states). -/
example (s : State) : ResRel [] InterpHet.diag.M (Prog.runWith InterpHet.diag.H₁ .done s)
    (Prog.runWith InterpHet.diag.H₂ .done s) :=
  projStepHet InterpHet.diag (R := []) (W := []) (fun _ h => nomatch h) (by simp [OverlapOK]) .done .done .done .done
    s s (fun _ h => nomatch h) (show SameNonRegs s s from rfl) trivial

/-- **Satisfiability witness for the run conditions**: a draw and a register write under conditions that are not
`True` (`D`: draws only at site 0; `G`: the new registers are those `g` computes) are met along a run that makes
them. -/
example (s : State) (u : Undef Bool) (g : State → Regs → Regs) (fp : Footprint) (fr : ∀ s, fp.Frames (g s)) :
    Prog.RunOn InterpHet.diag.H₁ (fun _ _ => True) (fun site _ _ => site = 0) (fun t x => x = g t t.regs)
      (.choose 0 u fun _ => .setRegs g fp fr .done) s := by
  simp only [Prog.RunOn]
  refine ⟨by trivial, ?_⟩
  split
  · exact ⟨by trivial, trivial⟩
  · trivial

end
end IsaWitness.Std.UserView
