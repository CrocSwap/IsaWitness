/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.Release.TwoRun.RetOffR

/-!
# `Release.TwoRun.DecodeNoErr`: a decode that cannot fail (the `hnoerr` premises, CT0)

The cycle decode rules (`decodeExecute_spair_of_srule_R`, `ret_decodeExecute_spair_offR`,
`ldp_decodeExecute_spair`) take `hnoerr`: the word's decode does not fail from a start state.
* `NoFailProg p`: an effect program with no `raise`, every draw pure (`Undef.Pure`) and every
  call succeeding; `NoFailProg.run_ok`: such a program returns normally from every state.
* `decode_ok_of_step` / `decode_noerr_of_step`: by a form's step theorem (`FormData.Step`), at
  a `UserReady` state where a case's context holds and that case's program cannot fail, the
  word's decode returns normally (so it does not fail).
Not a CT0 claim.
-/

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- An effect program that cannot fail: no `raise`, pure draws, calls that succeed. -/
inductive NoFailProg : Prog → Prop where
  | done : NoFailProg .done
  | setRegs {g fp k} : NoFailProg k → NoFailProg (.setRegs g fp k)
  | bump {site k} : NoFailProg k → NoFailProg (.bump site k)
  | skip {ks k} : NoFailProg k → NoFailProg (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, NoFailProg (k v)) → NoFailProg (.peek f k)
  | choose {α site} {u : Undef α} {k} : u.Pure → (∀ v, NoFailProg (k v)) →
      NoFailProg (.choose site u k)
  | test {c t e} : NoFailProg t → NoFailProg e → NoFailProg (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ s, ∃ v t, (c s).run s = .ok v t) →
      (∀ v, NoFailProg (k v)) → NoFailProg (.call c k)

theorem occLabel_ok (n : Nat) (s : State) :
    ∃ l t, (PreSail.occLabel n : SailM ChoiceLabel) s = .ok l t := ⟨_, _, rfl⟩

theorem skipSites_ok : ∀ (ks : List Nat) (s : State), ∃ t, skipSites ks s = .ok () t
  | [], s => ⟨s, rfl⟩
  | k :: ks, s => by
    obtain ⟨l, u, hu⟩ := occLabel_ok k s
    obtain ⟨t, ht⟩ := skipSites_ok ks u
    exact ⟨t, by simp only [skipSites, bind, EStateM.bind, hu, ht]⟩

/-- A program that cannot fail returns normally from every state. -/
theorem NoFailProg.run_ok {p : Prog} (h : NoFailProg p) : ∀ s, ∃ t, p.run s = .ok () t := by
  induction h with
  | done => exact fun s => ⟨s, rfl⟩
  | @setRegs g _ _ _ ih =>
    intro s
    obtain ⟨t, ht⟩ := ih { s with regs := g s s.regs }
    exact ⟨t, by simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, set, EStateM.set, ht]⟩
  | @bump site _ _ ih =>
    intro s
    obtain ⟨l, u, hu⟩ := occLabel_ok site s
    obtain ⟨t, ht⟩ := ih u
    exact ⟨t, by simp only [Prog.run, bind, EStateM.bind, hu, ht]⟩
  | @skip ks _ _ ih =>
    intro s
    obtain ⟨u, hu⟩ := skipSites_ok (ks s.regs) s
    obtain ⟨t, ht⟩ := ih u
    exact ⟨t, by simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, hu, ht]⟩
  | @peek _ f _ _ ih =>
    intro s
    obtain ⟨t, ht⟩ := ih (f s.regs) s
    exact ⟨t, by simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, ht]⟩
  | @choose _ site u _ hu _ ih =>
    intro s
    obtain ⟨l, s1, hl⟩ := occLabel_ok site s
    obtain ⟨v, hv⟩ := hu l s1
    obtain ⟨t, ht⟩ := ih v s1
    exact ⟨t, by simp only [Prog.run, bind, EStateM.bind, hl, hv, ht]⟩
  | @test c _ _ _ _ iht ihe =>
    intro s
    by_cases hc : c s = true
    · obtain ⟨t, ht⟩ := iht s
      exact ⟨t, by simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
        EStateM.get, hc, ↓reduceIte, ht]⟩
    · obtain ⟨t, ht⟩ := ihe s
      exact ⟨t, by simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
        EStateM.get, hc, Bool.false_eq_true, ↓reduceIte, ht]⟩
  | @call _ c _ hc _ ih =>
    intro s
    obtain ⟨v, u, hv⟩ := hc s
    obtain ⟨t, ht⟩ := ih v u
    exact ⟨t, by simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, hv, ht]⟩

/-- By a form's step theorem, the word's decode returns normally at a `UserReady` state where a
case's context holds and that case's program cannot fail. -/
theorem decode_ok_of_step {form : Form} {d : FormData form} (hstep : d.Step)
    {c : Case d.Fields} (hc : c ∈ d.cases) {real : Type} [SailReal real] [SailReal.Laws real]
    (x : d.Fields) (pc : Int) {s : State} (hu : UserReady form s) (hctx : c.ctx.Holds s.regs)
    (hp : NoFailProg (c.prog real x)) :
    ∃ t, (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t := by
  have e : (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = (c.prog real x).run s := by
    unfold FormData.Step at hstep
    split at hstep
    · exact hstep c hc real x pc s hu hctx
    · exact hstep c hc real x pc s hu hctx
  rw [e]
  exact hp.run_ok s

/-- `hnoerr` from a form's step theorem: the word's decode does not fail there. -/
theorem decode_noerr_of_step {form : Form} {d : FormData form} (hstep : d.Step)
    {c : Case d.Fields} (hc : c ∈ d.cases) {real : Type} [SailReal real] [SailReal.Laws real]
    (x : d.Fields) (pc : Int) {s : State} (hu : UserReady form s) (hctx : c.ctx.Holds s.regs)
    (hp : NoFailProg (c.prog real x)) (e : Sail.Error exception) (t : State) :
    (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s ≠ .error e t := by
  obtain ⟨u, hu'⟩ := decode_ok_of_step hstep hc x pc hu hctx hp
  rw [hu']
  exact fun h => nomatch h

/-! ## Forms built by `BtiStep.cases` -/

theorem bumps_run (p : Prog) : ∀ (ks : List Nat) (u : State),
    ∃ u2 : State, u2.regs = u.regs ∧ (IsaWitness.Forms.Impl.BtiStep.bumps ks p).run u = p.run u2
  | [], u => ⟨u, rfl, rfl⟩
  | k :: ks, u => by
    obtain ⟨l, u1, hu⟩ := occLabel_ok k u
    obtain ⟨u2, hr, he⟩ := bumps_run p ks u1
    refine ⟨u2, ?_, ?_⟩
    · rw [hr]
      simp only [PreSail.occLabel, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet] at hu
      cases hu
      rfl
    · show (Prog.bump k (IsaWitness.Forms.Impl.BtiStep.bumps ks p)).run u = p.run u2
      simp only [Prog.run, bind, EStateM.bind, hu, he]

theorem decodePrefix_run (see : Int) (ks : List Nat) (p : Prog) (s : State) :
    ∃ s2 : State, s2.regs = Register.SEE.set see s.regs ∧
      (IsaWitness.Forms.Impl.BtiStep.decodePrefix see ks p).run s = p.run s2 := by
  obtain ⟨u2, hr, he⟩ := bumps_run p ks { s with regs := Register.SEE.set see s.regs }
  refine ⟨u2, hr, ?_⟩
  simp only [IsaWitness.Forms.Impl.BtiStep.decodePrefix, Prog.run, bind, EStateM.bind, get,
    getThe, MonadStateOf.get, EStateM.get, set, EStateM.set]
  exact he

/-- A form built by `BtiStep.cases E see ks`: with no branch-target fault after the decode's `SEE`
write (`hbf`; from `NoBti` by `noBti_frames`, or from `BTYPE = 0`) and an exec program that cannot
fail, the word's decode returns normally from a `UserReady` state, BTI implemented or not. -/
theorem btiStep_decode_ok {form : Form} {d : FormData form}
    {E : IsaWitness.Forms.Impl.BtiStep.ExecSpec d.Fields} {see : Int} {ks : List Nat}
    (hcases : d.cases = IsaWitness.Forms.Impl.BtiStep.cases E see ks) (hstep : d.Step)
    {real : Type} [SailReal real] [SailReal.Laws real] (x : d.Fields) (pc : Int) {s : State}
    (hu : UserReady form s)
    (hbf : ∀ s2 : State, s2.regs = Register.SEE.set see s.regs → btiFault s2 = false)
    (hp : NoFailProg (E.prog x)) :
    ∃ t, (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t := by
  have eq : ∀ c ∈ d.cases, c.ctx.Holds s.regs →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = (c.prog real x).run s := by
    intro c hc hctx
    unfold FormData.Step at hstep
    split at hstep
    · exact hstep c hc real x pc s hu hctx
    · exact hstep c hc real x pc s hu hctx
  by_cases hbti : featureAt s.regs .FEAT_BTI = true
  · have hmem : IsaWitness.Forms.Impl.BtiStep.caseOn E see ks ∈ d.cases := by
      rw [hcases]; simp [IsaWitness.Forms.Impl.BtiStep.cases]
    rw [eq _ hmem (by
      intro a ha
      simp only [IsaWitness.Forms.Impl.BtiStep.caseOn, List.mem_singleton] at ha
      subst ha
      simp [Atom.holds, hbti])]
    obtain ⟨s2, hr, he⟩ := decodePrefix_run see ks _ s
    simp only [IsaWitness.Forms.Impl.BtiStep.caseOn]
    rw [he]
    have hf : btiFault s2 = false := hbf s2 hr
    obtain ⟨t, ht⟩ := hp.run_ok s2
    exact ⟨t, by simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, hf, Bool.false_eq_true, ↓reduceIte, ht]⟩
  · have hmem : IsaWitness.Forms.Impl.BtiStep.caseOff E see ks ∈ d.cases := by
      rw [hcases]; simp [IsaWitness.Forms.Impl.BtiStep.cases]
    rw [eq _ hmem (by
      intro a ha
      simp only [IsaWitness.Forms.Impl.BtiStep.caseOff, List.mem_singleton] at ha
      subst ha
      simpa [Atom.holds] using hbti)]
    obtain ⟨s2, -, he⟩ := decodePrefix_run see ks _ s
    simp only [IsaWitness.Forms.Impl.BtiStep.caseOff]
    rw [he]
    exact hp.run_ok s2

theorem btiFault_of_btype {see : Int} {s : State} (hb : s.regs.PSTATE.BTYPE = 0#2) :
    ∀ s2 : State, s2.regs = Register.SEE.set see s.regs → btiFault s2 = false := by
  intro s2 hr
  have hb2 : s2.regs.PSTATE.BTYPE = 0#2 := by rw [hr]; exact hb
  simp [btiFault, hb2]

theorem NoFailProg.bumps {p : Prog} (hp : NoFailProg p) :
    ∀ ks : List Nat, NoFailProg (IsaWitness.Forms.Impl.BtiStep.bumps ks p)
  | [] => hp
  | _ :: ks => .bump (NoFailProg.bumps hp ks)

/-- `btiStep_decode_ok` for a form built by `GuardedBtiStep.cases E reject see ks`, at fields the
guard does not reject. -/
theorem guardedBtiStep_decode_ok {form : Form} {d : FormData form}
    {E : IsaWitness.Forms.Impl.BtiStep.ExecSpec d.Fields} {reject : d.Fields → Bool} {see : Int}
    {ks : List Nat} (hcases : d.cases = IsaWitness.Forms.Impl.GuardedBtiStep.cases E reject see ks)
    (hstep : d.Step) {real : Type} [SailReal real] [SailReal.Laws real] (x : d.Fields) (pc : Int)
    {s : State} (hu : UserReady form s) (hrej : reject x = false)
    (hbf : ∀ s2 : State, s2.regs = Register.SEE.set see s.regs → btiFault s2 = false)
    (hp : NoFailProg (E.prog x)) :
    ∃ t, (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = .ok () t := by
  have eq : ∀ c ∈ d.cases, c.ctx.Holds s.regs →
      (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = (c.prog real x).run s := by
    intro c hc hctx
    unfold FormData.Step at hstep
    split at hstep
    · exact hstep c hc real x pc s hu hctx
    · exact hstep c hc real x pc s hu hctx
  have hmem : IsaWitness.Forms.Impl.GuardedBtiStep.formCase E reject see ks
      (featureAt s.regs .FEAT_BTI) ∈ d.cases := by
    rw [hcases]
    cases featureAt s.regs .FEAT_BTI <;> simp [IsaWitness.Forms.Impl.GuardedBtiStep.cases]
  rw [eq _ hmem (by
    intro a ha
    simp only [IsaWitness.Forms.Impl.GuardedBtiStep.formCase, List.mem_singleton] at ha
    subst ha
    simp [Atom.holds])]
  obtain ⟨s2, hr, he⟩ := decodePrefix_run see ks _ s
  simp only [IsaWitness.Forms.Impl.GuardedBtiStep.formCase, hrej, Bool.false_eq_true, ↓reduceIte]
  rw [he]
  unfold IsaWitness.Forms.Impl.GuardedBtiStep.afterDecode
  split
  · have hf : btiFault s2 = false := hbf s2 hr
    obtain ⟨t, ht⟩ := hp.run_ok s2
    exact ⟨t, by simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, hf, Bool.false_eq_true, ↓reduceIte, ht]⟩
  · exact hp.run_ok s2

end IsaWitness.Release.TwoRun
