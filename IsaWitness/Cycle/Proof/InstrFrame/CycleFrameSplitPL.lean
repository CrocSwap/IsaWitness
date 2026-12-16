/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.InstrFrame.CycleFrameSplit
public import IsaWitness.Cycle.Interface.ProgramRunUserSplitPL
/-!
# The cycle frame with per-update program writes (M1a P5-6b, Doug D1746, D1772.1 E1)

`prog_agree_PS`: `prog_agree_P` with each register update's own footprint avoiding `ls`
(`ProgSetsSat`), in place of the form's declared write list. Each update `setRegs g fp` writes
only within `fp` by the census's `framesOk` (`fp.Frames g`, from `framesOk_s3_free`), which the
`setRegs` step uses. The declared lists of data forms are the generic `userLocs`, which include
`PSTATE.EL`. The updates themselves never write it (S3's census: each footprint is in
`s3DataLocs` or avoids `BranchSetOK`'s sets).

`cycle_agree_splitPL`: `cycle_agree_split` under `FormAvoidsOkPL` (sve-v's E1 statement over
lawful carriers).
-/
@[expose] public section
namespace IsaWitness.Std.Cycle.InstrFrame
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.SummaryPhase0
open IsaWitness.ModelIface.Step.S3ExecChain (userMidFp)
set_option autoImplicit false

section Prog
variable [lr : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts
  (agree_refl agree_trans agree_of_restore)

/-- **The program frame along cycle results, per register update**: as `prog_agree_P`, with each
update's own footprint avoiding `ls` (`ProgSetsSat`) in place of the declared write list. -/
theorem prog_agree_PS {S : ∀ {α : Type}, State → Call α → Prop} {P : State → Prop}
    {cs : List CallKind} {ls : List Loc}
    (hcf : ∀ k ∈ cs, ∃ ws', (CallFrames k ws' ∨ CallOkUnder S P k ws') ∧
      ∀ x ∈ ws', ∀ l ∈ ls, x.overlaps l = false)
    (hP : PDetermined P ls)
    (hpure : ∀ {α : Type} (u : Undef α), u.Safe → u.Pure) :
    ∀ {p : Prog}, ProgSetsSat (fun _ fp => ∀ y ∈ fp, ∀ l ∈ ls, y.overlaps l = false) p →
      p.Calls cs → p.FramesOK → p.DrawsSafe →
      ∀ {G : Regs → Prop}, p.CallArgs S G →
      ∀ s, G s.regs → P s → CycleRes (p.run s) →
        Agree ls s.regs (resultState (p.run s)).regs := by
  intro p hw
  induction (hw : ProgSetsSatI _ p) with
  | done => intro _ _ _ _ _ s _ _ _; exact agreeL_refl
  | @setRegs g fp k hq _ ih =>
    intro hc hfo hs G hA s hG hPs hr
    cases hc with | setRegs hc => cases hfo with | setRegs hfr hfo =>
    have e : (Prog.setRegs g fp k).run s = k.run { s with regs := g s s.regs } := rfl
    rw [e] at hr ⊢
    have A : Agree ls s.regs (g s s.regs) := agree_of_singletons fun l hl' =>
      agree_of_restore (hfr s s.regs) (fun w hw => hq w hw l hl')
    exact agreeL_trans A (ih hc hfo hs hA { s with regs := g s s.regs } ⟨s, hG, rfl⟩
      (hP s _ A hPs) hr)
  | @bump site k _ ih =>
    intro hc hfo hs G hA s hG hPs hr
    cases hc with | bump hc => cases hfo with | bump hfo =>
    exact ih hc hfo hs hA
      { s with choiceOcc := s.choiceOcc.insert site (s.choiceOcc.getD site 0 + 1) } hG
      (hP s _ agreeL_refl hPs) hr
  | @skip ks k _ ih =>
    intro hc hfo hs G hA s hG hPs hr
    cases hc with | skip hc => cases hfo with | skip hfo =>
    obtain ⟨s', h, e⟩ := skipSites_regs (ks s.regs) s
    have run : (Prog.skip ks k).run s = k.run s' := by
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h]
    rw [run] at hr ⊢; rw [← e]
    exact ih hc hfo hs hA s' (by rw [e]; exact hG) (hP s s' (by rw [e]; exact agreeL_refl) hPs) hr
  | @peek α f k _ ih =>
    intro hc hfo hs G hA s hG hPs hr
    cases hc with | peek hc => cases hfo with | peek hfo =>
    exact ih (f s.regs) (hc _) (hfo _) (hs _) (hA _) s ⟨hG, rfl⟩ hPs hr
  | @choose α site u k _ ih =>
    intro hc hfo hs G hA s hG hPs hr
    cases hc with | choose hc => cases hfo with | choose hfo =>
    obtain ⟨hu, hs⟩ := hs
    let s1 : State := { s with choiceOcc := s.choiceOcc.insert site (s.choiceOcc.getD site 0 + 1) }
    obtain ⟨v, hv⟩ := hpure u hu (.occ site (s.choiceOcc.getD site 0)) s1
    have run : (Prog.choose site u k).run s = (k v).run s1 := by
      have hocc : (PreSail.occLabel site : SailM ChoiceLabel) s =
          .ok (.occ site (s.choiceOcc.getD site 0)) s1 := rfl
      simp only [Prog.run, bind, EStateM.bind, hocc, hv]
    rw [run] at hr ⊢
    exact ih v (hc v) (hfo v) (hs v) (hA v) s1 hG (hP s s1 agreeL_refl hPs) hr
  | @test c t e _ _ iht ihe =>
    intro hc hfo hs G hA s hG hPs hr
    cases hc with | test hct hce => cases hfo with | test hft hfe =>
    obtain ⟨hst, hse⟩ := hs
    obtain ⟨hAt, hAe⟩ := hA
    by_cases h : c s = true
    · have run : (Prog.test c t e).run s = t.run s := by simp [Prog.run, bind, EStateM.bind, get,
        getThe, MonadStateOf.get, EStateM.get, h]
      rw [run] at hr ⊢; exact iht hct hft hst hAt s ⟨hG, s, rfl, h⟩ hPs hr
    · have run : (Prog.test c t e).run s = e.run s := by simp [Prog.run, bind, EStateM.bind, get,
        getThe, MonadStateOf.get, EStateM.get, h]
      rw [run] at hr ⊢
      exact ihe hce hfe hse hAe s ⟨hG, s, rfl, by simpa using h⟩ hPs hr
  | @call α c k _ ih =>
    intro hc hfo hs G hA s hG hPs hr
    cases hc with | call hk hc => cases hfo with | call hfo =>
    obtain ⟨ws', hfr, hd⟩ := hcf _ (hk s)
    have hSs := hA.1 s hG
    cases hr' : ((c s).run : SailM α) s with
    | ok v s' =>
      have run : (Prog.call c k).run s = (k v).run s' := by
        simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hr']
      rw [run] at hr ⊢
      have A : Agree ls s.regs s'.regs := agree_of_singletons fun l hl' => by
        rcases hfr with hfr | hfr
        · have := hfr (c s) rfl s l (fun x hx => hd x hx l hl'); rwa [hr'] at this
        · exact (hfr (c s) rfl s hSs hPs).1 v s' hr' l (fun x hx => hd x hx l hl')
      exact agreeL_trans A (ih v (hc v) (hfo v) (hs v) (hA.2 v) s' ⟨s, s', hG, hr', rfl⟩
        (hP s s' A hPs) hr)
    | error err s' =>
      have run : (Prog.call c k).run s = .error err s' := by
        simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hr']
      rw [run] at hr ⊢
      rcases hfr with hfr | hfr
      · exact agree_of_singletons fun l hl' => by
          have := hfr (c s) rfl s l (fun x hx => hd x hx l hl'); rwa [hr'] at this
      · obtain ⟨h1, h2⟩ := (hfr (c s) rfl s hSs hPs).2 err s' hr'
        rcases hr with ⟨he, hel⟩ | ⟨x, hx, hsee⟩
        · rcases h1 he with hne | hfr'
          · exact absurd hel hne
          · exact agree_of_singletons fun l hl' => hfr' l (fun x hx => hd x hx l hl')
        · exact absurd hsee (by rw [h2 x hx]; decide)
  | raise => intro _ _ _ _ _ s _ _ _; exact agreeL_refl

omit lr in
/-- `formProg_agree_P` with the writes half per register update (`FormAvoidsOkPL`'s shape). -/
theorem formProg_agree_PS {canon : InventoryWitnesses}
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    [hD : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {S : ∀ {α : Type}, State → Call α → Prop} {P : State → Prop} {ls : List Loc}
    (hP : PDetermined P ls)
    (H : S3HypFullG canon inv s c acc) {d : DecodedForm inv}
    {cs : Case d.witness.spec.Fields} (hc : cs ∈ d.witness.spec.cases)
    (hav : (∀ cs ∈ d.witness.spec.cases, ∀ (real : Type) [SailReal real]
        [SailReal.Laws real] (x : d.witness.spec.Fields),
        ProgSetsSat (fun _ fp => ∀ y ∈ fp, ∀ l ∈ ls, y.overlaps l = false) (cs.prog real x)) ∧
      ∀ k ∈ d.witness.effects.calls,
        ∃ ws, (CallFrames k ws ∨ CallOkUnder S P k ws) ∧ ∀ x ∈ ws, ∀ l ∈ ls, x.overlaps l = false)
    (hA : (cs.prog real d.fields).CallArgs S (fun _ => True))
    (u : State) (hu : P u) (hr : CycleRes ((cs.prog real d.fields).run u)) :
    Agree ls u.regs (resultState ((cs.prog real d.fields).run u)).regs :=
  prog_agree_PS hav.2 hP (fun u hu => hD.undef_pure u hu)
    (hav.1 cs hc real d.fields)
    (d.witness.effects.calls_ok cs hc real d.fields)
    (hF.framesOk_s3_free inv s c acc H d.form d.witness d.inInv real cs hc d.fields)
    (hF.drawsSafe_s3_free inv s c acc H d.form d.witness d.inInv real cs hc d.fields) hA u trivial
    hu hr

end Prog

section Cycle
variable {canon : InventoryWitnesses} [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [lr : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
  [hD : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
  {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_refl agree_trans)

/-- **P5-6b.** `cycle_agree_split` under `FormAvoidsOkPL Scall Pcall` over `als ⊇ ls`. -/
theorem cycle_agree_splitPL {Scall : ∀ {α : Type}, State → Call α → Prop} {Pcall : State → Prop}
    {ls als : List Loc}
    (hreachD : ∀ l ∈ ls, ∀ x ∈ prefixFp ++ fetchFp ++ userMidFp, x.overlaps l = false)
    (hendD : ∀ l ∈ ls, ∀ x ∈ endFp, x.overlaps l = false)
    (hsub : ∀ l ∈ ls, l ∈ als) (hP : PDetermined Pcall als)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s) (hWR : WitnessedRetry inv s c acc)
    (hRS : S3RunScope real @LandScopeQ357S inv s) (hRSc : S3RunScope real Scall inv s)
    (hRTc : S3RetryScope real Scall inv s)
    (hPX : ∀ sF sX drawn w, ReachExec s sF sX drawn w → Pcall sX)
    {w : BitVec 32} {sF t : State}
    (hfetch : __FetchInstr s.regs._PC s = .ok (.__A64, w) sF)
    (hav : FormAvoidsOkPL Scall Pcall inv als w)
    (hcyc : InstrCycle real inv s t) : Agree ls s.regs t.regs := by
  obtain ⟨hrun, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform hfetch' hexec hmid _ _ =>
    obtain ⟨sF', drawn, hreach⟩ := hexec
    have ew : w' = w := by
      rw [hfetch] at hfetch'
      cases hfetch'
      rfl
    subst ew
    have a1 : Agree ls s.regs sX.regs :=
      reachExec_agree hreachD hS4 (fetchHyp_of_s3 H) hreach
    have hPX' : Pcall sX := hPX sF' sX drawn w' hreach
    obtain ⟨hcsIn, hctx, harm⟩ := hform
    have a2 : Agree als sX.regs sExec.regs := by
      rcases harm with ⟨_, rfl⟩ | ⟨d0, c0, e, hd0, hc0, hctx0, hrun0, hsee, _, _⟩
      · exact agreeL_refl
      · have := formProg_agree_PS (real := real) hP H hc0 (hav d0 (.inl hd0))
          (hRTc sF' sX drawn w' d0 c0 hreach hd0 hc0 hctx0) sX hPX'
          (by rw [hrun0]; exact .inr ⟨e, rfl, hsee⟩)
        rwa [hrun0] at this
    have hdc : classify inv w' = some d ∨ ∃ see, classifyAbove inv see w' = some d := by
      rcases harm with ⟨hd, _⟩ | ⟨_, _, _, _, _, _, _, _, hab, _⟩
      · exact .inl hd
      · exact .inr ⟨_, hab⟩
    have hPx : Pcall sExec := hP sX sExec a2 hPX'
    have hAx := hRSc sF' sX sExec drawn w' d cs hreach ⟨hcsIn, hctx, harm⟩
    have a3 : Agree als sExec.regs sMid.regs := by
      rcases hmid with h | ⟨h, hel⟩
      · have := formProg_agree_PS (real := real) hP H hcsIn (hav d hdc) hAx sExec hPx
          (by rw [h]; trivial)
        rwa [h] at this
      · have := formProg_agree_PS (real := real) hP H hcsIn (hav d hdc) hAx sExec hPx
          (by rw [h]; exact .inl ⟨rfl, hel⟩)
        rwa [h] at this
    have hform : ExecForm real inv w' sX sExec d cs := ⟨hcsIn, hctx, harm⟩
    have a4 : Agree ls sMid.regs t.regs := agree_of_singletons fun l hl => by
      rcases hmid with h | ⟨h, hel⟩
      · exact endAgree H hcs hWR hRS hrun hreach hform h l (hendD l hl)
      · exact endAgree_taken H hcs hWR hRS hrun hreach hform h hel l
          (fun x hx => hendD l hl x (List.mem_append_right _ hx))
    exact agreeL_trans (agreeL_trans (agreeL_trans a1 (agree_sub hsub a2))
      (agree_sub hsub a3)) a4

end Cycle

end IsaWitness.Std.Cycle.InstrFrame
