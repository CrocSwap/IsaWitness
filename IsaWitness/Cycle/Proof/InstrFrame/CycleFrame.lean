/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.InstrFrame.Phases
public import IsaWitness.Cycle.Proof.InstrFrame.Prog
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
/-!
# The frame of a whole S3 `.instr` cycle (M1a P5-2a, Doug D1746)

A cycle `InstrCycle real inv s t` under S3's hypotheses keeps every location disjoint from the
reach footprints (`prefixFp`, `fetchFp`, `userMidFp`), the end footprint `endFp`, and the
writes and call frames of the fetched word's forms (`FormAvoids`: the classified form, and on a
SEE retry the target form too). The phases are `s →reach sX →prog sExec →prog sMid →end t`
(`reachExec_agree`, `prog_agree_ds`, `endAgree` / `endAgree_taken`).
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

/-- `prog_agree` with S3's `DrawsSafe` (the per-form fact `S3V2Top.Facts.drawsSafe_s3_free`) in
place of `Prog.Safe`: the frame uses only the draws' safety. -/
theorem prog_agree_ds {ws : List Loc} {cs : List CallKind} {l : Loc}
    (hl : ∀ w ∈ ws, w.overlaps l = false) (hcf : ∀ k ∈ cs, CallFrames k ws)
    (hpure : ∀ {α : Type} (u : Undef α), u.Safe → u.Pure) :
    ∀ {p : Prog}, p.Writes ws → p.Calls cs → p.FramesOK → p.DrawsSafe →
      ∀ s, Agree [l] s.regs (resultState (p.run s)).regs := by
  intro p hw
  induction hw with
  | done => intro _ _ _ s; exact agree_refl
  | @setRegs g fp k hfp _ ih =>
    intro hc hfo hs s
    cases hc with | setRegs hc => cases hfo with | setRegs hfr hfo =>
    have e : (Prog.setRegs g fp k).run s = k.run { s with regs := g s s.regs } := rfl
    rw [e]
    exact agree_trans (agree_of_restore (hfr s s.regs) (fun w hw => hl w (hfp w hw)))
      (ih hc hfo hs { s with regs := g s s.regs })
  | @bump site k _ ih =>
    intro hc hfo hs s
    cases hc with | bump hc => cases hfo with | bump hfo =>
    exact ih hc hfo hs { s with choiceOcc := s.choiceOcc.insert site (s.choiceOcc.getD site 0 + 1) }
  | @skip ks k _ ih =>
    intro hc hfo hs s
    cases hc with | skip hc => cases hfo with | skip hfo =>
    obtain ⟨s', h, e⟩ := skipSites_regs (ks s.regs) s
    have run : (Prog.skip ks k).run s = k.run s' := by
      simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h]
    rw [run, ← e]
    exact ih hc hfo hs s'
  | @peek α f k _ ih =>
    intro hc hfo hs s
    cases hc with | peek hc => cases hfo with | peek hfo =>
    exact ih (f s.regs) (hc _) (hfo _) (hs _) s
  | @choose α site u k _ ih =>
    intro hc hfo hs s
    cases hc with | choose hc => cases hfo with | choose hfo =>
    obtain ⟨hu, hs⟩ := hs
    let s1 : State := { s with choiceOcc := s.choiceOcc.insert site (s.choiceOcc.getD site 0 + 1) }
    obtain ⟨v, hv⟩ := hpure u hu (.occ site (s.choiceOcc.getD site 0)) s1
    have run : (Prog.choose site u k).run s = (k v).run s1 := by
      have hocc : (PreSail.occLabel site : SailM ChoiceLabel) s =
          .ok (.occ site (s.choiceOcc.getD site 0)) s1 := rfl
      simp only [Prog.run, bind, EStateM.bind, hocc, hv]
    rw [run]
    exact ih v (hc v) (hfo v) (hs v) s1
  | @test c t e _ _ iht ihe =>
    intro hc hfo hs s
    cases hc with | test hct hce => cases hfo with | test hft hfe =>
    obtain ⟨hst, hse⟩ := hs
    by_cases h : c s = true
    · have run : (Prog.test c t e).run s = t.run s := by simp [Prog.run, bind, EStateM.bind, get,
        getThe, MonadStateOf.get, EStateM.get, h]
      rw [run]; exact iht hct hft hst s
    · have run : (Prog.test c t e).run s = e.run s := by simp [Prog.run, bind, EStateM.bind, get,
        getThe, MonadStateOf.get, EStateM.get, h]
      rw [run]; exact ihe hce hfe hse s
  | @call α c k _ ih =>
    intro hc hfo hs s
    cases hc with | call hk hc => cases hfo with | call hfo =>
    have fr := hcf _ (hk s) (c s) rfl s l hl
    cases hr : ((c s).run : SailM α) s with
    | ok v s' =>
      have run : (Prog.call c k).run s = (k v).run s' := by
        simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hr]
      rw [run]; rw [hr] at fr
      exact agree_trans fr (ih v (hc v) (hfo v) (hs v) s')
    | error err s' =>
      have run : (Prog.call c k).run s = .error err s' := by
        simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, hr]
      rw [run]; rw [hr] at fr; exact fr
  | raise => intro _ _ _ s; exact agree_refl

end Prog

/-- S3's hypotheses give the fetch hypotheses. -/
theorem fetchHyp_of_s3 {canon inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (H : S3HypFullG canon inv s c acc) : SveV1.FetchHyp s c acc :=
  ⟨H.ready, H.hacc, H.tr, H.noResidual, H.noStep, H.hnoReset, H.hnoIllegal, H.syncCfg,
    H.nonSecure, H.hdataBacked⟩

/-- A case program of an inventory form keeps every location its form avoids. -/
theorem formProg_agree {canon : InventoryWitnesses}
    [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
    [IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]
    [hD : IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
    {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypFullG canon inv s c acc) {d : DecodedForm inv}
    {cs : Case d.witness.spec.Fields} (hc : cs ∈ d.witness.spec.cases) {l : Loc}
    (hav : (∀ x ∈ d.witness.effects.writes, x.overlaps l = false) ∧
      ∀ k ∈ d.witness.effects.calls, CallFrames k d.witness.effects.writes) (u : State) :
    Agree [l] u.regs (resultState ((cs.prog real d.fields).run u)).regs :=
  prog_agree_ds hav.1 hav.2 (fun u hu => hD.undef_pure u hu)
    (d.witness.effects.writes_ok cs hc real d.fields)
    (d.witness.effects.calls_ok cs hc real d.fields)
    (hF.framesOk_s3_free inv s c acc H d.form d.witness d.inInv real cs hc d.fields)
    (hF.drawsSafe_s3_free inv s c acc H d.form d.witness d.inInv real cs hc d.fields) u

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

/-- **P5-2a.** An S3 `.instr` cycle keeps every location disjoint from the reach and end
footprints and avoided by the fetched word's forms. -/
theorem cycle_agree {ls : List Loc}
    (hreachD : ∀ l ∈ ls, ∀ x ∈ prefixFp ++ fetchFp ++ userMidFp, x.overlaps l = false)
    (hendD : ∀ l ∈ ls, ∀ x ∈ endFp, x.overlaps l = false)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s) (hWR : WitnessedRetry inv s c acc)
    (hRS : S3RunScope real @LandScopeQ357S inv s) {w : BitVec 32} {sF t : State}
    (hfetch : __FetchInstr s.regs._PC s = .ok (.__A64, w) sF) (hav : FormAvoids inv ls w)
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
    refine agree_of_singletons fun l hl => ?_
    have a1 : Agree [l] s.regs sX.regs :=
      reachExec_agree (ls := [l]) (fun l' hl' => (List.mem_singleton.1 hl') ▸ hreachD l hl) hS4
        (fetchHyp_of_s3 H) hreach
    have avoid : ∀ d' : DecodedForm inv,
        (classify inv w' = some d' ∨ ∃ see, classifyAbove inv see w' = some d') →
        (∀ x ∈ d'.witness.effects.writes, x.overlaps l = false) ∧
          ∀ k ∈ d'.witness.effects.calls, CallFrames k d'.witness.effects.writes :=
      fun d' hd' => ⟨fun x hx => (hav d' hd').1 x hx l hl, (hav d' hd').2⟩
    obtain ⟨hcsIn, _, harm⟩ := hform
    have a2 : Agree [l] sX.regs sExec.regs := by
      rcases harm with ⟨_, rfl⟩ | ⟨d0, c0, e, hd0, hc0, _, hrun0, _, _, _⟩
      · exact agree_refl
      · have := formProg_agree (real := real) H hc0 (avoid d0 (.inl hd0)) sX
        rwa [hrun0] at this
    have hdc : classify inv w' = some d ∨ ∃ see, classifyAbove inv see w' = some d := by
      rcases harm with ⟨hd, _⟩ | ⟨_, _, _, _, _, _, _, _, hab, _⟩
      · exact .inl hd
      · exact .inr ⟨_, hab⟩
    have a3 : Agree [l] sExec.regs sMid.regs := by
      have := formProg_agree (real := real) H hcsIn (avoid d hdc) sExec
      rcases hmid with h | ⟨h, _⟩ <;> rwa [h] at this
    have hform : ExecForm real inv w' sX sExec d cs := ⟨hcsIn, ‹_›, harm⟩
    have a4 : Agree [l] sMid.regs t.regs := by
      rcases hmid with h | ⟨h, hel⟩
      · exact endAgree H hcs hWR hRS hrun hreach hform h l (hendD l hl)
      · exact endAgree_taken H hcs hWR hRS hrun hreach hform h hel l
          (fun x hx => hendD l hl x (List.mem_append_right _ hx))
    exact agree_trans (agree_trans (agree_trans a1 a2) a3) a4

end Cycle

end IsaWitness.Std.Cycle.InstrFrame
