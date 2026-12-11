/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict
public import IsaWitness.Std.Cycle.Proof.S3CensusFpCore
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryFps
import all IsaWitness.Std.Arch.Exception.Internal.SveRestore
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict

/-!
# S3 census footprint: register updates that are data-only or branch bookkeeping

`prog_runOK_execInvTS` (S3TerminalCallStrict) needs every register update of the program to be a data update
(`∀ l ∈ fp, l ∈ s3DataLocs`). Branch programs also write the PC and branch bookkeeping, `Branchtypetaken`
included, which cycle readiness reads by value (`BttNotReset`). So their updates are admitted via `ReadySet`
(S3BranchSets `rs_*`) plus disjointness from the frame, kernel-maintained, translation-control and `ShouldAdvanceIT`
locations (`BranchSetOK`). The program-shape inductions are restated with `ProgSetsSat P` in place of `Prog.Writes`
(`*_sets`), so the set hooks see the setter `g`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem prog_runOK_sets {I E : State → Prop} {P : (State → Regs → Regs) → Footprint → Prop} {cs : List CallKind} {rks : List RaiseKind}
    (hSet : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp → (∀ s, fp.Frames (g s)) →
      ∀ s, I s → I {s with regs := g s s.regs})
    (hLabel : ∀ site s, I s → RunOK I E ((PreSail.occLabel site : SailM ChoiceLabel) s))
    (hSkip : ∀ sites s, I s → RunOK I E ((skipSites sites : SailM Unit) s))
    (hUndef : ∀ {α : Type} (u : Undef α) l s, u.Safe → I s → RunOK I E ((u.run l : SailM α) s))
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → I s → RunOK I E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → I s → RunOK I E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hW : ProgSetsSat P p) (hC : p.Calls cs) (hR : p.Raises rks) (hS : p.Safe) :
    ∀ s, I s → RunOK I E (p.run s) := by
  induction p with
  | done => intro s hs; exact hs
  | setRegs g fp fr k ih =>
    intro s hs
    cases hW with | setRegs hfp hk => ?_
    cases hC with | setRegs hck => ?_
    cases hR with | setRegs hrk => ?_
    cases hS with | setRegs hsk => ?_
    exact ih hk hck hrk hsk _ (hSet g fp hfp fr s hs)
  | bump site k ih =>
    intro s hs
    cases hW with | bump hk => ?_
    cases hC with | bump hck => ?_
    cases hR with | bump hrk => ?_
    cases hS with | bump hsk => ?_
    exact runOK_bind (hLabel site s hs) (fun _ t _ ht => ih hk hck hrk hsk t ht)
  | skip ks k ih =>
    intro s hs
    cases hW with | skip hk => ?_
    cases hC with | skip hck => ?_
    cases hR with | skip hrk => ?_
    cases hS with | skip hsk => ?_
    change RunOK I E ((skipSites (ks s.regs) >>= fun _ => k.run) s)
    exact runOK_bind (hSkip _ s hs) (fun _ t' _ ht' => ih hk hck hrk hsk t' ht')
  | peek f k ih =>
    intro s hs
    cases hW with | peek hk => ?_
    cases hC with | peek hck => ?_
    cases hR with | peek hrk => ?_
    cases hS with | peek hsk => ?_
    exact ih (f s.regs) (hk _) (hck _) (hrk _) (hsk _) s hs
  | choose site u k ih =>
    intro s hs
    cases hW with | choose hk => ?_
    cases hC with | choose hck => ?_
    cases hR with | choose hrk => ?_
    cases hS with | choose hu hsk => ?_
    exact runOK_bind (hLabel site s hs) fun l t _ ht =>
      runOK_bind (hUndef u l t hu ht) fun v t' _ ht' => ih v (hk v) (hck v) (hrk v) (hsk v) t' ht'
  | test c t e iht ihe =>
    intro s hs
    cases hW with | test hkt hke => ?_
    cases hC with | test hct hce => ?_
    cases hR with | test hrt hre => ?_
    cases hS with | test hst hse => ?_
    change RunOK I E ((if c s then t.run else e.run) s)
    split
    · exact iht hkt hct hrt hst s hs
    · exact ihe hke hce hre hse s hs
  | call c k ih =>
    intro s hs
    cases hW with | call hk => ?_
    cases hC with | call hkind hck => ?_
    cases hR with | call hrk => ?_
    cases hS with | call _ hsk => ?_
    change RunOK I E (((c s).run >>= fun v => (k v).run) s)
    exact runOK_bind (hCall (c s) s (hkind s) hs) fun v t _ ht => ih v (hk v) (hck v) (hrk v) (hsk v) t ht
  | raise e =>
    intro s hs
    cases hR with | raise hrk => ?_
    change RunOK I E (EStateM.Result.error (Sail.Error.User (e s)) s : EStateM.Result _ State Unit)
    exact hRaise (e s) s (hrk s) hs

theorem late_runOK_sets {Iw E : State → Prop} {P : (State → Regs → Regs) → Footprint → Prop}
    (hSetW : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp → (∀ s, fp.Frames (g s)) →
      ∀ s, Iw s → Iw {s with regs := g s s.regs})
    (hLabelW : ∀ site s, Iw s → RunOK Iw E ((PreSail.occLabel site : SailM ChoiceLabel) s))
    (hSkipW : ∀ sites s, Iw s → RunOK Iw E ((skipSites sites : SailM Unit) s))
    (hUndefW : ∀ {α : Type} (u : Undef α) l s, u.Safe → Iw s → RunOK Iw E ((u.run l : SailM α) s))
    (p : Prog) (hL : p.Late) (hW : ProgSetsSat P p) (hD : p.DrawsSafe) : ∀ s, Iw s → RunOK Iw E (p.run s) :=
  prog_runOK_sets hSetW hLabelW hSkipW hUndefW (fun _ _ hk _ => by simp at hk)
    (fun e s hk hs => runOK_lateRaise e s hk hs) p hW hL.1 hL.2 (Prog.safe_of_drawsSafe hL.1 hD)

theorem prog_runOK_quietTS_args_sets {Is Iw E : State → Prop} {R : List Loc} {P : (State → Regs → Regs) → Footprint → Prop} {cs : List CallKind}
    {rks : List RaiseKind} {Q : ∀ {α : Type}, State → Call α → Prop}
    {Term : ∀ {α : Type}, Call α → Prop}
    (hSW : ∀ s, Is s → Iw s)
    (hSetS : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp →
      (∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) → (∀ s, fp.Frames (g s)) →
      ∀ s, Is s → Is {s with regs := g s s.regs})
    (hSetW : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp → (∀ s, fp.Frames (g s)) →
      ∀ s, Iw s → Iw {s with regs := g s s.regs})
    (hSameS : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Is s → Is t)
    (hSameW : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Iw s → Iw t)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → Q s c → ¬ Term c →
      RunOK2 Is Iw E ((c.run : SailM α) s))
    (hCallT : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → Q s c → Term c →
      RunOK2 Iw Iw E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → Is s →
      RunOK2 Is Iw E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hQ : p.ViewQuietTS R Term) (hW : ProgSetsSat P p) (hC : p.Calls cs) (hR : p.Raises rks)
    (hCh : p.DrawsSafe) (G : Regs → Prop) (hA : p.CallArgs Q G) :
    ∀ s, Is s → G s.regs → RunOK Iw E (p.run s) := by
  have hLabelW : ∀ site s, Iw s → RunOK Iw E ((PreSail.occLabel site : SailM ChoiceLabel) s) :=
    fun site s hs => (runOK2_self _).1 (runOK2_label hSameW site s hs)
  have hSkipW : ∀ sites s, Iw s → RunOK Iw E ((skipSites sites : SailM Unit) s) :=
    fun sites s hs => (runOK2_self _).1 (runOK2_skip hSameW sites s hs)
  have hUndefW : ∀ {α : Type} (u : Undef α) l s, u.Safe → Iw s →
      RunOK Iw E ((u.run l : SailM α) s) :=
    fun u l s hu hs => (runOK2_self _).1 (runOK2_undef u hu l s hs)
  have hSameG : ∀ (G : Regs → Prop) (s t : State), t.regs = s.regs → t.mem = s.mem → t.tags = s.tags →
      (Is s ∧ G s.regs) → (Is t ∧ G t.regs) :=
    fun _ s t hr hm ht h => ⟨hSameS s t hr hm ht h.1, hr ▸ h.2⟩
  intro s hs hg
  refine (runOK2_self _).1 ?_
  induction p generalizing G s with
  | done => exact hSW s hs
  | setRegs g fp fr k ih =>
    cases hW with | setRegs hfp hk => ?_
    cases hC with | setRegs hck => ?_
    cases hR with | setRegs hrk => ?_
    have hsk := Prog.DrawsSafe.setRegs_iff.1 hCh
    simp only [Prog.ViewQuietTS] at hQ
    simp only [Prog.CallArgs] at hA
    rcases hQ with ⟨hd, hq⟩ | hl
    · exact ih hq hk hck hrk hsk _ hA _ (hSetS g fp hfp hd fr s hs) ⟨s, hg, rfl⟩
    · exact (runOK2_self _).2 (late_runOK_sets hSetW hLabelW hSkipW hUndefW k hl hk hsk _ (hSetW g fp hfp fr s (hSW s hs)))
  | bump site k ih =>
    have hq : Prog.ViewQuietTS R Term k := by simpa only [Prog.ViewQuietTS] using hQ
    have ha : Prog.CallArgs Q G k := by simpa only [Prog.CallArgs] using hA
    cases hW with | bump hk => ?_
    cases hC with | bump hck => ?_
    cases hR with | bump hrk => ?_
    have hsk := Prog.DrawsSafe.bump_iff.1 hCh
    exact runOK2_bind (runOK2_label (Is := fun t => Is t ∧ G t.regs) (hSameG G) site s ⟨hs, hg⟩)
      (fun _ t _ ht => ih hq hk hck hrk hsk G ha t ht.1 ht.2)
  | skip ks' k ih =>
    have hq : Prog.ViewQuietTS R Term k := by simpa only [Prog.ViewQuietTS] using hQ
    have ha : Prog.CallArgs Q G k := by simpa only [Prog.CallArgs] using hA
    cases hW with | skip hk => ?_
    cases hC with | skip hck => ?_
    cases hR with | skip hrk => ?_
    have hsk := Prog.DrawsSafe.skip_iff.1 hCh
    change RunOK2 Iw Iw E ((skipSites (ks' s.regs) >>= fun _ => k.run) s)
    exact runOK2_bind (runOK2_skip (Is := fun t => Is t ∧ G t.regs) (hSameG G) _ s ⟨hs, hg⟩)
      (fun _ t' _ ht' => ih hq hk hck hrk hsk G ha t' ht'.1 ht'.2)
  | peek f k ih =>
    have hq : ∀ v, Prog.ViewQuietTS R Term (k v) := by simpa only [Prog.ViewQuietTS] using hQ
    have ha : ∀ v, Prog.CallArgs Q (fun r => G r ∧ f r = v) (k v) := by simpa only [Prog.CallArgs] using hA
    cases hW with | peek hk => ?_
    cases hC with | peek hck => ?_
    cases hR with | peek hrk => ?_
    have hsk := Prog.DrawsSafe.peek_iff.1 hCh
    exact ih (f s.regs) (hq _) (hk _) (hck _) (hrk _) (hsk _) _ (ha _) s hs ⟨hg, rfl⟩
  | choose site u k ih =>
    have hq : ∀ v, Prog.ViewQuietTS R Term (k v) := by simpa only [Prog.ViewQuietTS] using hQ
    have ha : ∀ v, Prog.CallArgs Q G (k v) := by simpa only [Prog.CallArgs] using hA
    cases hW with | choose hk => ?_
    cases hC with | choose hck => ?_
    cases hR with | choose hrk => ?_
    obtain ⟨hsite, hsk⟩ := Prog.DrawsSafe.choose_iff.1 hCh
    exact runOK2_bind (runOK2_label (Is := fun t => Is t ∧ G t.regs) (hSameG G) site s ⟨hs, hg⟩) fun l t _ ht =>
      runOK2_bind (runOK2_undef (Is := fun t => Is t ∧ G t.regs) u hsite l t ht)
        fun v t' _ ht' => ih v (hq v) (hk v) (hck v) (hrk v) (hsk v) G (ha v) t' ht'.1 ht'.2
  | test c t e iht ihe =>
    obtain ⟨hqt, hqe⟩ : Prog.ViewQuietTS R Term t ∧ Prog.ViewQuietTS R Term e := by
      simpa only [Prog.ViewQuietTS] using hQ
    obtain ⟨hat, hae⟩ := (by simpa only [Prog.CallArgs] using hA :
      Prog.CallArgs Q (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = true) t ∧
        Prog.CallArgs Q (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = false) e)
    cases hW with | test hkt hke => ?_
    cases hC with | test hct hce => ?_
    cases hR with | test hrt hre => ?_
    obtain ⟨hst, hse⟩ := Prog.DrawsSafe.test_iff.1 hCh
    change RunOK2 Iw Iw E ((if c s then t.run else e.run) s)
    split
    · exact iht hqt hkt hct hrt hst _ hat s hs ⟨hg, s, rfl, by assumption⟩
    · exact ihe hqe hke hce hre hse _ hae s hs ⟨hg, s, rfl, by simpa using ‹¬c s = true›⟩
  | call c k ih =>
    have hq : ((∀ s, ¬ Term (c s)) ∧ ∀ v, Prog.ViewQuietTS R Term (k v)) ∨ ((∀ s, Term (c s)) ∧ ∀ v, (k v).Late) := by
      simpa only [Prog.ViewQuietTS] using hQ
    obtain ⟨hargs, ha⟩ := Prog.CallArgs.call_iff.1 hA
    cases hW with | call hk => ?_
    cases hC with | call hkind hck => ?_
    cases hR with | call hrk => ?_
    have hsk := Prog.DrawsSafe.call_iff.1 hCh
    change RunOK2 Iw Iw E (((c s).run >>= fun v => (k v).run) s)
    rcases hq with ⟨hnt, hq⟩ | ⟨hterm, hlate⟩
    · exact runOK2_bind (hCall (c s) s (hkind s) hs (hargs s hg) (hnt s)) fun v t hrun ht =>
        ih v (hq v) (hk v) (hck v) (hrk v) (hsk v) _ (ha v) t ht ⟨s, t, hg, hrun, rfl⟩
    · exact runOK2_bind (hCallT (c s) s (hkind s) hs (hargs s hg) (hterm s)) fun v t _ ht =>
        (runOK2_self _).2 (late_runOK_sets hSetW hLabelW hSkipW hUndefW (k v) (hlate v) (hk v) (hsk v) t ht)
  | raise e =>
    cases hR with | raise hrk => ?_
    change RunOK2 Iw Iw E (EStateM.Result.error (Sail.Error.User (e s)) s : EStateM.Result _ State Unit)
    exact hRaise (e s) s (hrk s) hs

/-- A branch-bookkeeping register update: it keeps cycle readiness (`ReadySet`) and avoids the frame,
kernel-maintained, translation-control and `ShouldAdvanceIT` locations. -/
@[expose] def BranchSetOK (g : State → Regs → Regs) (fp : Footprint) : Prop :=
  ReadySet g fp ∧ (∀ k ∈ execFrameLocs, ∀ l ∈ fp, UserView.LocAlg.overlap k l = false) ∧
  (∀ k ∈ kmcLocs, ∀ l ∈ fp, UserView.LocAlg.overlap k l = false) ∧
  (∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ fp, UserView.LocAlg.overlap k l = false) ∧
  (∀ l ∈ fp, UserView.LocAlg.overlap (.field .ShouldAdvanceIT) l = false)

/-- A census register update: inside the census footprint `W`, and data-only or branch bookkeeping. -/
@[expose] def CensusSet (W : Footprint) (g : State → Regs → Regs) (fp : Footprint) : Prop :=
  (∀ l ∈ fp, l ∈ W) ∧ ((∀ l ∈ fp, l ∈ s3DataLocs) ∨ BranchSetOK g fp)

private theorem agree_of_disjoint' {ls fp : List Loc} {g : Regs → Regs} (fr : Footprint.Frames fp g)
    (hd : ∀ k ∈ ls, ∀ l ∈ fp, UserView.LocAlg.overlap k l = false) (r : Regs) : Agree ls r (g r) :=
  fun k hk => UserView.LocAlg.agreeAt_symm (UserView.LocAlg.frames_unchanged fr (hd k hk) r)

theorem execW_set_branch {sX : State} (g : State → Regs → Regs) (fp : Footprint) (hB : BranchSetOK g fp)
    (fr : ∀ s, fp.Frames (g s)) (s : State) (h : ExecW sX s) : ExecW sX {s with regs := g s s.regs} := by
  obtain ⟨hR, hEF, hK, hT, hI⟩ := hB
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨readySet_hSet g fp hR fr s h1, execFrame_frames_disjoint fp (g s) (fr s) hEF s.regs h2,
    kmc_of_agree (agree_of_disjoint' (fr s) hK s.regs) h3, ?_, ?_, Cycle.takenInv_congr (e := s) rfl rfl h6⟩
  · have a := agree_of_disjoint' (ls := [.field .ShouldAdvanceIT]) (fr s) (by simpa using hI) s.regs
    have := congrArg (fun q : Regs => q.ShouldAdvanceIT) (a _ (List.mem_singleton_self _))
    simp only [Loc.copy] at this
    rw [show Register.ShouldAdvanceIT.get (g s s.regs) = Register.ShouldAdvanceIT.get s.regs from this.symm]
    exact h4
  · intro va
    rw [← h5 va]
    exact ArchFacts.cfgAtControlLocal s _ va (agree_of_disjoint' (fr s) hT s.regs)

theorem execW_set_census {sX : State} (g : State → Regs → Regs) (fp : Footprint)
    (hC : (∀ l ∈ fp, l ∈ s3DataLocs) ∨ BranchSetOK g fp)
    (fr : ∀ s, fp.Frames (g s)) (s : State) (h : ExecW sX s) : ExecW sX {s with regs := g s s.regs} :=
  hC.elim (fun hd => execW_set g fp hd fr s h) (fun hb => execW_set_branch g fp hb fr s h)

theorem execInvW_set_census {sX : State} (W : Footprint) (hWd : W.Pairwise Exception.Disj)
    (g : State → Regs → Regs) (fp : Footprint) (hC : CensusSet W g fp)
    (hd : ∀ r ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false)
    (fr : ∀ s, fp.Frames (g s)) (s : State) (h : ExecInvW W sX s) : ExecInvW W sX {s with regs := g s s.regs} :=
  ⟨⟨execW_set_census g fp hC.2 fr s h.1.1, fun k hk =>
      UserView.LocAlg.agreeAt_trans (h.1.2 k hk) (agree_of_disjoint' (fr s) hd s.regs k hk)⟩,
    Exception.restore_trans hWd _ _ _ h.2 (restore_mono_dup fp W hC.1 hWd s.regs (g s s.regs) (fr s s.regs))⟩

/-- **`prog_runOK_execInvTS` for census register updates** (data-only or branch bookkeeping). -/
theorem prog_runOK_execInvTS_sets {E : State → Prop} {cs : List CallKind} {rks : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop} {Term : ∀ {α : Type}, Call α → Prop}
    (sX : State) (W : Footprint) (hWd : W.Pairwise Exception.Disj)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvW W sX s → Q s c → ¬ Term c →
      RunOK2 (ExecInvW W sX) (ExecW sX) E ((c.run : SailM α) s))
    (hCallT : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvW W sX s → Q s c → Term c →
      RunOK2 (ExecW sX) (ExecW sX) E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvW W sX s →
      RunOK2 (ExecInvW W sX) (ExecW sX) E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hQ : p.ViewQuietTS Exception.Iesb.entryReadLocs Term) (hW : ProgSetsSat (CensusSet W) p)
    (hC : p.Calls cs) (hR : p.Raises rks) (hCh : p.DrawsSafe) (hA : p.CallArgs Q (fun _ => True)) :
    ∀ s, ExecInvW W sX s → RunOK (ExecW sX) E (p.run s) := fun s hs =>
  prog_runOK_quietTS_args_sets (Is := ExecInvW W sX) (Iw := ExecW sX) (R := Exception.Iesb.entryReadLocs)
    (P := CensusSet W)
    (fun _ h => h.1.1)
    (fun g fp hP hd fr s hs => execInvW_set_census W hWd g fp hP hd fr s hs)
    (fun g fp hP fr s hs => execW_set_census g fp hP.2 fr s hs)
    (fun _ _ hr hm ht h => execInvW_same hr hm ht h) (fun _ _ hr hm ht h => execW_same hr hm ht h)
    hCall hCallT hRaise p hQ hW hC hR hCh _ hA s hs trivial

/-- Data-only programs: `Prog.Writes` into the census footprint gives census register updates. -/
theorem censusSets_of_writes {W ws : Footprint} {p : Prog} (h : p.Writes ws) (hwW : ∀ l ∈ ws, l ∈ W)
    (hws : ∀ l ∈ ws, l ∈ s3DataLocs) : ProgSetsSat (CensusSet W) p := by
  induction h with
  | done => exact .done
  | setRegs hfp _ ih => exact .setRegs ⟨fun l hl => hwW l (hfp l hl), .inl fun l hl => hws l (hfp l hl)⟩ ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

theorem ProgSetsSat.imp' {P P' : (State → Regs → Regs) → Footprint → Prop} {p : Prog}
    (hPP : ∀ g fp, P g fp → P' g fp) (h : ProgSetsSat P p) : ProgSetsSat P' p := by
  induction h with
  | done => exact .done
  | setRegs hp _ ih => exact .setRegs (hPP _ _ hp) ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

/-- Branch programs: readiness-keeping updates (`rs_*`) whose declared writes avoid the frame, kernel-maintained,
translation-control and `ShouldAdvanceIT` locations give census register updates. -/
theorem censusSets_of_ready {W ws : Footprint} {p : Prog} (hR : ProgSetsSat ReadySet p) (h : p.Writes ws)
    (hwW : ∀ l ∈ ws, l ∈ W)
    (hEF : ∀ k ∈ execFrameLocs, ∀ l ∈ ws, UserView.LocAlg.overlap k l = false)
    (hK : ∀ k ∈ kmcLocs, ∀ l ∈ ws, UserView.LocAlg.overlap k l = false)
    (hT : ∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ ws, UserView.LocAlg.overlap k l = false)
    (hI : ∀ l ∈ ws, UserView.LocAlg.overlap (.field .ShouldAdvanceIT) l = false) :
    ProgSetsSat (CensusSet W) p :=
  ProgSetsSat.imp' (fun g fp ⟨hfp, hr⟩ => ⟨fun l hl => hwW l (hfp l hl), .inr ⟨hr,
      fun k hk l hl => hEF k hk l (hfp l hl), fun k hk l hl => hK k hk l (hfp l hl),
      fun k hk l hl => hT k hk l (hfp l hl), fun l hl => hI l (hfp l hl)⟩⟩)
    (ProgSetsSat.and (progSetsSat_of_writes h) hR)

/-- Two write bounds give their intersection. -/
theorem Prog.writes_filter {A B : List Loc} {p : Prog} (hA : p.Writes A) (hB : p.Writes B) :
    p.Writes (A.filter (fun l => decide (l ∈ B))) := by
  induction hA with
  | done => exact .done
  | setRegs hfp _ ih =>
    cases hB with
    | setRegs hfp' hk => exact .setRegs (fun l hl => List.mem_filter.2 ⟨hfp l hl, by simpa using hfp' l hl⟩) (ih hk)
  | bump _ ih => cases hB with | bump hk => exact .bump (ih hk)
  | skip _ ih => cases hB with | skip hk => exact .skip (ih hk)
  | peek _ ih => cases hB with | peek hk => exact .peek fun v => ih v (hk v)
  | choose _ ih => cases hB with | choose hk => exact .choose fun v => ih v (hk v)
  | test _ _ iht ihe => cases hB with | test ht he => exact .test (iht ht) (ihe he)
  | call _ ih => cases hB with | call hk => exact .call fun v => ih v (hk v)
  | raise => exact .raise

/-- The branch bookkeeping branch programs write besides data: PC, branch type, branch-taken flag. -/
@[expose] def branchLocs : List Loc := [.field ._PC, .field .Branchtypetaken, .field .«__BranchTaken», .field .BTypeNext]

/-- The locations a census program may write: data and branch bookkeeping. -/
@[expose] def censusLocs : List Loc := s3DataLocs ++ branchLocs

/-- A form's census writes: its declared writes that are census locations. -/
@[expose] def censusWrites {f : Form} (w : FormWitness f) : List Loc :=
  w.effects.writes.filter (fun l => decide (l ∈ censusLocs))

/-- The locations a form's calls may write (decision 112): data locations, and `profAmbient`
(`= CycleAmbient.tail`), which a mid-program `.profile` call writes. -/
@[expose] def censusCallLocs : List Loc := s3DataLocs ++ CycleAmbient.tail

/-- A form's census writes that are not already call writes (decision 112: a `.profile` call's `profAmbient` can
repeat declared SPE / PMU writes, so they are dropped here to keep the footprint duplicate-free). -/
@[expose] def censusWritesNC {f : Form} (w : FormWitness f) : List Loc :=
  (censusWrites w).filter (fun l => decide (l ∉ callWrites w.effects.calls))

/-- **The census footprint** of a form: `execWritesFp (censusWritesNC w ++ callWrites w.effects.calls)`, the
`GapCtx.foot` shape. -/
@[expose] def censusWritesFp {f : Form} (w : FormWitness f) : Footprint :=
  (censusWritesNC w ++ callWrites w.effects.calls).insert (.bInt .SEE)

/-- Every census write is in the census footprint (directly, or as a call write). -/
theorem mem_censusWritesFp_of_census {f : Form} {w : FormWitness f} {l : Loc} (h : l ∈ censusWrites w) :
    l ∈ censusWritesFp w := by
  refine List.mem_insert_of_mem ?_
  by_cases hc : l ∈ callWrites w.effects.calls
  · exact List.mem_append_right _ hc
  · exact List.mem_append_left _ (List.mem_filter.2 ⟨h, by simpa using hc⟩)

/-- **Census fields 1–3** (replacing `PartTakenCensusOK`'s write-footprint fields): every register update of every
case program is a census update into `censusWritesFp w`; the call writes are data locations; and the footprint is
entry-compatible (`WriteFpOKDedup`), pairwise disjoint and duplicate-free. -/
@[expose] def CensusFpOK {f : Form} (w : FormWitness f) : Prop :=
  (∀ (real : Type) [SailReal real] [SailReal.Laws real] (cs : Case w.spec.Fields), cs ∈ w.spec.cases →
    ∀ fields, ProgSetsSat (CensusSet (censusWritesFp w)) (cs.prog real fields)) ∧
  (∀ l ∈ callWrites w.effects.calls, l ∈ censusCallLocs) ∧
  S3CensusFpCore.WriteFpOKDedup (censusWritesFp w) ∧ (censusWritesFp w).Pairwise Exception.Disj ∧
  (censusWritesFp w).Nodup

theorem mem_censusWritesFp_of {f : Form} {w : FormWitness f} {l : Loc} (h : l ∈ w.effects.writes)
    (hc : l ∈ censusLocs) : l ∈ censusWritesFp w :=
  mem_censusWritesFp_of_census (List.mem_filter.2 ⟨h, by simpa using hc⟩)

/-- Data forms: the program-write census (`Writes s3DataLocs`) gives field 1. -/
theorem censusSets_data {f : Form} {w : FormWitness f} {p : Prog} (hW : p.Writes w.effects.writes)
    (hD : p.Writes s3DataLocs) : ProgSetsSat (CensusSet (censusWritesFp w)) p :=
  censusSets_of_writes (Prog.writes_filter hW hD)
    (fun l hl => have h := List.mem_filter.1 hl
      mem_censusWritesFp_of h.1 (List.mem_append_left _ (by simpa using h.2)))
    (fun l hl => by simpa using (List.mem_filter.1 hl).2)

/-- Branch forms: the census-location write bound and `ReadySet` (`rs_*`) give field 1. -/
theorem censusSets_branch {f : Form} {w : FormWitness f} {p : Prog} (hW : p.Writes w.effects.writes)
    (hB : p.Writes censusLocs) (hR : ProgSetsSat ReadySet p)
    (hEF : ∀ k ∈ execFrameLocs, ∀ l ∈ censusWrites w, UserView.LocAlg.overlap k l = false)
    (hK : ∀ k ∈ kmcLocs, ∀ l ∈ censusWrites w, UserView.LocAlg.overlap k l = false)
    (hT : ∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ censusWrites w, UserView.LocAlg.overlap k l = false)
    (hI : ∀ l ∈ censusWrites w, UserView.LocAlg.overlap (.field .ShouldAdvanceIT) l = false) :
    ProgSetsSat (CensusSet (censusWritesFp w)) p :=
  censusSets_of_ready hR (Prog.writes_filter hW hB)
    (fun l hl => mem_censusWritesFp_of_census hl) hEF hK hT hI

/-- Data forms whose declared writes are already data locations (`S3WritesSub` `ws_*`) give field 1. -/
theorem censusSets_sub {f : Form} {w : FormWitness f} {p : Prog} (hW : p.Writes w.effects.writes)
    (hs : ∀ l ∈ w.effects.writes, l ∈ s3DataLocs) : ProgSetsSat (CensusSet (censusWritesFp w)) p :=
  censusSets_of_writes hW (fun l hl => mem_censusWritesFp_of hl (List.mem_append_left _ (hs l hl))) hs


/-- The census locations are the signed `takenLocs` (decision (A)). -/
theorem censusLocs_eq_taken : censusLocs = Cycle.takenLocs := by
  first
  | rfl
  | decide +kernel
  | (unfold censusLocs Cycle.takenLocs branchLocs; rw [s3DataLocs_eq, censusDataLocs_eq])

theorem censusWrites_eq_taken {f : Form} (w : FormWitness f) : censusWrites w = Cycle.takenWrites w.effects.writes := by
  unfold censusWrites Cycle.takenWrites; rw [censusLocs_eq_taken]

/-- The `GapCtx.foot` bound: the census writes outside the call writes lie in `takenLocs` (data and branch
locations). -/
theorem censusWritesNC_gap {f : Form} {w : FormWitness f} {l : Loc} (h : l ∈ censusWritesNC w) : l ∈ Cycle.takenLocs := by
  rw [← censusLocs_eq_taken]
  exact of_decide_eq_true (List.mem_filter.1 (List.mem_filter.1 h).1).2

/-- The census universe: every census footprint lies in it (`censusWritesFp_sub`). -/
@[expose] def censusU : Footprint := censusLocs ++ CycleAmbient.tail ++ [.bInt .SEE]

private theorem censusU_bool : ∀ el : BitVec 2, el = 1#2 ∨ el = 2#2 →
    (S3CensusFpCore.entryFp el).Pairwise (fun a b => UserView.LocAlg.overlap a b = false ∧ UserView.LocAlg.overlap b a = false) ∧
    (S3CensusFpCore.entryFp el).Nodup ∧
    ∀ b ∈ censusU, b ∈ S3CensusFpCore.entryFp el ∨ ∀ a ∈ S3CensusFpCore.entryFp el,
      (UserView.LocAlg.overlap a b = false ∧ UserView.LocAlg.overlap b a = false) := by
  intro el hel
  rcases hel with rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The census universe against entry** (checked once, for both target levels). -/
theorem censusU_ok : ∀ el : BitVec 2, el = 1#2 ∨ el = 2#2 →
    (S3CensusFpCore.entryFp el).Pairwise Exception.Disj ∧ (S3CensusFpCore.entryFp el).Nodup ∧
    ∀ b ∈ censusU, b ∉ S3CensusFpCore.entryFp el → ∀ a ∈ S3CensusFpCore.entryFp el, Exception.Disj a b := by
  intro el hel
  obtain ⟨h1, h2, h3⟩ := censusU_bool el hel
  exact ⟨S3CensusFpCore.pairwise_disj_of h1, h2, fun b hb hn a ha => ((h3 b hb).resolve_left hn) a ha⟩

theorem censusWritesFp_sub {f : Form} {w : FormWitness f}
    (h2 : ∀ l ∈ callWrites w.effects.calls, l ∈ censusCallLocs) : ∀ b ∈ censusWritesFp w, b ∈ censusU := by
  intro b hb
  simp only [censusWritesFp, censusWritesNC, List.mem_insert_iff, List.mem_append, censusWrites, List.mem_filter,
    decide_eq_true_eq] at hb
  have hc : b ∈ censusLocs ++ CycleAmbient.tail → b ∈ censusU := fun h => List.mem_append_left _ h
  rcases hb with rfl | ⟨⟨_, h⟩, _⟩ | h
  · exact List.mem_append_right _ (List.mem_singleton.2 rfl)
  · exact hc (List.mem_append_left _ h)
  · rcases List.mem_append.1 (show b ∈ s3DataLocs ++ CycleAmbient.tail from h2 b h) with hd | ha
    · exact hc (List.mem_append_left _ (show b ∈ s3DataLocs ++ branchLocs from List.mem_append_left _ hd))
    · exact hc (List.mem_append_right _ ha)

/-- **Census field 3 from fields 2, 4, 5**: no per-form entry check. -/
theorem censusDedup {f : Form} {w : FormWitness f}
    (h2 : ∀ l ∈ callWrites w.effects.calls, l ∈ censusCallLocs)
    (hd : (censusWritesFp w).Pairwise Exception.Disj) (hn : (censusWritesFp w).Nodup) :
    S3CensusFpCore.WriteFpOKDedup (censusWritesFp w) :=
  S3CensusFpCore.writeFpOKDedup_of_sub censusU_ok (censusWritesFp_sub h2) hd hn

#print axioms censusU_ok
#print axioms censusDedup
end

#print axioms prog_runOK_execInvTS_sets
#print axioms censusSets_of_writes
#print axioms censusSets_of_ready
#print axioms censusSets_data
#print axioms censusSets_branch

end IsaWitness.Std.Cycle.Proof
