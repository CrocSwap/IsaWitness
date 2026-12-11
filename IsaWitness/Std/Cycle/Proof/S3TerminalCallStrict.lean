/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict.Defs
import all IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict.Defs
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-!
# S3: terminal calls, strict form (a `Term` call is only ever the last call)

`Prog.ViewQuietTS R Term` is `S3TerminalCall.Prog.ViewQuietT` with one change in the call clause: a call either has
no instance satisfying `Term` (and keeps the strong mode), or every instance satisfies `Term` and only `Prog.Late`
suffixes follow. So `hCall` receives `¬ Term c` and never has to keep the strong invariant across a terminal-kind call
(MSR DAIF / DIT / SSBS / TCO: such a write changes entry reads, so `ExecInvW` cannot hold after it).

Used by `S3PartTaken` Gap 11 (`sysCalls` / `sysCallsT`, boss 6940). Built next to `S3TerminalCall` (modsys) per
rule 7; the induction is a copy of `prog_runOK_quietT_args` with the non-terminal call case taking `¬ Term`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std

public section

namespace Prog.ViewQuietTS
variable {R : List Loc} {Term : ∀ {α : Type}, Call α → Prop}

theorem done_iff : Prog.done.ViewQuietTS R Term ↔ True := by simp only [Prog.ViewQuietTS]
theorem done : Prog.done.ViewQuietTS R Term := done_iff.2 trivial
theorem raise {e : State → exception} : (Prog.raise e).ViewQuietTS R Term := by simp only [Prog.ViewQuietTS]
theorem setRegs_iff {g : State → Regs → Regs} {fp : Footprint} {fr : ∀ s, fp.Frames (g s)} {k : Prog} :
    (Prog.setRegs g fp fr k).ViewQuietTS R Term ↔
      ((∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) ∧ k.ViewQuietTS R Term) ∨ k.Late := by
  simp only [Prog.ViewQuietTS]
theorem bump_iff {site : Nat} {k : Prog} : (Prog.bump site k).ViewQuietTS R Term ↔ k.ViewQuietTS R Term := by
  simp only [Prog.ViewQuietTS]
theorem skip_iff {ks : Regs → List Nat} {k : Prog} : (Prog.skip ks k).ViewQuietTS R Term ↔ k.ViewQuietTS R Term := by
  simp only [Prog.ViewQuietTS]
theorem peek_iff {α : Type} {f : Regs → α} {k : α → Prog} :
    (Prog.peek f k).ViewQuietTS R Term ↔ ∀ v, (k v).ViewQuietTS R Term := by simp only [Prog.ViewQuietTS]
theorem choose_iff {α : Type} {site : Nat} {u : Undef α} {k : α → Prog} :
    (Prog.choose site u k).ViewQuietTS R Term ↔ ∀ v, (k v).ViewQuietTS R Term := by simp only [Prog.ViewQuietTS]
theorem test_iff {c : State → Bool} {t e : Prog} :
    (Prog.test c t e).ViewQuietTS R Term ↔ t.ViewQuietTS R Term ∧ e.ViewQuietTS R Term := by
  simp only [Prog.ViewQuietTS]
theorem call_iff {α : Type} {c : State → Call α} {k : α → Prog} :
    (Prog.call c k).ViewQuietTS R Term ↔
      ((∀ s, ¬ Term (c s)) ∧ ∀ v, (k v).ViewQuietTS R Term) ∨ ((∀ s, Term (c s)) ∧ ∀ v, (k v).Late) := by
  simp only [Prog.ViewQuietTS]
/-- A terminal call: every instance satisfies `Term` and only late suffixes follow. -/
theorem call_terminal {α : Type} {c : State → Call α} {k : α → Prog} (hT : ∀ s, Term (c s))
    (hL : ∀ v, (k v).Late) : (Prog.call c k).ViewQuietTS R Term := call_iff.2 (.inr ⟨hT, hL⟩)

/-- A non-terminal call: no instance satisfies `Term`. -/
theorem call_nonterminal {α : Type} {c : State → Call α} {k : α → Prog} (hN : ∀ s, ¬ Term (c s))
    (hk : ∀ v, (k v).ViewQuietTS R Term) : (Prog.call c k).ViewQuietTS R Term := call_iff.2 (.inl ⟨hN, hk⟩)

end Prog.ViewQuietTS

/-- `ViewQuiet` is the `Term := False` case. -/
theorem Prog.viewQuietTS_of_viewQuiet {R : List Loc} :
    ∀ {p : Prog}, p.ViewQuiet R → p.ViewQuietTS R (fun _ => False)
  | .done, _ => trivial
  | .setRegs _ _ _ k, h => by
    simp only [Prog.ViewQuiet] at h
    simp only [Prog.ViewQuietTS]
    rcases h with ⟨hd, hk⟩ | hl
    · exact .inl ⟨hd, viewQuietTS_of_viewQuiet hk⟩
    · exact .inr hl
  | .bump _ k, h => by
    simp only [Prog.ViewQuiet] at h; simp only [Prog.ViewQuietTS]; exact viewQuietTS_of_viewQuiet h
  | .skip _ k, h => by
    simp only [Prog.ViewQuiet] at h; simp only [Prog.ViewQuietTS]; exact viewQuietTS_of_viewQuiet h
  | .peek _ k, h => by
    simp only [Prog.ViewQuiet] at h; simp only [Prog.ViewQuietTS]; exact fun v => viewQuietTS_of_viewQuiet (h v)
  | .choose _ _ k, h => by
    simp only [Prog.ViewQuiet] at h; simp only [Prog.ViewQuietTS]; exact fun v => viewQuietTS_of_viewQuiet (h v)
  | .test _ t e, h => by
    simp only [Prog.ViewQuiet] at h; simp only [Prog.ViewQuietTS]
    exact ⟨viewQuietTS_of_viewQuiet h.1, viewQuietTS_of_viewQuiet h.2⟩
  | .call _ k, h => by
    simp only [Prog.ViewQuiet] at h; simp only [Prog.ViewQuietTS]
    exact .inl ⟨fun _ h => h, fun v => viewQuietTS_of_viewQuiet (h v)⟩
  | .raise _, _ => trivial

end

end IsaWitness.Std

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **The two-mode induction with terminal calls.** As `prog_runOK_quiet_args`, plus: a call satisfying `Term` and
followed only by late suffixes discharges `hCallT`, whose normal results need only the weak invariant. -/
theorem prog_runOK_quietTS_args {Is Iw E : State → Prop} {R ws : List Loc} {cs : List CallKind}
    {rks : List RaiseKind} {Q : ∀ {α : Type}, State → Call α → Prop}
    {Term : ∀ {α : Type}, Call α → Prop}
    (hSW : ∀ s, Is s → Iw s)
    (hSetS : ∀ (g : State → Regs → Regs) (fp : Footprint), (∀ l ∈ fp, l ∈ ws) →
      (∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) → (∀ s, fp.Frames (g s)) →
      ∀ s, Is s → Is {s with regs := g s s.regs})
    (hSetW : ∀ (g : State → Regs → Regs) (fp : Footprint), (∀ l ∈ fp, l ∈ ws) → (∀ s, fp.Frames (g s)) →
      ∀ s, Iw s → Iw {s with regs := g s s.regs})
    (hSameS : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Is s → Is t)
    (hSameW : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Iw s → Iw t)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → Q s c → ¬ Term c →
      RunOK2 Is Iw E ((c.run : SailM α) s))
    (hCallT : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → Q s c → Term c →
      RunOK2 Iw Iw E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → Is s →
      RunOK2 Is Iw E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hQ : p.ViewQuietTS R Term) (hW : p.Writes ws) (hC : p.Calls cs) (hR : p.Raises rks)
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
    · exact (runOK2_self _).2 (late_runOK hSetW hLabelW hSkipW hUndefW k hl hk hsk _ (hSetW g fp hfp fr s (hSW s hs)))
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
        (runOK2_self _).2 (late_runOK hSetW hLabelW hSkipW hUndefW (k v) (hlate v) (hk v) (hsk v) t ht)
  | raise e =>
    cases hR with | raise hrk => ?_
    change RunOK2 Iw Iw E (EStateM.Result.error (Sail.Error.User (e s)) s : EStateM.Result _ State Unit)
    exact hRaise (e s) s (hrk s) hs

/-- **Program prefix with terminal calls.** The twin of `prog_runOK_execInv`: a terminal call (`Term`, only late
suffixes after it) needs only `ExecW sX` on its normal results (`hCallT`). -/
theorem prog_runOK_execInvTS {E : State → Prop} {ws : List Loc} {cs : List CallKind} {rks : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop} {Term : ∀ {α : Type}, Call α → Prop}
    (sX : State) (W : Footprint)
    (hWd : W.Pairwise Exception.Disj) (hwW : ∀ l ∈ ws, l ∈ W) (hws : ∀ l ∈ ws, l ∈ s3DataLocs)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvW W sX s → Q s c → ¬ Term c →
      RunOK2 (ExecInvW W sX) (ExecW sX) E ((c.run : SailM α) s))
    (hCallT : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvW W sX s → Q s c → Term c →
      RunOK2 (ExecW sX) (ExecW sX) E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvW W sX s →
      RunOK2 (ExecInvW W sX) (ExecW sX) E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hQ : p.ViewQuietTS Exception.Iesb.entryReadLocs Term) (hW : p.Writes ws) (hC : p.Calls cs)
    (hR : p.Raises rks) (hCh : p.DrawsSafe) (hA : p.CallArgs Q (fun _ => True)) :
    ∀ s, ExecInvW W sX s → RunOK (ExecW sX) E (p.run s) := fun s hs =>
  prog_runOK_quietTS_args (Is := ExecInvW W sX) (Iw := ExecW sX) (R := Exception.Iesb.entryReadLocs) (ws := ws)
    (fun _ h => h.1.1)
    (fun g fp hfp hd fr s hs => execInvW_set W hWd g fp (fun l hl => hwW l (hfp l hl))
      (fun l hl => hws l (hfp l hl)) hd fr s hs)
    (fun g fp hfp fr s hs => execW_set g fp (fun l hl => hws l (hfp l hl)) fr s hs)
    (fun _ _ hr hm ht h => execInvW_same hr hm ht h) (fun _ _ hr hm ht h => execW_same hr hm ht h)
    hCall hCallT hRaise p hQ hW hC hR hCh _ hA s hs trivial

end


end IsaWitness.Std.Cycle.Proof
