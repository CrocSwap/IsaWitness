/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict.Defs
import all IsaWitness.Std.Cycle.Proof.S3TerminalCallStrict.Defs
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std
public section

/-- Beyond a write to the visible state or a terminal call, require that the
suffix returns. In particular, an undefined raise is still an entry path. -/
@[expose] def Prog.Returns (p : Prog) : Prop := ∀ s, ∃ t, p.run s = .ok () t

@[expose] def Prog.ErrorQuiet (R : List Loc) (Term : ∀ {α : Type}, Call α → Prop) : Prog → Prop
  | .done => True
  | .setRegs _ fp _ k => ((∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) ∧ Prog.ErrorQuiet R Term k) ∨ k.Returns
  | .bump _ k => Prog.ErrorQuiet R Term k
  | .skip _ k => Prog.ErrorQuiet R Term k
  | .peek _ k => ∀ v, Prog.ErrorQuiet R Term (k v)
  | .choose _ _ k => ∀ v, Prog.ErrorQuiet R Term (k v)
  | .test _ t e => Prog.ErrorQuiet R Term t ∧ Prog.ErrorQuiet R Term e
  | .call c k => ((∀ s, ¬ Term (c s)) ∧ ∀ v, Prog.ErrorQuiet R Term (k v)) ∨ ((∀ s, Term (c s)) ∧ ∀ v, (k v).Returns)
  | .raise _ => True


end
end IsaWitness.Std
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

private theorem after_return {Iw E : State → Prop} {p : Prog} (h : p.Returns) (s : State) :
    RunOK2 (fun _ => True) Iw E (p.run s) := by
  obtain ⟨_, eq⟩ := h s
  rw [eq]; exact True.intro

/-- Success imposes no state constraint. Untaken errors satisfy Iw, taken errors E. -/
public theorem prog_errorQuiet_args {Is Iw E : State → Prop} {R ws : List Loc} {cs : List CallKind}
    {rks : List RaiseKind} {Q : ∀ {α : Type}, State → Call α → Prop}
    {Term : ∀ {α : Type}, Call α → Prop}
    (hSetS : ∀ (g : State → Regs → Regs) (fp : Footprint), (∀ l ∈ fp, l ∈ ws) →
      (∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) → (∀ s, fp.Frames (g s)) →
      ∀ s, Is s → Is {s with regs := g s s.regs})
    (hSameS : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Is s → Is t)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → Q s c → ¬ Term c →
      RunOK2 Is Iw E ((c.run : SailM α) s))
    (hCallT : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → Q s c → Term c →
      RunOK2 (fun _ => True) Iw E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → Is s →
      RunOK2 (fun _ => True) Iw E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hQ : p.ErrorQuiet R Term) (hW : p.Writes ws) (hC : p.Calls cs) (hR : p.Raises rks)
    (hCh : p.DrawsSafe) (G : Regs → Prop) (hA : p.CallArgs Q G) :
    ∀ s, Is s → G s.regs → RunOK2 (fun _ => True) Iw E (p.run s) := by
  have hSameG : ∀ (G : Regs → Prop) (s t : State), t.regs = s.regs → t.mem = s.mem → t.tags = s.tags →
      (Is s ∧ G s.regs) → (Is t ∧ G t.regs) :=
    fun _ s t hr hm ht h => ⟨hSameS s t hr hm ht h.1, hr ▸ h.2⟩
  intro s hs hg
  induction p generalizing G s with
  | done => exact True.intro
  | setRegs g fp fr k ih =>
    cases hW with | setRegs hfp hk => ?_
    cases hC with | setRegs hck => ?_
    cases hR with | setRegs hrk => ?_
    have hsk := Prog.DrawsSafe.setRegs_iff.1 hCh
    simp only [Prog.ErrorQuiet] at hQ
    simp only [Prog.CallArgs] at hA
    rcases hQ with ⟨hd, hq⟩ | hl
    · exact ih hq hk hck hrk hsk _ hA _ (hSetS g fp hfp hd fr s hs) ⟨s, hg, rfl⟩
    · exact after_return hl _
  | bump site k ih =>
    have hq : Prog.ErrorQuiet R Term k := by simpa only [Prog.ErrorQuiet] using hQ
    have ha : Prog.CallArgs Q G k := by simpa only [Prog.CallArgs] using hA
    cases hW with | bump hk => ?_
    cases hC with | bump hck => ?_
    cases hR with | bump hrk => ?_
    have hsk := Prog.DrawsSafe.bump_iff.1 hCh
    exact runOK2_bind (runOK2_label (Is := fun t => Is t ∧ G t.regs) (hSameG G) site s ⟨hs, hg⟩)
      (fun _ t _ ht => ih hq hk hck hrk hsk G ha t ht.1 ht.2)
  | skip ks' k ih =>
    have hq : Prog.ErrorQuiet R Term k := by simpa only [Prog.ErrorQuiet] using hQ
    have ha : Prog.CallArgs Q G k := by simpa only [Prog.CallArgs] using hA
    cases hW with | skip hk => ?_
    cases hC with | skip hck => ?_
    cases hR with | skip hrk => ?_
    have hsk := Prog.DrawsSafe.skip_iff.1 hCh
    change RunOK2 (fun _ => True) Iw E ((skipSites (ks' s.regs) >>= fun _ => k.run) s)
    exact runOK2_bind (runOK2_skip (Is := fun t => Is t ∧ G t.regs) (hSameG G) _ s ⟨hs, hg⟩)
      (fun _ t' _ ht' => ih hq hk hck hrk hsk G ha t' ht'.1 ht'.2)
  | peek f k ih =>
    have hq : ∀ v, Prog.ErrorQuiet R Term (k v) := by simpa only [Prog.ErrorQuiet] using hQ
    have ha : ∀ v, Prog.CallArgs Q (fun r => G r ∧ f r = v) (k v) := by simpa only [Prog.CallArgs] using hA
    cases hW with | peek hk => ?_
    cases hC with | peek hck => ?_
    cases hR with | peek hrk => ?_
    have hsk := Prog.DrawsSafe.peek_iff.1 hCh
    exact ih (f s.regs) (hq _) (hk _) (hck _) (hrk _) (hsk _) _ (ha _) s hs ⟨hg, rfl⟩
  | choose site u k ih =>
    have hq : ∀ v, Prog.ErrorQuiet R Term (k v) := by simpa only [Prog.ErrorQuiet] using hQ
    have ha : ∀ v, Prog.CallArgs Q G (k v) := by simpa only [Prog.CallArgs] using hA
    cases hW with | choose hk => ?_
    cases hC with | choose hck => ?_
    cases hR with | choose hrk => ?_
    obtain ⟨hsite, hsk⟩ := Prog.DrawsSafe.choose_iff.1 hCh
    exact runOK2_bind (runOK2_label (Is := fun t => Is t ∧ G t.regs) (hSameG G) site s ⟨hs, hg⟩) fun l t _ ht =>
      runOK2_bind (runOK2_undef (Is := fun t => Is t ∧ G t.regs) u hsite l t ht)
        fun v t' _ ht' => ih v (hq v) (hk v) (hck v) (hrk v) (hsk v) G (ha v) t' ht'.1 ht'.2
  | test c t e iht ihe =>
    obtain ⟨hqt, hqe⟩ : Prog.ErrorQuiet R Term t ∧ Prog.ErrorQuiet R Term e := by
      simpa only [Prog.ErrorQuiet] using hQ
    obtain ⟨hat, hae⟩ := (by simpa only [Prog.CallArgs] using hA :
      Prog.CallArgs Q (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = true) t ∧
        Prog.CallArgs Q (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = false) e)
    cases hW with | test hkt hke => ?_
    cases hC with | test hct hce => ?_
    cases hR with | test hrt hre => ?_
    obtain ⟨hst, hse⟩ := Prog.DrawsSafe.test_iff.1 hCh
    change RunOK2 (fun _ => True) Iw E ((if c s then t.run else e.run) s)
    split
    · exact iht hqt hkt hct hrt hst _ hat s hs ⟨hg, s, rfl, by assumption⟩
    · exact ihe hqe hke hce hre hse _ hae s hs ⟨hg, s, rfl, by simpa using ‹¬c s = true›⟩
  | call c k ih =>
    have hq : ((∀ s, ¬ Term (c s)) ∧ ∀ v, Prog.ErrorQuiet R Term (k v)) ∨ ((∀ s, Term (c s)) ∧ ∀ v, (k v).Returns) := by
      simpa only [Prog.ErrorQuiet] using hQ
    obtain ⟨hargs, ha⟩ := Prog.CallArgs.call_iff.1 hA
    cases hW with | call hk => ?_
    cases hC with | call hkind hck => ?_
    cases hR with | call hrk => ?_
    have hsk := Prog.DrawsSafe.call_iff.1 hCh
    change RunOK2 (fun _ => True) Iw E (((c s).run >>= fun v => (k v).run) s)
    rcases hq with ⟨hnt, hq⟩ | ⟨hterm, hlate⟩
    · exact runOK2_bind (hCall (c s) s (hkind s) hs (hargs s hg) (hnt s)) fun v t hrun ht =>
        ih v (hq v) (hk v) (hck v) (hrk v) (hsk v) _ (ha v) t ht ⟨s, t, hg, hrun, rfl⟩
    · exact runOK2_bind (hCallT (c s) s (hkind s) hs (hargs s hg) (hterm s)) fun v t _ _ =>
        after_return (hlate v) t
  | raise e =>
    cases hR with | raise hrk => ?_
    change RunOK2 (fun _ => True) Iw E (EStateM.Result.error (Sail.Error.User (e s)) s : EStateM.Result _ State Unit)
    exact hRaise (e s) s (hrk s) hs

end IsaWitness.Std.Cycle.Proof

