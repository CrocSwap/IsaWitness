/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.S3V2.RunOK
public import IsaWitness.Base.Interface.FormValid

/-!
# L6 Lane L2 (M9 ErrorCallRoutes): `ErrorQuiet` (D1043, v10 `Cycle.Proof.ErrorQuiet`)

Defines `Prog.Returns` and `Prog.ErrorQuiet` and proves `prog_errorQuiet_args`.
-/

@[expose] public noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2

namespace IsaWitness.Cycle.Proof.L6.L2
set_option autoImplicit false

/-- Beyond a write to the visible state or a terminal call, require that the
suffix returns. In particular, an undefined raise is still an entry path. -/
def Prog.Returns (p : Prog) : Prop := ∀ s, ∃ t, p.run s = .ok () t

/-- Structural error-quietness predicate over a register footprint `R` and terminal calls `Term`. -/
def Prog.ErrorQuiet (R : List Loc) (Term : ∀ {α : Type}, Call α → Prop) : Prog → Prop
  | .done => True
  | .setRegs _ fp k =>
      ((∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) ∧
        Prog.ErrorQuiet R Term k) ∨ Prog.Returns k
  | .bump _ k => Prog.ErrorQuiet R Term k
  | .skip _ k => Prog.ErrorQuiet R Term k
  | .peek _ k => ∀ v, Prog.ErrorQuiet R Term (k v)
  | .choose _ _ k => ∀ v, Prog.ErrorQuiet R Term (k v)
  | .test _ t e => Prog.ErrorQuiet R Term t ∧ Prog.ErrorQuiet R Term e
  | .call c k =>
      ((∀ s, ¬ Term (c s)) ∧ ∀ v, Prog.ErrorQuiet R Term (k v)) ∨
      ((∀ s, Term (c s)) ∧ ∀ v, Prog.Returns (k v))
  | .raise _ => True

private theorem undef_pure_l2 {α : Type} (u : Undef α) (hu : u.Safe)
    (l : ChoiceLabel) (s : State) : ∃ v, u.run l s = .ok v s := by
  cases u with
  | bits _ => exact ⟨_, rfl⟩
  | bool => exact ⟨_, rfl⟩
  | int => exact ⟨_, rfl⟩
  | nat => exact ⟨_, rfl⟩
  | range lo hi =>
    change lo ≤ hi at hu
    simp only [Undef.run, PreSail.undefined_range_at, hu, ↓reduceIte, bind, EStateM.bind, pure,
      EStateM.pure, PreSail.chooseAt]
    exact ⟨_, rfl⟩
  | real => exact ⟨_, rfl⟩
  | model _ => exact hu l s

private theorem run_setRegs_l2 (g : State → Regs → Regs) (fp : Footprint) (k : Prog) (s : State) :
    (Prog.setRegs g fp k).run s = k.run { s with regs := g s s.regs } := rfl

private theorem run_bump_l2 (site : Nat) (k : Prog) (s : State) :
    (Prog.bump site k).run s = k.run (bumpState site s) := rfl

private theorem run_skip_l2 (ks : Regs → List Nat) (k : Prog) (s : State) :
    (Prog.skip ks k).run s = k.run (skipState (ks s.regs) s) := by
  change (EStateM.bind (skipSites (ks s.regs)) (fun _ => k.run) s) = _
  suffices ∀ (sites : List Nat) (u : State),
      EStateM.bind (skipSites sites) (fun _ => k.run) u = k.run (skipState sites u) from
    this (ks s.regs) s
  intro sites
  induction sites with
  | nil => intro u; rfl
  | cons n ns ih => intro u; exact ih (bumpState n u)

private theorem run_peek_l2 {α : Type} (f : Regs → α) (k : α → Prog) (s : State) :
    (Prog.peek f k).run s = (k (f s.regs)).run s := rfl

private theorem run_choose_l2 {α : Type} (site : Nat) (u : Undef α) (k : α → Prog) (s : State) :
    (Prog.choose site u k).run s =
      EStateM.bind (u.run (nextLabel site s)) (fun v => (k v).run) (bumpState site s) := rfl

private theorem run_test_l2 (c : State → Bool) (t e : Prog) (s : State) :
    (Prog.test c t e).run s = if c s then t.run s else e.run s := by
  simp only [Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases c s <;> rfl

private theorem after_return {Iw E : State → Prop} {p : Prog} (h : Prog.Returns p) (s : State) :
    RunOK2 (fun _ => True) Iw E (p.run s) := by
  obtain ⟨_, eq⟩ := h s
  rw [eq]; exact True.intro

private theorem skipState_preserves (ks : List Nat) (s : State) :
    (skipState ks s).regs = s.regs ∧ (skipState ks s).mem = s.mem ∧
      (skipState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

/-- Success imposes no state constraint. Untaken errors satisfy `Iw`, taken errors `E`. -/
theorem prog_errorQuiet_args {Is Iw E : State → Prop} {R ws : List Loc} {cs : List CallKind}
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
    (p : Prog) (hQ : Prog.ErrorQuiet R Term p) (hW : p.Writes ws) (hC : p.Calls cs)
    (hR : p.Raises rks) (hCh : p.DrawsSafe) (hFr : p.FramesOK) (G : Regs → Prop)
    (hA : p.CallArgs Q G) :
    ∀ s, Is s → G s.regs → RunOK2 (fun _ => True) Iw E (p.run s) := by
  intro s hs hg
  induction p generalizing G s with
  | done => exact True.intro
  | setRegs g fp k ih =>
    cases hW with | setRegs hfp hk => ?_
    cases hC with | setRegs hck => ?_
    cases hR with | setRegs hrk => ?_
    cases hFr with | setRegs hfr hfrk => ?_
    simp only [Prog.ErrorQuiet] at hQ
    simp only [Prog.CallArgs] at hA
    rcases hQ with ⟨hd, hq⟩ | hl
    · rw [run_setRegs_l2]
      exact ih hq hk hck hrk hCh hfrk _ hA _ (hSetS g fp hfp hd hfr s hs) ⟨s, hg, rfl⟩
    · rw [run_setRegs_l2]
      exact after_return hl _
  | bump site k ih =>
    cases hW with | bump hk => ?_
    cases hC with | bump hck => ?_
    cases hR with | bump hrk => ?_
    cases hFr with | bump hfrk => ?_
    rw [run_bump_l2]
    exact ih hQ hk hck hrk hCh hfrk G hA (bumpState site s)
      (hSameS s _ rfl rfl rfl hs) hg
  | skip sites k ih =>
    cases hW with | skip hk => ?_
    cases hC with | skip hck => ?_
    cases hR with | skip hrk => ?_
    cases hFr with | skip hfrk => ?_
    have hs1 := skipState_preserves (sites s.regs) s
    rw [run_skip_l2]
    exact ih hQ hk hck hrk hCh hfrk G hA (skipState (sites s.regs) s)
      (hSameS s _ hs1.1 hs1.2.1 hs1.2.2 hs) (by rw [hs1.1]; exact hg)
  | peek f k ih =>
    cases hW with | peek hk => ?_
    cases hC with | peek hck => ?_
    cases hR with | peek hrk => ?_
    cases hFr with | peek hfrk => ?_
    rw [run_peek_l2]
    exact ih (f s.regs) (hQ _) (hk _) (hck _) (hrk _) (hCh _) (hfrk _) _ (hA _) s hs ⟨hg, rfl⟩
  | choose site u k ih =>
    cases hW with | choose hk => ?_
    cases hC with | choose hck => ?_
    cases hR with | choose hrk => ?_
    cases hFr with | choose hfrk => ?_
    obtain ⟨hsite, hsk⟩ := hCh
    obtain ⟨v, hv⟩ := undef_pure_l2 u hsite (nextLabel site s) (bumpState site s)
    rw [run_choose_l2, EStateM.bind, hv]
    exact ih v (hQ v) (hk v) (hck v) (hrk v) (hsk v) (hfrk v) G (hA v) (bumpState site s)
      (hSameS s _ rfl rfl rfl hs) hg
  | test c t e iht ihe =>
    cases hW with | test hkt hke => ?_
    cases hC with | test hct hce => ?_
    cases hR with | test hrt hre => ?_
    cases hFr with | test hft hfe => ?_
    obtain ⟨hqt, hqe⟩ := hQ
    obtain ⟨hst, hse⟩ := hCh
    obtain ⟨hat, hae⟩ := hA
    rw [run_test_l2]
    split
    · exact iht hqt hkt hct hrt hst hft _ hat s hs ⟨hg, s, rfl, by assumption⟩
    · exact ihe hqe hke hce hre hse hfe _ hae s hs ⟨hg, s, rfl, by simpa using ‹¬c s = true›⟩
  | call c k ih =>
    cases hW with | call hk => ?_
    cases hC with | call hkind hck => ?_
    cases hR with | call hrk => ?_
    cases hFr with | call hfrk => ?_
    obtain ⟨hargs, ha⟩ := hA
    change RunOK2 (fun _ => True) Iw E (((c s).run >>= fun v => (k v).run) s)
    rcases hQ with ⟨hnt, hq⟩ | ⟨hterm, hlate⟩
    · exact runOK2_bind (hCall (c s) s (hkind s) hs (hargs s hg) (hnt s)) fun v t hrun ht =>
        ih v (hq v) (hk v) (hck v) (hrk v) (hCh v) (hfrk v) _ (ha v) t ht ⟨s, t, hg, hrun, rfl⟩
    · exact runOK2_bind (hCallT (c s) s (hkind s) hs (hargs s hg) (hterm s)) fun v t _ _ =>
        after_return (hlate v) t
  | raise e =>
    cases hR with | raise hrk => ?_
    change RunOK2 (fun _ => True) Iw E
      (EStateM.Result.error (Sail.Error.User (e s)) s : EStateM.Result _ State Unit)
    exact hRaise (e s) s (hrk s) hs

end IsaWitness.Cycle.Proof.L6.L2
