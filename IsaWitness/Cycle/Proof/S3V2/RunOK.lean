/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs

@[expose] public noncomputable section
/-! # IsaWitness.Cycle.Proof.S3V2.RunOK

Pure `Prog` inductions for `RunOK` / `RunOK2` with D651/D882 `Prog.FramesOK`:
`prog_runOK_quietTS_args_sets` (verbatim v10 `S3CensusFp.prog_runOK_quietTS_args_sets` adapted to
3-arg `Prog.setRegs` + `Prog.FramesOK`). -/
set_option autoImplicit false

namespace IsaWitness.Std.Cycle.Proof.S3V2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

theorem runOK2_self {α : Type} {I E : State → Prop}
    (r : EStateM.Result (Sail.Error exception) State α) :
    RunOK2 I I E r ↔ RunOK I E r := by
  cases r with
  | ok _ _ => rfl
  | error e s =>
    cases e with
    | User eu =>
      unfold RunOK2 RunOK
      by_cases ht : IsExceptionTaken eu = true <;> simp [ht]
    | _ => rfl

theorem runOK_bind {α β : Type} {I E : State → Prop} {x : SailM α} {k : α → SailM β} {s : State}
    (hx : RunOK I E (x s)) (hk : ∀ v t, x s = .ok v t → I t → RunOK I E (k v t)) :
    RunOK I E ((x >>= k) s) := by
  change RunOK I E (EStateM.bind x k s)
  unfold EStateM.bind
  cases h : x s with
  | ok v t => rw [h] at hx; exact hk v t h hx
  | error e t => dsimp only; rw [h] at hx; cases e <;> exact hx

theorem runOK2_bind {α β : Type} {Is Is' Iw E : State → Prop} {x : SailM α} {k : α → SailM β}
    {s : State} (hx : RunOK2 Is Iw E (x s))
    (hk : ∀ v t, x s = .ok v t → Is t → RunOK2 Is' Iw E (k v t)) :
    RunOK2 Is' Iw E ((x >>= k) s) := by
  change RunOK2 Is' Iw E (EStateM.bind x k s)
  unfold EStateM.bind
  cases h : x s with
  | ok v t => rw [h] at hx; exact hk v t h hx
  | error e t => dsimp only; rw [h] at hx; cases e <;> exact hx

private theorem undef_pure {α : Type} (u : Undef α) (hu : u.Safe) (l : ChoiceLabel) (s : State) :
    ∃ v, u.run l s = .ok v s := by
  cases u with
  | bits n => exact ⟨_, rfl⟩
  | bool => exact ⟨_, rfl⟩
  | int => exact ⟨_, rfl⟩
  | nat => exact ⟨_, rfl⟩
  | range lo hi =>
    change lo ≤ hi at hu
    simp only [Undef.run, PreSail.undefined_range_at, hu, ↓reduceIte, bind, EStateM.bind, pure,
      EStateM.pure, PreSail.chooseAt]
    exact ⟨_, rfl⟩
  | real => exact ⟨_, rfl⟩
  | model g => exact hu l s

private theorem runOK2_label {Is Iw E : State → Prop}
    (hI : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags →
      t.events = s.events → Is s → Is t)
    (site : Nat) (s : State) (hs : Is s) :
    RunOK2 Is Iw E ((PreSail.occLabel site : SailM ChoiceLabel) s) :=
  hI s _ rfl rfl rfl rfl hs

private theorem runOK2_skip {Is Iw E : State → Prop}
    (hI : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags →
      t.events = s.events → Is s → Is t) :
    ∀ (sites : List Nat) (s : State), Is s → RunOK2 Is Iw E ((skipSites sites : SailM Unit) s)
  | [], _, hs => hs
  | k :: ks, s, hs =>
    runOK2_bind (runOK2_label hI k s hs) fun _ t _ ht => runOK2_skip hI ks t ht

private theorem runOK2_undef {Is Iw E : State → Prop} {α : Type} (u : Undef α) (hu : u.Safe)
    (l : ChoiceLabel) (s : State) (hs : Is s) : RunOK2 Is Iw E ((u.run l : SailM α) s) := by
  obtain ⟨v, hv⟩ := undef_pure u hu l s
  rw [hv]
  exact hs

theorem prog_safe_of_drawsSafe : ∀ {p : Prog}, p.Calls [] → p.DrawsSafe → p.Safe
  | .done, _, _ => .done
  | .setRegs _ _ _, .setRegs hc, hd => .setRegs (prog_safe_of_drawsSafe hc hd)
  | .bump _ _, .bump hc, hd => .bump (prog_safe_of_drawsSafe hc hd)
  | .skip _ _, .skip hc, hd => .skip (prog_safe_of_drawsSafe hc hd)
  | .peek _ _, .peek hc, hd => .peek fun v => prog_safe_of_drawsSafe (hc v) (hd v)
  | .choose _ _ _, .choose hc, hd =>
    .choose hd.1 fun v => prog_safe_of_drawsSafe (hc v) (hd.2 v)
  | .test _ _ _, .test hct hce, hd =>
    .test (prog_safe_of_drawsSafe hct hd.1) (prog_safe_of_drawsSafe hce hd.2)
  | .call _ _, .call hk _, _ => absurd (hk default) (by simp)
  | .raise _, _, _ => .raise

theorem prog_runOK_sets {I E : State → Prop} {P : (State → Regs → Regs) → Footprint → Prop}
    {cs : List CallKind} {rks : List RaiseKind}
    (hSet : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp → (∀ s, fp.Frames (g s)) →
      ∀ s, I s → I {s with regs := g s s.regs})
    (hLabel : ∀ site s, I s → RunOK I E ((PreSail.occLabel site : SailM ChoiceLabel) s))
    (hSkip : ∀ sites s, I s → RunOK I E ((skipSites sites : SailM Unit) s))
    (hUndef : ∀ {α : Type} (u : Undef α) l s, u.Safe → I s → RunOK I E ((u.run l : SailM α) s))
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → I s → RunOK I E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → I s →
      RunOK I E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hW : ProgSetsSat P p) (hC : p.Calls cs) (hR : p.Raises rks) (hS : p.Safe)
    (hF : p.FramesOK) :
    ∀ s, I s → RunOK I E (p.run s) := by
  induction p with
  | done => intro s hs; exact hs
  | setRegs g fp k ih =>
    intro s hs
    cases hW with | setRegs hfp hk => ?_
    cases hC with | setRegs hck => ?_
    cases hR with | setRegs hrk => ?_
    cases hS with | setRegs hsk => ?_
    cases hF with | setRegs fr hfk => ?_
    exact ih hk hck hrk hsk hfk _ (hSet g fp hfp fr s hs)
  | bump site k ih =>
    intro s hs
    cases hW with | bump hk => ?_
    cases hC with | bump hck => ?_
    cases hR with | bump hrk => ?_
    cases hS with | bump hsk => ?_
    cases hF with | bump hfk => ?_
    exact runOK_bind (hLabel site s hs) (fun _ t _ ht => ih hk hck hrk hsk hfk t ht)
  | skip ks k ih =>
    intro s hs
    cases hW with | skip hk => ?_
    cases hC with | skip hck => ?_
    cases hR with | skip hrk => ?_
    cases hS with | skip hsk => ?_
    cases hF with | skip hfk => ?_
    change RunOK I E ((skipSites (ks s.regs) >>= fun _ => k.run) s)
    exact runOK_bind (hSkip _ s hs) (fun _ t' _ ht' => ih hk hck hrk hsk hfk t' ht')
  | peek f k ih =>
    intro s hs
    cases hW with | peek hk => ?_
    cases hC with | peek hck => ?_
    cases hR with | peek hrk => ?_
    cases hS with | peek hsk => ?_
    cases hF with | peek hfk => ?_
    exact ih (f s.regs) (hk _) (hck _) (hrk _) (hsk _) (hfk _) s hs
  | choose site u k ih =>
    intro s hs
    cases hW with | choose hk => ?_
    cases hC with | choose hck => ?_
    cases hR with | choose hrk => ?_
    cases hS with | choose hu hsk => ?_
    cases hF with | choose hfk => ?_
    exact runOK_bind (hLabel site s hs) fun l t _ ht =>
      runOK_bind (hUndef u l t hu ht) fun v t' _ ht' =>
        ih v (hk v) (hck v) (hrk v) (hsk v) (hfk v) t' ht'
  | test c t e iht ihe =>
    intro s hs
    cases hW with | test hkt hke => ?_
    cases hC with | test hct hce => ?_
    cases hR with | test hrt hre => ?_
    cases hS with | test hst hse => ?_
    cases hF with | test hft hfe => ?_
    change RunOK I E ((if c s then t.run else e.run) s)
    split
    · exact iht hkt hct hrt hst hft s hs
    · exact ihe hke hce hre hse hfe s hs
  | call c k ih =>
    intro s hs
    cases hW with | call hk => ?_
    cases hC with | call hkind hck => ?_
    cases hR with | call hrk => ?_
    cases hS with | call _ hsk => ?_
    cases hF with | call hfk => ?_
    change RunOK I E (((c s).run >>= fun v => (k v).run) s)
    exact runOK_bind (hCall (c s) s (hkind s) hs) fun v t _ ht =>
      ih v (hk v) (hck v) (hrk v) (hsk v) (hfk v) t ht
  | raise e =>
    intro s hs
    cases hR with | raise hrk => ?_
    change RunOK I E (.error (.User (e s)) s : EStateM.Result _ State Unit)
    exact hRaise (e s) s (hrk s) hs

theorem late_runOK_sets {Iw E : State → Prop} {P : (State → Regs → Regs) → Footprint → Prop}
    (hSetW : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp → (∀ s, fp.Frames (g s)) →
      ∀ s, Iw s → Iw {s with regs := g s s.regs})
    (hLabelW : ∀ site s, Iw s → RunOK Iw E ((PreSail.occLabel site : SailM ChoiceLabel) s))
    (hSkipW : ∀ sites s, Iw s → RunOK Iw E ((skipSites sites : SailM Unit) s))
    (hUndefW : ∀ {α : Type} (u : Undef α) l s, u.Safe → Iw s → RunOK Iw E ((u.run l : SailM α) s))
    (p : Prog) (hL : p.Late) (hW : ProgSetsSat P p) (hD : p.DrawsSafe) (hF : p.FramesOK) :
    ∀ s, Iw s → RunOK Iw E (p.run s) :=
  prog_runOK_sets hSetW hLabelW hSkipW hUndefW (fun _ _ hk _ => by simp at hk)
    (fun e s hk hs => runOK_lateRaise e s hk hs) p hW hL.1 hL.2
    (prog_safe_of_drawsSafe hL.1 hD) hF

/-- **Two-mode `Prog` induction with terminal calls, call arguments, census sets, and `FramesOK`**
(D882). -/
theorem prog_runOK_quietTS_args_sets {Is Iw E : State → Prop} {R : List Loc}
    {P : (State → Regs → Regs) → Footprint → Prop} {cs : List CallKind} {rks : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop} {Term : ∀ {α : Type}, Call α → Prop}
    (hSW : ∀ s, Is s → Iw s)
    (hSetS : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp →
      (∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) → (∀ s, fp.Frames (g s)) →
      ∀ s, Is s → Is {s with regs := g s s.regs})
    (hSetW : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp → (∀ s, fp.Frames (g s)) →
      ∀ s, Iw s → Iw {s with regs := g s s.regs})
    (hSameS : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags →
      t.events = s.events → Is s → Is t)
    (hSameW : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags →
      t.events = s.events → Iw s → Iw t)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → Q s c → ¬ Term c →
      RunOK2 Is Iw E ((c.run : SailM α) s))
    (hCallT : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → Q s c → Term c →
      RunOK2 Iw Iw E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → Is s →
      RunOK2 Is Iw E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hQ : p.ViewQuietTS R Term) (hW : ProgSetsSat P p) (hC : p.Calls cs)
    (hR : p.Raises rks) (hCh : p.DrawsSafe) (hF : p.FramesOK) (G : Regs → Prop)
    (hA : p.CallArgs Q G) :
    ∀ s, Is s → G s.regs → RunOK Iw E (p.run s) := by
  have hLabelW : ∀ site s, Iw s → RunOK Iw E ((PreSail.occLabel site : SailM ChoiceLabel) s) :=
    fun site s hs => (runOK2_self _).1 (runOK2_label hSameW site s hs)
  have hSkipW : ∀ sites s, Iw s → RunOK Iw E ((skipSites sites : SailM Unit) s) :=
    fun sites s hs => (runOK2_self _).1 (runOK2_skip hSameW sites s hs)
  have hUndefW : ∀ {α : Type} (u : Undef α) l s, u.Safe → Iw s →
      RunOK Iw E ((u.run l : SailM α) s) :=
    fun u l s hu hs => (runOK2_self _).1 (runOK2_undef u hu l s hs)
  have hSameG : ∀ (G : Regs → Prop) (s t : State), t.regs = s.regs → t.mem = s.mem →
      t.tags = s.tags → t.events = s.events → (Is s ∧ G s.regs) → (Is t ∧ G t.regs) :=
    fun _ s t hr hm ht he h => ⟨hSameS s t hr hm ht he h.1, hr ▸ h.2⟩
  intro s hs hg
  refine (runOK2_self _).1 ?_
  induction p generalizing G s with
  | done => exact hSW s hs
  | setRegs g fp k ih =>
    cases hW with | setRegs hfp hk => ?_
    cases hC with | setRegs hck => ?_
    cases hR with | setRegs hrk => ?_
    cases hF with | setRegs fr hfk => ?_
    have hsk : k.DrawsSafe := hCh
    simp only [Prog.ViewQuietTS] at hQ
    simp only [Prog.CallArgs] at hA
    rcases hQ with ⟨hd, hq⟩ | hl
    · exact ih hq hk hck hrk hsk hfk _ hA _ (hSetS g fp hfp hd fr s hs) ⟨s, hg, rfl⟩
    · exact (runOK2_self _).2 (late_runOK_sets hSetW hLabelW hSkipW hUndefW k hl hk hsk hfk _
        (hSetW g fp hfp fr s (hSW s hs)))
  | bump site k ih =>
    have hq : Prog.ViewQuietTS R Term k := by simpa only [Prog.ViewQuietTS] using hQ
    have ha : Prog.CallArgs Q G k := by simpa only [Prog.CallArgs] using hA
    cases hW with | bump hk => ?_
    cases hC with | bump hck => ?_
    cases hR with | bump hrk => ?_
    cases hF with | bump hfk => ?_
    have hsk : k.DrawsSafe := hCh
    exact runOK2_bind (runOK2_label (Is := fun t => Is t ∧ G t.regs) (hSameG G) site s ⟨hs, hg⟩)
      (fun _ t _ ht => ih hq hk hck hrk hsk hfk G ha t ht.1 ht.2)
  | skip ks' k ih =>
    have hq : Prog.ViewQuietTS R Term k := by simpa only [Prog.ViewQuietTS] using hQ
    have ha : Prog.CallArgs Q G k := by simpa only [Prog.CallArgs] using hA
    cases hW with | skip hk => ?_
    cases hC with | skip hck => ?_
    cases hR with | skip hrk => ?_
    cases hF with | skip hfk => ?_
    have hsk : k.DrawsSafe := hCh
    change RunOK2 Iw Iw E ((skipSites (ks' s.regs) >>= fun _ => k.run) s)
    exact runOK2_bind (runOK2_skip (Is := fun t => Is t ∧ G t.regs) (hSameG G) _ s ⟨hs, hg⟩)
      (fun _ t' _ ht' => ih hq hk hck hrk hsk hfk G ha t' ht'.1 ht'.2)
  | peek f k ih =>
    have hq : ∀ v, Prog.ViewQuietTS R Term (k v) := by simpa only [Prog.ViewQuietTS] using hQ
    have ha : ∀ v, Prog.CallArgs Q (fun r => G r ∧ f r = v) (k v) := by
      simpa only [Prog.CallArgs] using hA
    cases hW with | peek hk => ?_
    cases hC with | peek hck => ?_
    cases hR with | peek hrk => ?_
    cases hF with | peek hfk => ?_
    exact ih (f s.regs) (hq _) (hk _) (hck _) (hrk _) (hCh _) (hfk _) _ (ha _) s hs ⟨hg, rfl⟩
  | choose site u k ih =>
    have hq : ∀ v, Prog.ViewQuietTS R Term (k v) := by simpa only [Prog.ViewQuietTS] using hQ
    have ha : ∀ v, Prog.CallArgs Q G (k v) := by simpa only [Prog.CallArgs] using hA
    cases hW with | choose hk => ?_
    cases hC with | choose hck => ?_
    cases hR with | choose hrk => ?_
    cases hF with | choose hfk => ?_
    obtain ⟨hsite, hsk⟩ := hCh
    exact runOK2_bind (runOK2_label (Is := fun t => Is t ∧ G t.regs) (hSameG G) site s ⟨hs, hg⟩)
      fun l t _ ht => runOK2_bind (runOK2_undef (Is := fun t => Is t ∧ G t.regs) u hsite l t ht)
        fun v t' _ ht' => ih v (hq v) (hk v) (hck v) (hrk v) (hsk v) (hfk v) G (ha v) t' ht'.1 ht'.2
  | test c t e iht ihe =>
    obtain ⟨hqt, hqe⟩ : Prog.ViewQuietTS R Term t ∧ Prog.ViewQuietTS R Term e := by
      simpa only [Prog.ViewQuietTS] using hQ
    obtain ⟨hat, hae⟩ := (by simpa only [Prog.CallArgs] using hA :
      Prog.CallArgs Q (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = true) t ∧
        Prog.CallArgs Q (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = false) e)
    cases hW with | test hkt hke => ?_
    cases hC with | test hct hce => ?_
    cases hR with | test hrt hre => ?_
    cases hF with | test hft hfe => ?_
    obtain ⟨hst, hse⟩ := hCh
    change RunOK2 Iw Iw E ((if c s then t.run else e.run) s)
    split
    · exact iht hqt hkt hct hrt hst hft _ hat s hs ⟨hg, s, rfl, by assumption⟩
    · exact ihe hqe hke hce hre hse hfe _ hae s hs ⟨hg, s, rfl, by simpa using ‹¬c s = true›⟩
  | call c k ih =>
    have hq : ((∀ s, ¬ Term (c s)) ∧ ∀ v, Prog.ViewQuietTS R Term (k v)) ∨
        ((∀ s, Term (c s)) ∧ ∀ v, (k v).Late) := by
      simpa only [Prog.ViewQuietTS] using hQ
    obtain ⟨hargs, ha⟩ : (∀ s, G s.regs → Q s (c s)) ∧
        ∀ v, Prog.CallArgs Q (fun r => ∃ s t, G s.regs ∧ (c s).run s = .ok v t ∧ t.regs = r)
          (k v) := by
      simpa only [Prog.CallArgs] using hA
    cases hW with | call hk => ?_
    cases hC with | call hkind hck => ?_
    cases hR with | call hrk => ?_
    cases hF with | call hfk => ?_
    change RunOK2 Iw Iw E (((c s).run >>= fun v => (k v).run) s)
    rcases hq with ⟨hnt, hq⟩ | ⟨hterm, hlate⟩
    · exact runOK2_bind (hCall (c s) s (hkind s) hs (hargs s hg) (hnt s)) fun v t hrun ht =>
        ih v (hq v) (hk v) (hck v) (hrk v) (hCh v) (hfk v) _ (ha v) t ht ⟨s, t, hg, hrun, rfl⟩
    · exact runOK2_bind (hCallT (c s) s (hkind s) hs (hargs s hg) (hterm s)) fun v t _ ht =>
        (runOK2_self _).2 (late_runOK_sets hSetW hLabelW hSkipW hUndefW (k v) (hlate v) (hk v)
          (hCh v) (hfk v) t ht)
  | raise e =>
    cases hR with | raise hrk => ?_
    change RunOK2 Iw Iw E (.error (.User (e s)) s : EStateM.Result _ State Unit)
    exact hRaise (e s) s (hrk s) hs

/-- `ExecInvW` preserves `FeatureImpl` (it is in `Exception.Iesb.entryReadLocs`). -/
theorem execInvW_featureImpl_eq {W : Footprint} {sX u : IsaWitness.Std.State}
    (hI : ExecInvW W sX u) : u.regs.FeatureImpl = sX.regs.FeatureImpl := by
  have hmem : Loc.field .FeatureImpl ∈ Exception.Iesb.entryReadLocs := by
    unfold Exception.Iesb.entryReadLocs; simp
  have h := congrArg (fun r : Regs => r.FeatureImpl) (hI.1.2 (.field .FeatureImpl) hmem)
  simpa only [Loc.copy] using h.symm

/-- `S3V2F.execInvW_featureAt_eq`: `ExecInvW` preserves every `featureAt`. -/
theorem execInvW_featureAt_eq : S3V2F.execInvW_featureAt_eq := by
  intro W sX u hI f
  simp only [featureAt, execInvW_featureImpl_eq hI]

end IsaWitness.Std.Cycle.Proof.S3V2
end
