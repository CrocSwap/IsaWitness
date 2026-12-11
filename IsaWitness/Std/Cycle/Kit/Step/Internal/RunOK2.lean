/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
public import IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
public import IsaWitness.Std.Cycle.Kit.Receipt.Internal.Transport
public import IsaWitness.Std.Cycle.Outcome
public import IsaWitness.Std.Model.Agree
public import IsaWitness.Std.Arch.Exception.Internal.RestoreCompose
public import IsaWitness.Std.Cycle.Kit.Taken.Internal.TakenInv
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Std.UserView.Fetch.Internal.ArchFactsProof.C2a
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
public import IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

/-!
# S3 (c), program prefix: the relational execution invariant

A form program runs from the pre-execute state `sX`. Up to a raising call, the state `u` it has reached satisfies
`ExecInv sX u`: execution readiness, the execution frame, the kernel-maintained configuration, no IT advance, the same
translation configuration as `sX`, memory related to `sX` by `TakenInv` (which gives `TakenMem`, `takenMem_of_inv`), and agreement with `sX` on everything the
exception entry reads (`Iesb.entryReadLocs`). A raising call at `u` can then report its outcome relative to `sX`
(`receipt_transport_gen`).

The entry-read agreement is not kept by every write (ADDS writes NZCV), so the induction has two modes.
`Prog.ViewQuiet R` says: every register update either avoids `R`, or is followed only by a `Prog.Late` suffix (no
call; raises only SEE, UNDEFINED, UNPREDICTABLE). In the strong mode the invariant is `Is`; after a late write it is
the weak `Iw`. `RunOK2 Is Iw E` is `RunOK` with the strong invariant on normal results and the weak one on error
results that are not taken exceptions.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std

public section

theorem Prog.late_iff {p : Prog} : p.Late ↔ p.Calls [] ∧ p.Raises [.undefined, .see, .unpredictable] := Iff.rfl

namespace Prog.DrawsSafe

theorem done : Prog.done.DrawsSafe := by simp only [Prog.DrawsSafe]
theorem raise {e : State → exception} : (Prog.raise e).DrawsSafe := by simp only [Prog.DrawsSafe]
theorem setRegs_iff {g : State → Regs → Regs} {fp : Footprint} {fr : ∀ s, fp.Frames (g s)} {k : Prog} :
    (Prog.setRegs g fp fr k).DrawsSafe ↔ k.DrawsSafe := by simp only [Prog.DrawsSafe]
theorem bump_iff {site : Nat} {k : Prog} : (Prog.bump site k).DrawsSafe ↔ k.DrawsSafe := by
  simp only [Prog.DrawsSafe]
theorem skip_iff {ks : Regs → List Nat} {k : Prog} : (Prog.skip ks k).DrawsSafe ↔ k.DrawsSafe := by
  simp only [Prog.DrawsSafe]
theorem peek_iff {α : Type} {f : Regs → α} {k : α → Prog} :
    (Prog.peek f k).DrawsSafe ↔ ∀ v, (k v).DrawsSafe := by simp only [Prog.DrawsSafe]
theorem choose_iff {α : Type} {site : Nat} {u : Undef α} {k : α → Prog} :
    (Prog.choose site u k).DrawsSafe ↔ u.Safe ∧ ∀ v, (k v).DrawsSafe := by simp only [Prog.DrawsSafe]
theorem test_iff {c : State → Bool} {t e : Prog} :
    (Prog.test c t e).DrawsSafe ↔ t.DrawsSafe ∧ e.DrawsSafe := by simp only [Prog.DrawsSafe]
theorem call_iff {α : Type} {c : State → Call α} {k : α → Prog} :
    (Prog.call c k).DrawsSafe ↔ ∀ v, (k v).DrawsSafe := by simp only [Prog.DrawsSafe]
theorem choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog} (hu : u.Safe) (hk : ∀ v, (k v).DrawsSafe) :
    (Prog.choose site u k).DrawsSafe := choose_iff.2 ⟨hu, hk⟩

end Prog.DrawsSafe

/-- A program with no calls and safe draws is `Prog.Safe`. -/
theorem Prog.safe_of_drawsSafe : ∀ {p : Prog}, p.Calls [] → p.DrawsSafe → p.Safe
  | .done, _, _ => .done
  | .setRegs _ _ _ _, .setRegs hc, hd => .setRegs (safe_of_drawsSafe hc (DrawsSafe.setRegs_iff.1 hd))
  | .bump _ _, .bump hc, hd => .bump (safe_of_drawsSafe hc (DrawsSafe.bump_iff.1 hd))
  | .skip _ _, .skip hc, hd => .skip (safe_of_drawsSafe hc (DrawsSafe.skip_iff.1 hd))
  | .peek _ _, .peek hc, hd => .peek fun v => safe_of_drawsSafe (hc v) (DrawsSafe.peek_iff.1 hd v)
  | .choose _ _ _, .choose hc, hd =>
    .choose (DrawsSafe.choose_iff.1 hd).1 fun v => safe_of_drawsSafe (hc v) ((DrawsSafe.choose_iff.1 hd).2 v)
  | .test _ _ _, .test hct hce, hd =>
    .test (safe_of_drawsSafe hct (DrawsSafe.test_iff.1 hd).1) (safe_of_drawsSafe hce (DrawsSafe.test_iff.1 hd).2)
  | .call _ _, .call hk _, _ => absurd (hk default) (by simp)
  | .raise _, _, _ => .raise

namespace Prog.ViewQuiet
variable {R : List Loc}

theorem done : Prog.ViewQuiet R .done := trivial
theorem setRegs {g fp fr k} (hd : ∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false)
    (hk : Prog.ViewQuiet R k) : Prog.ViewQuiet R (.setRegs g fp fr k) := by
  simp only [Prog.ViewQuiet]; exact .inl ⟨hd, hk⟩
theorem setRegsLate {g fp fr k} (hk : Prog.Late k) : Prog.ViewQuiet R (.setRegs g fp fr k) := by
  simp only [Prog.ViewQuiet]; exact .inr hk
theorem bump {site k} (hk : Prog.ViewQuiet R k) : Prog.ViewQuiet R (.bump site k) := by
  simp only [Prog.ViewQuiet]; exact hk
theorem skip {ks k} (hk : Prog.ViewQuiet R k) : Prog.ViewQuiet R (.skip ks k) := by
  simp only [Prog.ViewQuiet]; exact hk
theorem peek {α} {f : Regs → α} {k} (hk : ∀ v, Prog.ViewQuiet R (k v)) : Prog.ViewQuiet R (.peek f k) := by
  simp only [Prog.ViewQuiet]; exact hk
theorem choose {α site} {u : Undef α} {k} (hk : ∀ v, Prog.ViewQuiet R (k v)) :
    Prog.ViewQuiet R (.choose site u k) := by
  simp only [Prog.ViewQuiet]; exact hk
theorem test {c t e} (ht : Prog.ViewQuiet R t) (he : Prog.ViewQuiet R e) : Prog.ViewQuiet R (.test c t e) := by
  simp only [Prog.ViewQuiet]; exact ⟨ht, he⟩
theorem call {α} {c : State → Call α} {k} (hk : ∀ v, Prog.ViewQuiet R (k v)) : Prog.ViewQuiet R (.call c k) := by
  simp only [Prog.ViewQuiet]; exact hk
theorem raise {e} : Prog.ViewQuiet R (.raise e) := by
  simp only [Prog.ViewQuiet]

end Prog.ViewQuiet

/-- A program whose writes all avoid `R` is quiet on `R`. -/
theorem Prog.viewQuiet_of_writes {R ws : List Loc} {p : Prog} (hW : p.Writes ws)
    (hd : ∀ r ∈ R, ∀ l ∈ ws, UserView.LocAlg.overlap r l = false) : p.ViewQuiet R := by
  induction hW with
  | done => exact .done
  | setRegs hfp _ ih => exact .setRegs (fun r hr l hl => hd r hr l (hfp l hl)) ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

namespace Prog.CallArgs
variable {Q : ∀ {α : Type}, State → Call α → Prop} {G : Regs → Prop}

theorem done : Prog.CallArgs Q G .done := by simp only [Prog.CallArgs]
theorem setRegs_iff {g fp fr k} : Prog.CallArgs Q G (.setRegs g fp fr k) ↔
    Prog.CallArgs Q (fun r => ∃ s : State, G s.regs ∧ r = g s s.regs) k := by
  simp only [Prog.CallArgs]
theorem setRegs {g fp fr k} (hk : Prog.CallArgs Q (fun r => ∃ s : State, G s.regs ∧ r = g s s.regs) k) :
    Prog.CallArgs Q G (.setRegs g fp fr k) :=
  setRegs_iff.2 hk
theorem bump {site k} (hk : Prog.CallArgs Q G k) : Prog.CallArgs Q G (.bump site k) := by
  simp only [Prog.CallArgs]; exact hk
theorem skip {ks k} (hk : Prog.CallArgs Q G k) : Prog.CallArgs Q G (.skip ks k) := by
  simp only [Prog.CallArgs]; exact hk
theorem peek {α} {f : Regs → α} {k} (hk : ∀ v, Prog.CallArgs Q (fun r => G r ∧ f r = v) (k v)) :
    Prog.CallArgs Q G (.peek f k) := by
  simp only [Prog.CallArgs]; exact hk
theorem choose {α site} {u : Undef α} {k} (hk : ∀ v, Prog.CallArgs Q G (k v)) :
    Prog.CallArgs Q G (.choose site u k) := by
  simp only [Prog.CallArgs]; exact hk
theorem test {c t e} (ht : Prog.CallArgs Q (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = true) t)
    (he : Prog.CallArgs Q (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = false) e) :
    Prog.CallArgs Q G (.test c t e) := by
  simp only [Prog.CallArgs]; exact ⟨ht, he⟩
theorem call_iff {α} {c : State → Call α} {k} : Prog.CallArgs Q G (.call c k) ↔
    (∀ s, G s.regs → Q s (c s)) ∧ ∀ v, Prog.CallArgs Q (fun r => ∃ s t, G s.regs ∧ (c s).run s = .ok v t ∧ t.regs = r) (k v) := by
  simp only [Prog.CallArgs]
theorem call {α} {c : State → Call α} {k} (hq : ∀ s, G s.regs → Q s (c s))
    (hk : ∀ v, Prog.CallArgs Q (fun r => ∃ s t, G s.regs ∧ (c s).run s = .ok v t ∧ t.regs = r) (k v)) : Prog.CallArgs Q G (.call c k) :=
  call_iff.2 ⟨hq, hk⟩
theorem raise {e} : Prog.CallArgs Q G (.raise e) := by simp only [Prog.CallArgs]

end Prog.CallArgs

/-- `CallArgs` is antitone in the guard. -/
theorem Prog.CallArgs.mono {Q : ∀ {α : Type}, State → Call α → Prop} :
    ∀ {p : Prog} {G G' : Regs → Prop}, (∀ r, G' r → G r) → p.CallArgs Q G → p.CallArgs Q G'
  | .done, _, _, _, _ => by simp only [Prog.CallArgs]
  | .setRegs _ _ _ _, _, _, hG, h => by
    simp only [Prog.CallArgs] at h ⊢; exact mono (fun r ⟨s, hs, he⟩ => ⟨s, hG _ hs, he⟩) h
  | .bump _ _, _, _, hG, h => by simp only [Prog.CallArgs] at h ⊢; exact mono hG h
  | .skip _ _, _, _, hG, h => by simp only [Prog.CallArgs] at h ⊢; exact mono hG h
  | .peek _ _, _, _, hG, h => by
    simp only [Prog.CallArgs] at h ⊢; exact fun v => mono (fun r hr => ⟨hG r hr.1, hr.2⟩) (h v)
  | .choose _ _ _, _, _, hG, h => by simp only [Prog.CallArgs] at h ⊢; exact fun v => mono hG (h v)
  | .test _ _ _, _, _, hG, h => by
    simp only [Prog.CallArgs] at h ⊢
    exact ⟨mono (fun r hr => ⟨hG r hr.1, hr.2⟩) h.1, mono (fun r hr => ⟨hG r hr.1, hr.2⟩) h.2⟩
  | .call _ _, _, _, hG, h => by
    simp only [Prog.CallArgs] at h ⊢
    exact ⟨fun s hs => h.1 s (hG _ hs),
      fun v => mono (fun r ⟨s, t, hs, hr, he⟩ => ⟨s, t, hG _ hs, hr, he⟩) (h.2 v)⟩
  | .raise _, _, _, _, _ => by simp only [Prog.CallArgs]

/-- The call rule with the continuation guard forgotten (the earlier shape). -/
theorem Prog.CallArgs.call_true {Q : ∀ {α : Type}, State → Call α → Prop} {G : Regs → Prop} {α : Type}
    {c : State → Call α} {k : α → Prog} (hq : ∀ s, G s.regs → Q s (c s))
    (hk : ∀ v, Prog.CallArgs Q (fun _ => True) (k v)) : Prog.CallArgs Q G (.call c k) :=
  Prog.CallArgs.call hq fun v => Prog.CallArgs.mono (fun _ _ => trivial) (hk v)

/-- The `setRegs` rule with the continuation guard forgotten (the earlier shape). -/
theorem Prog.CallArgs.setRegs_true {Q : ∀ {α : Type}, State → Call α → Prop} {G : Regs → Prop}
    {g : State → Regs → Regs} {fp : Footprint} {fr : ∀ s, fp.Frames (g s)} {k : Prog}
    (hk : Prog.CallArgs Q (fun _ => True) k) : Prog.CallArgs Q G (.setRegs g fp fr k) :=
  Prog.CallArgs.setRegs (Prog.CallArgs.mono (fun _ _ => trivial) hk)

/-- With the trivial condition every program satisfies `CallArgs`. -/
theorem Prog.callArgs_true (G : Regs → Prop) :
    ∀ p : Prog, p.CallArgs (fun _ _ => True) G := by
  intro p
  induction p generalizing G with
  | done => exact .done
  | setRegs _ _ _ _ ih => exact Prog.CallArgs.setRegs (ih _)
  | bump _ _ ih => exact .bump (ih _)
  | skip _ _ ih => exact .skip (ih _)
  | peek _ _ ih => exact .peek fun v => ih v _
  | choose _ _ _ ih => exact .choose fun v => ih v _
  | test _ _ _ iht ihe => exact .test (iht _) (ihe _)
  | call _ _ ih => exact Prog.CallArgs.call (fun _ _ => trivial) fun v => ih v _
  | raise _ => exact .raise

end

end IsaWitness.Std

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## Two-invariant results -/

theorem runOK2_ok {α : Type} {Is Iw E : State → Prop} (v : α) (t : State) :
    RunOK2 Is Iw E (.ok v t : EStateM.Result (Sail.Error exception) State α) ↔ Is t := Iff.rfl

theorem runOK2_user {α : Type} {Is Iw E : State → Prop} (e : exception) (t : State) :
    RunOK2 Is Iw E (.error (.User e) t : EStateM.Result (Sail.Error exception) State α) ↔
      AllowedExc e ∧ (if IsExceptionTaken e then E t else Iw t) := Iff.rfl

theorem runOK2_self {α : Type} {I E : State → Prop} (r : EStateM.Result (Sail.Error exception) State α) :
    RunOK2 I I E r ↔ RunOK I E r := by
  rcases r with ⟨_, _⟩ | ⟨e, _⟩
  · exact Iff.rfl
  · cases e <;> exact Iff.rfl

theorem runOK2_of_runOK {α : Type} {Is Iw E : State → Prop} (hSW : ∀ s, Is s → Iw s)
    {r : EStateM.Result (Sail.Error exception) State α} (h : RunOK Is E r) : RunOK2 Is Iw E r := by
  rcases r with ⟨_, _⟩ | ⟨e, t⟩
  · exact h
  · cases e with
    | User e =>
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      split at h2
      · rw [if_pos ‹_›]; exact h2
      · rw [if_neg ‹_›]; exact hSW t h2
    | _ => exact h

private theorem runOK2_bind {α β : Type} {Is Is' Iw E : State → Prop} {x : SailM α} {k : α → SailM β} {s : State}
    (hx : RunOK2 Is Iw E (x s)) (hk : ∀ v t, x s = .ok v t → Is t → RunOK2 Is' Iw E (k v t)) :
    RunOK2 Is' Iw E ((x >>= k) s) := by
  simp only [bind, EStateM.bind]
  rcases h : x s with ⟨v, t⟩ | ⟨e, t⟩
  · rw [h] at hx; exact hk v t h hx
  · rw [h] at hx
    cases e <;> exact hx

/-- The untaken raises a late suffix may use keep any invariant. -/
theorem runOK_lateRaise {I E : State → Prop} (e : exception) (s : State)
    (hk : RaiseKind.of e ∈ [RaiseKind.undefined, .see, .unpredictable]) (hs : I s) :
    RunOK I E (.error (.User e) s : EStateM.Result _ State Unit) := by
  cases e <;> simp [RaiseKind.of] at hk <;>
    exact ⟨by simp [AllowedExc, IsSEE, IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken],
      by simp only [IsExceptionTaken, ite_false, Bool.false_eq_true]; exact hs⟩

/-- **Late suffix.** A late suffix keeps the weak invariant. -/
theorem late_runOK {Iw E : State → Prop} {ws : List Loc}
    (hSetW : ∀ (g : State → Regs → Regs) (fp : Footprint), (∀ l ∈ fp, l ∈ ws) → (∀ s, fp.Frames (g s)) →
      ∀ s, Iw s → Iw {s with regs := g s s.regs})
    (hLabelW : ∀ site s, Iw s → RunOK Iw E ((PreSail.occLabel site : SailM ChoiceLabel) s))
    (hSkipW : ∀ sites s, Iw s → RunOK Iw E ((skipSites sites : SailM Unit) s))
    (hUndefW : ∀ {α : Type} (u : Undef α) l s, u.Safe → Iw s → RunOK Iw E ((u.run l : SailM α) s))
    (p : Prog) (hL : p.Late) (hW : p.Writes ws) (hD : p.DrawsSafe) : ∀ s, Iw s → RunOK Iw E (p.run s) :=
  prog_runOK hSetW hLabelW hSkipW hUndefW (fun _ _ hk _ => by simp at hk)
    (fun e s hk hs => runOK_lateRaise e s hk hs) p hW hL.1 hL.2 (Prog.safe_of_drawsSafe hL.1 hD)

/-- **The two-mode induction.** From a strong state, a quiet program ends in an allowed result: normal results and
untaken errors in the weak invariant, taken exceptions in `E`. Strong-mode steps: updates avoiding `R` (`hSetS`),
draws, calls and raises; weak-mode steps: any update in `ws` and draws. -/
theorem prog_runOK_quiet {Is Iw E : State → Prop} {R ws : List Loc} {cs : List CallKind} {rks : List RaiseKind}
    (hSW : ∀ s, Is s → Iw s)
    (hSetS : ∀ (g : State → Regs → Regs) (fp : Footprint), (∀ l ∈ fp, l ∈ ws) →
      (∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) → (∀ s, fp.Frames (g s)) →
      ∀ s, Is s → Is {s with regs := g s s.regs})
    (hSetW : ∀ (g : State → Regs → Regs) (fp : Footprint), (∀ l ∈ fp, l ∈ ws) → (∀ s, fp.Frames (g s)) →
      ∀ s, Iw s → Iw {s with regs := g s s.regs})
    (hLabelS : ∀ site s, Is s → RunOK2 Is Iw E ((PreSail.occLabel site : SailM ChoiceLabel) s))
    (hSkipS : ∀ sites s, Is s → RunOK2 Is Iw E ((skipSites sites : SailM Unit) s))
    (hUndefS : ∀ {α : Type} (u : Undef α) l s, u.Safe → Is s →
      RunOK2 Is Iw E ((u.run l : SailM α) s))
    (hLabelW : ∀ site s, Iw s → RunOK Iw E ((PreSail.occLabel site : SailM ChoiceLabel) s))
    (hSkipW : ∀ sites s, Iw s → RunOK Iw E ((skipSites sites : SailM Unit) s))
    (hUndefW : ∀ {α : Type} (u : Undef α) l s, u.Safe → Iw s → RunOK Iw E ((u.run l : SailM α) s))
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → RunOK2 Is Iw E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → Is s →
      RunOK2 Is Iw E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hQ : p.ViewQuiet R) (hW : p.Writes ws) (hC : p.Calls cs) (hR : p.Raises rks)
    (hCh : p.DrawsSafe) : ∀ s, Is s → RunOK Iw E (p.run s) := by
  intro s hs
  refine (runOK2_self _).1 ?_
  revert s
  induction p with
  | done => intro s hs; exact hSW s hs
  | setRegs g fp fr k ih =>
    intro s hs
    cases hW with | setRegs hfp hk => ?_
    cases hC with | setRegs hck => ?_
    cases hR with | setRegs hrk => ?_
    have hsk := Prog.DrawsSafe.setRegs_iff.1 hCh
    simp only [Prog.ViewQuiet] at hQ
    rcases hQ with ⟨hd, hq⟩ | hl
    · exact ih hq hk hck hrk hsk _ (hSetS g fp hfp hd fr s hs)
    · exact (runOK2_self _).2 (late_runOK hSetW hLabelW hSkipW hUndefW k hl hk hsk _ (hSetW g fp hfp fr s (hSW s hs)))
  | bump site k ih =>
    intro s hs
    have hq : Prog.ViewQuiet R k := by simpa only [Prog.ViewQuiet] using hQ
    cases hW with | bump hk => ?_
    cases hC with | bump hck => ?_
    cases hR with | bump hrk => ?_
    have hsk := Prog.DrawsSafe.bump_iff.1 hCh
    exact runOK2_bind (hLabelS site s hs) (fun _ t _ ht => ih hq hk hck hrk hsk t ht)
  | skip ks' k ih =>
    intro s hs
    have hq : Prog.ViewQuiet R k := by simpa only [Prog.ViewQuiet] using hQ
    cases hW with | skip hk => ?_
    cases hC with | skip hck => ?_
    cases hR with | skip hrk => ?_
    have hsk := Prog.DrawsSafe.skip_iff.1 hCh
    change RunOK2 Iw Iw E ((skipSites (ks' s.regs) >>= fun _ => k.run) s)
    exact runOK2_bind (hSkipS _ s hs) (fun _ t' _ ht' => ih hq hk hck hrk hsk t' ht')
  | peek f k ih =>
    intro s hs
    have hq : ∀ v, Prog.ViewQuiet R (k v) := by simpa only [Prog.ViewQuiet] using hQ
    cases hW with | peek hk => ?_
    cases hC with | peek hck => ?_
    cases hR with | peek hrk => ?_
    have hsk := Prog.DrawsSafe.peek_iff.1 hCh
    exact ih (f s.regs) (hq _) (hk _) (hck _) (hrk _) (hsk _) s hs
  | choose site u k ih =>
    intro s hs
    have hq : ∀ v, Prog.ViewQuiet R (k v) := by simpa only [Prog.ViewQuiet] using hQ
    cases hW with | choose hk => ?_
    cases hC with | choose hck => ?_
    cases hR with | choose hrk => ?_
    obtain ⟨hsite, hsk⟩ := Prog.DrawsSafe.choose_iff.1 hCh
    exact runOK2_bind (hLabelS site s hs) fun l t _ ht =>
      runOK2_bind (hUndefS u l t hsite ht) fun v t' _ ht' => ih v (hq v) (hk v) (hck v) (hrk v) (hsk v) t' ht'
  | test c t e iht ihe =>
    intro s hs
    obtain ⟨hqt, hqe⟩ : Prog.ViewQuiet R t ∧ Prog.ViewQuiet R e := by simpa only [Prog.ViewQuiet] using hQ
    cases hW with | test hkt hke => ?_
    cases hC with | test hct hce => ?_
    cases hR with | test hrt hre => ?_
    obtain ⟨hst, hse⟩ := Prog.DrawsSafe.test_iff.1 hCh
    change RunOK2 Iw Iw E ((if c s then t.run else e.run) s)
    split
    · exact iht hqt hkt hct hrt hst s hs
    · exact ihe hqe hke hce hre hse s hs
  | call c k ih =>
    intro s hs
    have hq : ∀ v, Prog.ViewQuiet R (k v) := by simpa only [Prog.ViewQuiet] using hQ
    cases hW with | call hk => ?_
    cases hC with | call hkind hck => ?_
    cases hR with | call hrk => ?_
    have hsk := Prog.DrawsSafe.call_iff.1 hCh
    change RunOK2 Iw Iw E (((c s).run >>= fun v => (k v).run) s)
    exact runOK2_bind (hCall (c s) s (hkind s) hs) fun v t _ ht => ih v (hq v) (hk v) (hck v) (hrk v) (hsk v) t ht
  | raise e =>
    intro s hs
    cases hR with | raise hrk => ?_
    change RunOK2 Iw Iw E (EStateM.Result.error (Sail.Error.User (e s)) s : EStateM.Result _ State Unit)
    exact hRaise (e s) s (hrk s) hs

/-! ## The invariant -/

theorem execW_iff {sX u : State} : ExecW sX u ↔
    CycleExecReady u ∧ ExecFrame u.regs ∧ KernelMaintainedCfg u.regs ∧ Register.ShouldAdvanceIT.get u.regs = false ∧
      (∀ va, Translate.cfgAt u va = Translate.cfgAt sX va) ∧ Cycle.TakenInv sX u := Iff.rfl

theorem execInv_iff {sX u : State} :
    ExecInv sX u ↔ ExecW sX u ∧ Agree Exception.Iesb.entryReadLocs sX.regs u.regs := Iff.rfl

theorem execW_of_execInv {sX u : State} (h : ExecInv sX u) : ExecW sX u := h.1

theorem kmc_of_agree {r r' : Regs} (h : Agree kmcLocs r r') (k : KernelMaintainedCfg r) : KernelMaintainedCfg r' := by
  have e32 : ∀ key, Loc.bBitVec_32 key ∈ kmcLocs → r'.bank_BitVec_32 key = r.bank_BitVec_32 key :=
    fun key hm => (agree_b32 h key hm).symm
  have e64 : ∀ key, Loc.bBitVec_64 key ∈ kmcLocs → r'.bank_BitVec_64 key = r.bank_BitVec_64 key :=
    fun key hm => (agree_b64 h key hm).symm
  have eb : r'.bank_Bool .SPESampleInFlight = r.bank_Bool .SPESampleInFlight :=
    (agree_bBool h _ (by simp [kmcLocs])).symm
  have hf : r'.FeatureImpl = r.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl) (h (.field .FeatureImpl) (by simp [kmcLocs]))
    simpa [Loc.copy] using this.symm
  have a1 := e32 ._EDSCR (by simp [kmcLocs])
  have a2 := e32 .EDESR (by simp [kmcLocs])
  have a3 := e32 ._EDECCR (by simp [kmcLocs])
  have a4 := e32 .EDECR (by simp [kmcLocs])
  have b1 := e64 .OSECCR_EL1 (by simp [kmcLocs])
  have b2 := e64 .MDSCR_EL1 (by simp [kmcLocs])
  have b3 := e64 .PMBLIMITR_EL1 (by simp [kmcLocs])
  have b4 := e64 .PMSCR_EL1 (by simp [kmcLocs])
  have b5 := e64 .PMSCR_EL2 (by simp [kmcLocs])
  have b6 := e64 .BRBCR_EL1 (by simp [kmcLocs])
  have b7 := e64 .BRBCR_EL2 (by simp [kmcLocs])
  obtain ⟨atoms, edscr, mair, e0pd1⟩ := k
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    have h0 := atoms a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simpa only [Atom.holds, a1, a2, a3, a4, b1, b2, b3, b4, b5, b6, b7, eb] using h0
  · simpa only [Atom.holds, a1] using edscr
  · have m1 : Register.MAIR_EL1.get r' = Register.MAIR_EL1.get r := e64 .MAIR_EL1 (by simp [kmcLocs])
    have m2 : Register.MAIR_EL2.get r' = Register.MAIR_EL2.get r := e64 .MAIR_EL2 (by simp [kmcLocs])
    have m3 : Register.MAIR_EL3.get r' = Register.MAIR_EL3.get r := e64 .MAIR_EL3 (by simp [kmcLocs])
    have hfa : ∀ f, featureAt r' f = featureAt r f := fun f => by simp only [featureAt, hf]
    unfold MairEncodingsWellFormed MairByteOk at mair ⊢
    simpa only [m1, m2, m3, hfa] using mair
  · exact EL0E0pd1.congr hf (e64 .SCR_EL3 (by simp [kmcLocs])) (e64 .HCR_EL2 (by simp [kmcLocs]))
      (e64 .TCR_EL1 (by simp [kmcLocs])) (e64 .TCR_EL2 (by simp [kmcLocs])) (e32 .SCR (by simp [kmcLocs])) e0pd1

theorem s3DataLocs_kmc_disjoint : ∀ k ∈ kmcLocs, ∀ l ∈ s3DataLocs, UserView.LocAlg.overlap k l = false := by
  rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel

theorem s3DataLocs_translation_disjoint :
    ∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ s3DataLocs, UserView.LocAlg.overlap k l = false := by
  rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel

theorem s3DataLocs_it_disjoint : ∀ l ∈ s3DataLocs, UserView.LocAlg.overlap (.field .ShouldAdvanceIT) l = false := by
  rw [s3DataLocs_eq, censusDataLocs_eq]; decide +kernel

private theorem agree_of_disjoint {ls fp : List Loc} {g : Regs → Regs} (fr : Footprint.Frames fp g)
    (hd : ∀ k ∈ ls, ∀ l ∈ fp, UserView.LocAlg.overlap k l = false) (r : Regs) : Agree ls r (g r) :=
  fun k hk => UserView.LocAlg.agreeAt_symm (UserView.LocAlg.frames_unchanged fr (hd k hk) r)

/-- **H-set, weak.** A data update keeps the weak invariant. -/
theorem execW_set {sX : State} (g : State → Regs → Regs) (fp : Footprint) (hfp : ∀ l ∈ fp, l ∈ s3DataLocs)
    (fr : ∀ s, fp.Frames (g s)) (s : State) (h : ExecW sX s) : ExecW sX {s with regs := g s s.regs} := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have dis : ∀ {ls : List Loc}, (∀ k ∈ ls, ∀ l ∈ s3DataLocs, UserView.LocAlg.overlap k l = false) →
      Agree ls s.regs (g s s.regs) := fun hd => agree_of_disjoint (fr s) (fun k hk l hl => hd k hk l (hfp l hl)) s.regs
  refine ⟨cycleExecReady_frames_disjoint fp (g s) (fr s) s (fun k hk l hl => s3DataLocs_disjoint k hk l (hfp l hl)) h1,
    execFrame_s3Data fp (g s) (fr s) hfp s.regs h2, kmc_of_agree (dis s3DataLocs_kmc_disjoint) h3, ?_, ?_, Cycle.takenInv_congr (e := s) rfl rfl h6⟩
  · have a := dis (ls := [.field .ShouldAdvanceIT]) (by simpa using s3DataLocs_it_disjoint)
    have := congrArg (fun q : Regs => q.ShouldAdvanceIT) (a _ (List.mem_singleton_self _))
    simp only [Loc.copy] at this
    rw [show Register.ShouldAdvanceIT.get (g s s.regs) = Register.ShouldAdvanceIT.get s.regs from this.symm]
    exact h4
  · intro va
    rw [← h5 va]
    exact ArchFacts.cfgAtControlLocal s _ va (dis s3DataLocs_translation_disjoint)

/-- **H-set, strong.** A data update that avoids the entry reads keeps the invariant. -/
theorem execInv_set {sX : State} (g : State → Regs → Regs) (fp : Footprint) (hfp : ∀ l ∈ fp, l ∈ s3DataLocs)
    (hd : ∀ r ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false)
    (fr : ∀ s, fp.Frames (g s)) (s : State) (h : ExecInv sX s) : ExecInv sX {s with regs := g s s.regs} :=
  ⟨execW_set g fp hfp fr s h.1, fun k hk =>
    UserView.LocAlg.agreeAt_trans (h.2 k hk) (agree_of_disjoint (fr s) hd s.regs k hk)⟩

/-- Both invariants depend only on the registers, memory and tags. -/
theorem execW_same {sX s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags)
    (h : ExecW sX s) : ExecW sX t := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨IsaWitness.Std.UserView.Decode.cycleExecReady_sameRegs hr h1, hr ▸ h2, hr ▸ h3, hr ▸ h4,
    fun va => (Translate.Proof.cfgAt_regs_only s t va hr).trans (h5 va), ?_⟩
  exact Cycle.takenInv_congr hm ht h6

theorem execInv_same {sX s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags)
    (h : ExecInv sX s) : ExecInv sX t :=
  ⟨execW_same hr hm ht h.1, hr ▸ h.2⟩

/-- The invariant holds at the start. -/
theorem execInv_start (sX : State) (h1 : CycleExecReady sX) (h2 : ExecFrame sX.regs)
    (h3 : KernelMaintainedCfg sX.regs) (h4 : Register.ShouldAdvanceIT.get sX.regs = false) : ExecInv sX sX :=
  ⟨⟨h1, h2, h3, h4, fun _ => rfl, Cycle.takenInv_refl sX⟩, fun l _ => by simpa [Footprint.restore] using Exception.restore_self [l] sX.regs⟩

/-! ## The write footprint -/

private theorem disj_of_mem {B : List Loc} (hB : B.Pairwise Exception.Disj) :
    ∀ {x y : Loc}, x ∈ B → y ∈ B → x ≠ y → Exception.Disj x y := by
  induction B with
  | nil => intro _ _ hx; cases hx
  | cons z B ih =>
    intro x y hx hy hne
    obtain ⟨hz, hB'⟩ := List.pairwise_cons.mp hB
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · exact absurd rfl hne
    · exact hz y hy'
    · exact ⟨(hz x hx').2, (hz x hx').1⟩
    · exact ih hB' hx' hy' hne

/-- Restoring a location that occurs again later in the footprint is redundant (the later copy comes from the same
source, and the copies in between commute with it). -/
private theorem restore_cons_dup {x : Loc} : ∀ {A : List Loc}, x ∈ A →
    (∀ y ∈ A, y ≠ x → UserView.LocAlg.overlap x y = false) →
    ∀ a b : Regs, Footprint.restore (x :: A) a b = Footprint.restore A a b
  | [], hx, _, _, _ => by cases hx
  | y :: A, hx, hd, a, b => by
    simp only [Exception.restore_cons]
    by_cases hxy : y = x
    · subst hxy; rw [UserView.LocAlg.copy_dst]
    · rw [← UserView.LocAlg.copy_comm x y (hd y List.mem_cons_self hxy) a a b]
      have hx' : x ∈ A := by
        rcases List.mem_cons.mp hx with h | h
        · exact absurd h.symm hxy
        · exact h
      have ih := restore_cons_dup (A := A) hx' (fun y' hy' hne => hd y' (List.mem_cons_of_mem _ hy') hne) a (y.copy a b)
      rw [Exception.restore_cons] at ih
      exact ih

/-- `Exception.restore_mono` without the duplicate-free premise on the smaller footprint. -/
theorem restore_mono_dup (A : List Loc) : ∀ (B : List Loc), A ⊆ B → B.Pairwise Exception.Disj →
    ∀ (a b : Regs), Footprint.restore A a b = a → Footprint.restore B a b = a := by
  induction A with
  | nil => intro B _ _ a b h; simp [Footprint.restore] at h; subst h; exact Exception.restore_self B b
  | cons x A ih =>
    intro B hAB hB a b h
    have hx : x ∈ B := hAB List.mem_cons_self
    by_cases hxA : x ∈ A
    · rw [restore_cons_dup hxA (fun y hy hne =>
        (disj_of_mem hB (hAB (List.mem_cons_of_mem _ hy)) hx hne).2) a b] at h
      exact ih B (fun z hz => hAB (List.mem_cons_of_mem _ hz)) hB a b h
    · have hp := List.perm_cons_erase hx
      rw [Exception.restore_perm hp hB, Exception.restore_cons]
      rw [Exception.restore_cons] at h
      refine ih (B.erase x) ?_ ?_ a _ h
      · intro y hy
        have hyx : y ≠ x := fun e => hxA (e ▸ hy)
        exact (List.mem_erase_of_ne hyx).mpr (hAB (List.mem_cons_of_mem _ hy))
      · exact ((hp.pairwise_iff fun h => ⟨h.2, h.1⟩).mp hB).tail

theorem execInvW_iff {W : Footprint} {sX u : State} :
    ExecInvW W sX u ↔ ExecInv sX u ∧ W.restore sX.regs u.regs = sX.regs := Iff.rfl

/-- **H-set with the footprint.** A data update inside `W` avoiding the entry reads keeps `ExecInvW`. -/
theorem execInvW_set {sX : State} (W : Footprint) (hWd : W.Pairwise Exception.Disj) (g : State → Regs → Regs)
    (fp : Footprint) (hfpW : ∀ l ∈ fp, l ∈ W) (hfp : ∀ l ∈ fp, l ∈ s3DataLocs)
    (hd : ∀ r ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false)
    (fr : ∀ s, fp.Frames (g s)) (s : State) (h : ExecInvW W sX s) : ExecInvW W sX {s with regs := g s s.regs} :=
  ⟨execInv_set g fp hfp hd fr s h.1,
    Exception.restore_trans hWd _ _ _ h.2 (restore_mono_dup fp W hfpW hWd s.regs (g s s.regs) (fr s s.regs))⟩

theorem execInvW_same {W : Footprint} {sX s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem)
    (ht : t.tags = s.tags) (h : ExecInvW W sX s) : ExecInvW W sX t :=
  ⟨execInv_same hr hm ht h.1, by rw [hr]; exact h.2⟩

theorem execInvW_start (W : Footprint) (sX : State) (h1 : CycleExecReady sX) (h2 : ExecFrame sX.regs)
    (h3 : KernelMaintainedCfg sX.regs) (h4 : Register.ShouldAdvanceIT.get sX.regs = false) : ExecInvW W sX sX :=
  ⟨execInv_start sX h1 h2 h3 h4, Exception.restore_self W sX.regs⟩

/-! ## Draw steps -/

private theorem runOK2_label {Is Iw E : State → Prop}
    (hI : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Is s → Is t) (site : Nat) (s : State)
    (hs : Is s) : RunOK2 Is Iw E ((PreSail.occLabel site : SailM ChoiceLabel) s) :=
  hI s _ rfl rfl rfl hs

private theorem runOK2_skip {Is Iw E : State → Prop}
    (hI : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Is s → Is t) :
    ∀ (sites : List Nat) (s : State), Is s → RunOK2 Is Iw E ((skipSites sites : SailM Unit) s)
  | [], _, hs => hs
  | k :: ks, s, hs => runOK2_bind (runOK2_label hI k s hs) fun _ t _ ht => runOK2_skip hI ks t ht

private theorem runOK2_undef {Is Iw E : State → Prop} {α : Type} (u : Undef α) (hu : u.Safe) (l : ChoiceLabel)
    (s : State) (hs : Is s) : RunOK2 Is Iw E ((u.run l : SailM α) s) := by
  obtain ⟨v, hv⟩ := undef_pure u hu l s
  rw [hv]
  exact hs

/-! ## The guarded induction -/

/-- **The two-mode induction with call arguments.** As `prog_runOK_quiet`, with the draw steps given by state
preservation and safe draws, and each call's obligation assuming the path's call-argument condition `Q`. -/
theorem prog_runOK_quiet_args {Is Iw E : State → Prop} {R ws : List Loc} {cs : List CallKind} {rks : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop}
    (hSW : ∀ s, Is s → Iw s)
    (hSetS : ∀ (g : State → Regs → Regs) (fp : Footprint), (∀ l ∈ fp, l ∈ ws) →
      (∀ r ∈ R, ∀ l ∈ fp, UserView.LocAlg.overlap r l = false) → (∀ s, fp.Frames (g s)) →
      ∀ s, Is s → Is {s with regs := g s s.regs})
    (hSetW : ∀ (g : State → Regs → Regs) (fp : Footprint), (∀ l ∈ fp, l ∈ ws) → (∀ s, fp.Frames (g s)) →
      ∀ s, Iw s → Iw {s with regs := g s s.regs})
    (hSameS : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Is s → Is t)
    (hSameW : ∀ s t : State, t.regs = s.regs → t.mem = s.mem → t.tags = s.tags → Iw s → Iw t)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → Is s → Q s c → RunOK2 Is Iw E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → Is s →
      RunOK2 Is Iw E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hQ : p.ViewQuiet R) (hW : p.Writes ws) (hC : p.Calls cs) (hR : p.Raises rks)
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
    simp only [Prog.ViewQuiet] at hQ
    simp only [Prog.CallArgs] at hA
    rcases hQ with ⟨hd, hq⟩ | hl
    · exact ih hq hk hck hrk hsk _ hA _ (hSetS g fp hfp hd fr s hs) ⟨s, hg, rfl⟩
    · exact (runOK2_self _).2 (late_runOK hSetW hLabelW hSkipW hUndefW k hl hk hsk _ (hSetW g fp hfp fr s (hSW s hs)))
  | bump site k ih =>
    have hq : Prog.ViewQuiet R k := by simpa only [Prog.ViewQuiet] using hQ
    have ha : Prog.CallArgs Q G k := by simpa only [Prog.CallArgs] using hA
    cases hW with | bump hk => ?_
    cases hC with | bump hck => ?_
    cases hR with | bump hrk => ?_
    have hsk := Prog.DrawsSafe.bump_iff.1 hCh
    exact runOK2_bind (runOK2_label (Is := fun t => Is t ∧ G t.regs) (hSameG G) site s ⟨hs, hg⟩)
      (fun _ t _ ht => ih hq hk hck hrk hsk G ha t ht.1 ht.2)
  | skip ks' k ih =>
    have hq : Prog.ViewQuiet R k := by simpa only [Prog.ViewQuiet] using hQ
    have ha : Prog.CallArgs Q G k := by simpa only [Prog.CallArgs] using hA
    cases hW with | skip hk => ?_
    cases hC with | skip hck => ?_
    cases hR with | skip hrk => ?_
    have hsk := Prog.DrawsSafe.skip_iff.1 hCh
    change RunOK2 Iw Iw E ((skipSites (ks' s.regs) >>= fun _ => k.run) s)
    exact runOK2_bind (runOK2_skip (Is := fun t => Is t ∧ G t.regs) (hSameG G) _ s ⟨hs, hg⟩)
      (fun _ t' _ ht' => ih hq hk hck hrk hsk G ha t' ht'.1 ht'.2)
  | peek f k ih =>
    have hq : ∀ v, Prog.ViewQuiet R (k v) := by simpa only [Prog.ViewQuiet] using hQ
    have ha : ∀ v, Prog.CallArgs Q (fun r => G r ∧ f r = v) (k v) := by simpa only [Prog.CallArgs] using hA
    cases hW with | peek hk => ?_
    cases hC with | peek hck => ?_
    cases hR with | peek hrk => ?_
    have hsk := Prog.DrawsSafe.peek_iff.1 hCh
    exact ih (f s.regs) (hq _) (hk _) (hck _) (hrk _) (hsk _) _ (ha _) s hs ⟨hg, rfl⟩
  | choose site u k ih =>
    have hq : ∀ v, Prog.ViewQuiet R (k v) := by simpa only [Prog.ViewQuiet] using hQ
    have ha : ∀ v, Prog.CallArgs Q G (k v) := by simpa only [Prog.CallArgs] using hA
    cases hW with | choose hk => ?_
    cases hC with | choose hck => ?_
    cases hR with | choose hrk => ?_
    obtain ⟨hsite, hsk⟩ := Prog.DrawsSafe.choose_iff.1 hCh
    exact runOK2_bind (runOK2_label (Is := fun t => Is t ∧ G t.regs) (hSameG G) site s ⟨hs, hg⟩) fun l t _ ht =>
      runOK2_bind (runOK2_undef (Is := fun t => Is t ∧ G t.regs) u hsite l t ht)
        fun v t' _ ht' => ih v (hq v) (hk v) (hck v) (hrk v) (hsk v) G (ha v) t' ht'.1 ht'.2
  | test c t e iht ihe =>
    obtain ⟨hqt, hqe⟩ : Prog.ViewQuiet R t ∧ Prog.ViewQuiet R e := by simpa only [Prog.ViewQuiet] using hQ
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
    have hq : ∀ v, Prog.ViewQuiet R (k v) := by simpa only [Prog.ViewQuiet] using hQ
    obtain ⟨hargs, ha⟩ := Prog.CallArgs.call_iff.1 hA
    cases hW with | call hk => ?_
    cases hC with | call hkind hck => ?_
    cases hR with | call hrk => ?_
    have hsk := Prog.DrawsSafe.call_iff.1 hCh
    change RunOK2 Iw Iw E (((c s).run >>= fun v => (k v).run) s)
    exact runOK2_bind (hCall (c s) s (hkind s) hs (hargs s hg)) fun v t hrun ht =>
      ih v (hq v) (hk v) (hck v) (hrk v) (hsk v) _ (ha v) t ht ⟨s, t, hg, hrun, rfl⟩
  | raise e =>
    cases hR with | raise hrk => ?_
    change RunOK2 Iw Iw E (EStateM.Result.error (Sail.Error.User (e s)) s : EStateM.Result _ State Unit)
    exact hRaise (e s) s (hrk s) hs

/-! ## The program-prefix lemma -/

/-- **Program prefix (A).** A form program whose updates are data updates (`ws ⊆ s3DataLocs`), quiet on the entry
reads, run from a state satisfying `ExecInv sX`, ends in an allowed result: normal ends and untaken errors satisfy
`ExecW sX`, taken exceptions satisfy `E`. The per-site obligations are the call and raise results from an
`ExecInv sX` state (a raising call reports relative to `sX`), and safe draws. -/
theorem prog_runOK_execInv {E : State → Prop} {ws : List Loc} {cs : List CallKind} {rks : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop} (sX : State) (W : Footprint)
    (hWd : W.Pairwise Exception.Disj) (hwW : ∀ l ∈ ws, l ∈ W) (hws : ∀ l ∈ ws, l ∈ s3DataLocs)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvW W sX s → Q s c →
      RunOK2 (ExecInvW W sX) (ExecW sX) E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvW W sX s →
      RunOK2 (ExecInvW W sX) (ExecW sX) E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hQ : p.ViewQuiet Exception.Iesb.entryReadLocs) (hW : p.Writes ws) (hC : p.Calls cs)
    (hR : p.Raises rks) (hCh : p.DrawsSafe) (hA : p.CallArgs Q (fun _ => True)) :
    ∀ s, ExecInvW W sX s → RunOK (ExecW sX) E (p.run s) := fun s hs =>
  prog_runOK_quiet_args (Is := ExecInvW W sX) (Iw := ExecW sX) (R := Exception.Iesb.entryReadLocs) (ws := ws)
    (fun _ h => h.1.1)
    (fun g fp hfp hd fr s hs => execInvW_set W hWd g fp (fun l hl => hwW l (hfp l hl))
      (fun l hl => hws l (hfp l hl)) hd fr s hs)
    (fun g fp hfp fr s hs => execW_set g fp (fun l hl => hws l (hfp l hl)) fr s hs)
    (fun _ _ hr hm ht h => execInvW_same hr hm ht h) (fun _ _ hr hm ht h => execW_same hr hm ht h)
    hCall hRaise p hQ hW hC hR hCh _ hA s hs trivial

/-- An untaken allowed raise from a strong state is a `RunOK2` result. -/
theorem raiseOK2_untaken {Is Iw E : State → Prop} (hSW : ∀ s, Is s → Iw s) (e : exception) (s : State)
    (hk : RaiseKind.of e ∈ [RaiseKind.undefined, .see, .unpredictable]) (hs : Is s) :
    RunOK2 Is Iw E (.error (.User e) s : EStateM.Result _ State Unit) :=
  runOK2_of_runOK hSW (runOK_lateRaise e s hk hs)


end

end IsaWitness.Std.Cycle.Proof
