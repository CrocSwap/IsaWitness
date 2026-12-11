/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.FormRun
public import IsaWitness.Std.Base.Draw
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.FormRun
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public import IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.ProgRun
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Defs.ProgRun

/-!
# S3 (c): one induction over `Prog`

`prog_runOK`: a program whose register writes, calls and raises are each shown to keep an invariant `I` (and
reach `E` after `ExceptionTaken`) ends with `RunOK I E`. With `I := CycleExecReady ∧ X` and
`E := CycleEpilogueReady`, `RunOK` gives `FormRunResult X` (`formRunResult_of_runOK`). The hypotheses are discharged
per location (writes), per call kind (calls) and per raise kind (raises), from a witness's certified `FormEffects`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem formRunResult_of_runOK {X : State → Prop} {r : EStateM.Result (Sail.Error exception) State Unit}
    (h : RunOK (fun u => CycleExecReady u ∧ X u) CycleEpilogueReady r) : FormRunResult X r := by
  unfold FormRunResult
  rcases r with ⟨_, t⟩ | ⟨e, t⟩
  · exact ⟨trivial, cycleOutcomeReady_ok_iff.2 h⟩
  · cases e with
    | User e => exact ⟨h.1, by unfold CycleOutcomeReady; exact h.2⟩
    | _ => exact h.elim

private theorem runOK_bind {α β : Type} {I E : State → Prop} {x : SailM α} {k : α → SailM β} {s : State}
    (hx : RunOK I E (x s)) (hk : ∀ v t, x s = .ok v t → I t → RunOK I E (k v t)) :
    RunOK I E ((x >>= k) s) := by
  simp only [bind, EStateM.bind]
  rcases h : x s with ⟨v, t⟩ | ⟨e, t⟩
  · rw [h] at hx; exact hk v t h hx
  · rw [h] at hx
    cases e <;> exact hx

/-- **The induction.** Hypotheses, each for steps the program can take from an `I`-state:
`hSet` register updates within `ws`; `hDraw` draw-site advances (`occLabel`, `skipSites`, undefined draws);
`hCall` calls of kinds in `cs`; `hRaise` raises of kinds in `rks`. -/
theorem prog_runOK {I E : State → Prop} {ws : List Loc} {cs : List CallKind} {rks : List RaiseKind}
    (hSet : ∀ (g : State → Regs → Regs) (fp : Footprint), (∀ l ∈ fp, l ∈ ws) → (∀ s, fp.Frames (g s)) →
      ∀ s, I s → I {s with regs := g s s.regs})
    (hLabel : ∀ site s, I s → RunOK I E ((PreSail.occLabel site : SailM ChoiceLabel) s))
    (hSkip : ∀ sites s, I s → RunOK I E ((skipSites sites : SailM Unit) s))
    (hUndef : ∀ {α : Type} (u : Undef α) l s, u.Safe → I s → RunOK I E ((u.run l : SailM α) s))
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → I s → RunOK I E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → I s → RunOK I E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hW : p.Writes ws) (hC : p.Calls cs) (hR : p.Raises rks) (hS : p.Safe) :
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

/-! ## Draw steps (H-draw): they keep the register file -/

theorem runOK_label {I E : State → Prop} (hI : ∀ s t : State, t.regs = s.regs → I s → I t) (site : Nat) (s : State)
    (hs : I s) : RunOK I E ((PreSail.occLabel site : SailM ChoiceLabel) s) :=
  hI s _ rfl hs

theorem runOK_skip {I E : State → Prop} (hI : ∀ s t : State, t.regs = s.regs → I s → I t) (sites : List Nat) :
    ∀ s, I s → RunOK I E ((skipSites sites : SailM Unit) s) := by
  induction sites with
  | nil => intro s hs; exact hs
  | cons k ks ih =>
    intro s hs
    exact runOK_bind (runOK_label hI k s hs) fun _ t _ ht => ih t ht

theorem runOK_undef {I E : State → Prop} {α : Type} (u : Undef α) (hu : u.Safe) (l : ChoiceLabel) (s : State)
    (hs : I s) : RunOK I E ((u.run l : SailM α) s) := by
  obtain ⟨v, hv⟩ := undef_pure u hu l s
  rw [hv]
  exact hs

/-- A program that never raises raises no kind. -/
theorem Prog.raises_nil_of_noRaise {p : Prog} (h : p.NoRaise) : p.Raises [] := by
  induction h with
  | done => exact .done
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih

section
variable {P : (State → Regs → Regs) → Footprint → Prop}
theorem ProgSetsSat.done : ProgSetsSat P .done := ProgSetsSatI.done
theorem ProgSetsSat.setRegs {g fp fr k} (h : P g fp) (hk : ProgSetsSat P k) : ProgSetsSat P (.setRegs g fp fr k) :=
  ProgSetsSatI.setRegs h hk
theorem ProgSetsSat.bump {site k} (hk : ProgSetsSat P k) : ProgSetsSat P (.bump site k) := ProgSetsSatI.bump hk
theorem ProgSetsSat.skip {ks k} (hk : ProgSetsSat P k) : ProgSetsSat P (.skip ks k) := ProgSetsSatI.skip hk
theorem ProgSetsSat.peek {α} {f : Regs → α} {k} (hk : ∀ v, ProgSetsSat P (k v)) : ProgSetsSat P (.peek f k) :=
  ProgSetsSatI.peek hk
theorem ProgSetsSat.choose {α site} {u : Undef α} {k} (hk : ∀ v, ProgSetsSat P (k v)) :
    ProgSetsSat P (.choose site u k) := ProgSetsSatI.choose hk
theorem ProgSetsSat.test {c t e} (ht : ProgSetsSat P t) (he : ProgSetsSat P e) : ProgSetsSat P (.test c t e) :=
  ProgSetsSatI.test ht he
theorem ProgSetsSat.call {α} {c : State → Call α} {k} (hk : ∀ v, ProgSetsSat P (k v)) : ProgSetsSat P (.call c k) :=
  ProgSetsSatI.call hk
theorem ProgSetsSat.raise {e} : ProgSetsSat P (.raise e) := ProgSetsSatI.raise
end

theorem progSetsSat_of_writes {ws : List Loc} {p : Prog} (h : p.Writes ws) :
    ProgSetsSat (fun _ fp => ∀ l ∈ fp, l ∈ ws) p := by
  induction h with
  | done => exact .done
  | setRegs hfp _ ih => exact .setRegs hfp ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

theorem ProgSetsSat.and {P Q : (State → Regs → Regs) → Footprint → Prop} {p : Prog}
    (hP : ProgSetsSat P p) (hQ : ProgSetsSat Q p) : ProgSetsSat (fun g fp => P g fp ∧ Q g fp) p := by
  induction hP with
  | done => exact .done
  | setRegs hp _ ih => cases hQ with | setRegs hq hk => exact .setRegs ⟨hp, hq⟩ (ih hk)
  | bump _ ih => cases hQ with | bump hk => exact .bump (ih hk)
  | skip _ ih => cases hQ with | skip hk => exact .skip (ih hk)
  | peek _ ih => cases hQ with | peek hk => exact .peek fun v => ih v (hk v)
  | choose _ ih => cases hQ with | choose hk => exact .choose fun v => ih v (hk v)
  | test _ _ iht ihe => cases hQ with | test ht he => exact .test (iht ht) (ihe he)
  | call _ ih => cases hQ with | call hk => exact .call fun v => ih v (hk v)
  | raise => exact .raise

/-- **The induction, value-aware.** As `prog_runOK_sites`, with each register update checked against a predicate
`P` on the update itself (`ProgSetsSat`), not only its footprint: e.g. a `Branchtypetaken` write of a non-RESET value. -/
theorem prog_runOK_sat {I E : State → Prop} {P : (State → Regs → Regs) → Footprint → Prop} {cs : List CallKind} {rks : List RaiseKind}
    {ks : List Nat}
    (hSet : ∀ (g : State → Regs → Regs) (fp : Footprint), P g fp → (∀ s, fp.Frames (g s)) →
      ∀ s, I s → I {s with regs := g s s.regs})
    (hLabel : ∀ site s, I s → RunOK I E ((PreSail.occLabel site : SailM ChoiceLabel) s))
    (hSkip : ∀ sites s, I s → RunOK I E ((skipSites sites : SailM Unit) s))
    (hUndef : ∀ {α : Type} (site : Nat) (u : Undef α) l s, site ∈ ks → I s → RunOK I E ((u.run l : SailM α) s))
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → I s → RunOK I E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → I s → RunOK I E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hW : ProgSetsSat P p) (hC : p.Calls cs) (hR : p.Raises rks) (hCh : p.ChoiceSites ks) :
    ∀ s, I s → RunOK I E (p.run s) := by
  induction p with
  | done => intro s hs; exact hs
  | setRegs g fp fr k ih =>
    intro s hs
    cases hW with | setRegs hfp hk => ?_
    cases hC with | setRegs hck => ?_
    cases hR with | setRegs hrk => ?_
    cases hCh with | setRegs hsk => ?_
    exact ih hk hck hrk hsk _ (hSet g fp hfp fr s hs)
  | bump site k ih =>
    intro s hs
    cases hW with | bump hk => ?_
    cases hC with | bump hck => ?_
    cases hR with | bump hrk => ?_
    cases hCh with | bump hsk => ?_
    exact runOK_bind (hLabel site s hs) (fun _ t _ ht => ih hk hck hrk hsk t ht)
  | skip ks' k ih =>
    intro s hs
    cases hW with | skip hk => ?_
    cases hC with | skip hck => ?_
    cases hR with | skip hrk => ?_
    cases hCh with | skip hsk => ?_
    change RunOK I E ((skipSites (ks' s.regs) >>= fun _ => k.run) s)
    exact runOK_bind (hSkip _ s hs) (fun _ t' _ ht' => ih hk hck hrk hsk t' ht')
  | peek f k ih =>
    intro s hs
    cases hW with | peek hk => ?_
    cases hC with | peek hck => ?_
    cases hR with | peek hrk => ?_
    cases hCh with | peek hsk => ?_
    exact ih (f s.regs) (hk _) (hck _) (hrk _) (hsk _) s hs
  | choose site u k ih =>
    intro s hs
    cases hW with | choose hk => ?_
    cases hC with | choose hck => ?_
    cases hR with | choose hrk => ?_
    cases hCh with | choose hsite hsk => ?_
    exact runOK_bind (hLabel site s hs) fun l t _ ht =>
      runOK_bind (hUndef site u l t hsite ht) fun v t' _ ht' => ih v (hk v) (hck v) (hrk v) (hsk v) t' ht'
  | test c t e iht ihe =>
    intro s hs
    cases hW with | test hkt hke => ?_
    cases hC with | test hct hce => ?_
    cases hR with | test hrt hre => ?_
    cases hCh with | test hst hse => ?_
    change RunOK I E ((if c s then t.run else e.run) s)
    split
    · exact iht hkt hct hrt hst s hs
    · exact ihe hke hce hre hse s hs
  | call c k ih =>
    intro s hs
    cases hW with | call hk => ?_
    cases hC with | call hkind hck => ?_
    cases hR with | call hrk => ?_
    cases hCh with | call hsk => ?_
    change RunOK I E (((c s).run >>= fun v => (k v).run) s)
    exact runOK_bind (hCall (c s) s (hkind s) hs) fun v t _ ht => ih v (hk v) (hck v) (hrk v) (hsk v) t ht
  | raise e =>
    intro s hs
    cases hR with | raise hrk => ?_
    change RunOK I E (EStateM.Result.error (Sail.Error.User (e s)) s : EStateM.Result _ State Unit)
    exact hRaise (e s) s (hrk s) hs

/-- **The induction, by choice sites.** As `prog_runOK`, with the draw condition per site: `hUndef` is needed only
for draws at the program's certified sites `ks` (vacuous when `ks = []`), and no `Prog.Safe`. -/
theorem prog_runOK_sites {I E : State → Prop} {ws : List Loc} {cs : List CallKind} {rks : List RaiseKind}
    {ks : List Nat}
    (hSet : ∀ (g : State → Regs → Regs) (fp : Footprint), (∀ l ∈ fp, l ∈ ws) → (∀ s, fp.Frames (g s)) →
      ∀ s, I s → I {s with regs := g s s.regs})
    (hLabel : ∀ site s, I s → RunOK I E ((PreSail.occLabel site : SailM ChoiceLabel) s))
    (hSkip : ∀ sites s, I s → RunOK I E ((skipSites sites : SailM Unit) s))
    (hUndef : ∀ {α : Type} (site : Nat) (u : Undef α) l s, site ∈ ks → I s → RunOK I E ((u.run l : SailM α) s))
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → I s → RunOK I E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → I s → RunOK I E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hW : p.Writes ws) (hC : p.Calls cs) (hR : p.Raises rks) (hCh : p.ChoiceSites ks) :
    ∀ s, I s → RunOK I E (p.run s) :=
  prog_runOK_sat hSet hLabel hSkip hUndef hCall hRaise p (progSetsSat_of_writes hW) hC hR hCh


end

end IsaWitness.Std.Cycle.Proof
