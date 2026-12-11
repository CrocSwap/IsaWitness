/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.Cycle.Proof.S3TerminalCall
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Kit.Step.Defs.Weaken
import all IsaWitness.Std.Cycle.Kit.Step.Defs.Weaken

/-!
# S3 rows 5-8: the two-mode properties for a generated closure over model functions

For an instruction started at `sX` with write footprint `W`, three properties of a model program `m : SailM α`:

* `Ps W sX m`: from a strong state (`ExecInvW W sX`) every result is allowed and normal results stay strong
  (`RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)`), the normal case.
* `Pt W sX m`: from a strong state, normal results need only the weak invariant (`ExecW sX`), for a terminal write
  of an entry-read register (MSR DAIF / NZCV / DIT / SSBS / TCO; `S3TerminalCall`).
* `Pw W sX m`: from a weak state, results are allowed in the weak invariant, for what may follow a terminal write.

One lemma per rule of the closure's table: head rules (`pure`, `readReg`), the five bind combinations, `ite`,
the `writeReg` site rules (side conditions are list memberships plus the register's frame), the untaken `throw`
rule, and the exception-entry callee rule (here `AArch64_SystemAccessTrap`; the other entries are the same shape
via `ps_iff`). burn-5's generator (`#sum_gen`-style, mode per function) references these by name. The
value-carrying `readReg` rule used for `PSTATE.EL` pruning is the generator's own.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

variable {W : Footprint} {sX : State}

theorem ps_iff {α : Type} {m : SailM α} : Ps W sX m ↔
    ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (m s) := Iff.rfl
theorem pt_iff {α : Type} {m : SailM α} : Pt W sX m ↔
    ∀ s, ExecInvW W sX s → RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (m s) := Iff.rfl
theorem pw_iff {α : Type} {m : SailM α} : Pw W sX m ↔
    ∀ s, ExecW sX s → RunOK (ExecW sX) (ExcTakenDone W sX) (m s) := Iff.rfl

/-! ## Mode order -/

private theorem execW_of_execInvW {s : State} (h : ExecInvW W sX s) : ExecW sX s := h.1.1

private theorem runOK2_weaken {α : Type} {Is Iw E : State → Prop} (hSW : ∀ s, Is s → Iw s)
    (r : EStateM.Result (Sail.Error exception) State α) (h : RunOK2 Is Iw E r) : RunOK2 Iw Iw E r := by
  rcases r with ⟨_, t⟩ | ⟨e, t⟩
  · exact hSW t h
  · cases e <;> exact h

/-- `Ps` implies `Pt`. -/
theorem pt_of_ps {α : Type} {m : SailM α} (h : Ps W sX m) : Pt W sX m :=
  fun s hs => runOK2_weaken (fun _ => execW_of_execInvW) _ (h s hs)

/-! ## Head rules -/

theorem ps_pure {α : Type} (a : α) : Ps W sX (pure a : SailM α) := fun _ hs => hs
theorem pt_pure {α : Type} (a : α) : Pt W sX (pure a : SailM α) := fun _ hs => execW_of_execInvW hs
theorem pw_pure {α : Type} (a : α) : Pw W sX (pure a : SailM α) := fun _ hs => hs

theorem ps_readReg {α : Type} (r : RegisterRef Regs α) : Ps W sX (readReg r : SailM α) := fun _ hs => hs
theorem pt_readReg {α : Type} (r : RegisterRef Regs α) : Pt W sX (readReg r : SailM α) :=
  fun _ hs => execW_of_execInvW hs
theorem pw_readReg {α : Type} (r : RegisterRef Regs α) : Pw W sX (readReg r : SailM α) := fun _ hs => hs

/-! ## Bind rules (the five combinations) -/

theorem ps_bind {α β : Type} {a : SailM α} {k : α → SailM β} (ha : Ps W sX a) (hk : ∀ v, Ps W sX (k v)) :
    Ps W sX (a >>= k) :=
  fun s hs => runOK2_bind (ha s hs) fun v t _ ht => hk v t ht

theorem pt_bind_ps_pt {α β : Type} {a : SailM α} {k : α → SailM β} (ha : Ps W sX a) (hk : ∀ v, Pt W sX (k v)) :
    Pt W sX (a >>= k) :=
  fun s hs => runOK2_bind (ha s hs) fun v t _ ht => hk v t ht

theorem pt_bind_pt_pw {α β : Type} {a : SailM α} {k : α → SailM β} (ha : Pt W sX a) (hk : ∀ v, Pw W sX (k v)) :
    Pt W sX (a >>= k) :=
  fun s hs => runOK2_bind (ha s hs) fun v t _ ht => (runOK2_self _).2 (hk v t ht)

theorem pw_bind {α β : Type} {a : SailM α} {k : α → SailM β} (ha : Pw W sX a) (hk : ∀ v, Pw W sX (k v)) :
    Pw W sX (a >>= k) :=
  fun s hs => (runOK2_self _).1 (runOK2_bind ((runOK2_self _).2 (ha s hs)) fun v t _ ht =>
    (runOK2_self _).2 (hk v t ht))

/-- `Ps` then `Ps` is in particular `Pt` (the fifth row: `Ps ⇒ Pt` after sequencing). -/
theorem pt_bind_ps {α β : Type} {a : SailM α} {k : α → SailM β} (ha : Ps W sX a) (hk : ∀ v, Ps W sX (k v)) :
    Pt W sX (a >>= k) :=
  pt_of_ps (ps_bind ha hk)

/-! ## Branches -/

theorem ps_ite {α : Type} (c : Prop) [Decidable c] {p q : SailM α} (hp : Ps W sX p) (hq : Ps W sX q) :
    Ps W sX (if c then p else q) := by
  split
  · exact hp
  · exact hq
theorem pt_ite {α : Type} (c : Prop) [Decidable c] {p q : SailM α} (hp : Pt W sX p) (hq : Pt W sX q) :
    Pt W sX (if c then p else q) := by
  split
  · exact hp
  · exact hq
theorem pw_ite {α : Type} (c : Prop) [Decidable c] {p q : SailM α} (hp : Pw W sX p) (hq : Pw W sX q) :
    Pw W sX (if c then p else q) := by
  split
  · exact hp
  · exact hq

/-! ## State-frame head rules (draw counters, events: registers, memory and tags unchanged) -/

/-- A step that always returns normally with the same registers, memory and tags keeps every mode. -/
theorem ps_of_same {α : Type} {m : SailM α}
    (h : ∀ s, ∃ v t, m s = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) : Ps W sX m :=
  fun s hs => by
    obtain ⟨v, t, hr, h1, h2, h3⟩ := h s
    rw [hr]; exact execInvW_same h1 h2 h3 hs
theorem pt_of_same {α : Type} {m : SailM α}
    (h : ∀ s, ∃ v t, m s = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) : Pt W sX m :=
  pt_of_ps (ps_of_same h)
theorem pw_of_same {α : Type} {m : SailM α}
    (h : ∀ s, ∃ v t, m s = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) : Pw W sX m :=
  fun s hs => by
    obtain ⟨v, t, hr, h1, h2, h3⟩ := h s
    rw [hr]; exact execW_same h1 h2 h3 hs

private theorem occLabel_same (n : Nat) (s : State) : ∃ v t, (PreSail.occLabel n : SailM ChoiceLabel) s = .ok v t ∧
    t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := ⟨_, _, rfl, rfl, rfl, rfl⟩
private theorem chooseAt_same (q : Sail.Primitive) (l : ChoiceLabel) (s : State) :
    ∃ v t, (PreSail.chooseAt q l : SailM q.reflect) s = .ok v t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := ⟨_, _, rfl, rfl, rfl, rfl⟩
private theorem choose_same (q : Sail.Primitive) (s : State) :
    ∃ v t, (PreSail.choose q : SailM q.reflect) s = .ok v t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := ⟨_, _, rfl, rfl, rfl, rfl⟩
private theorem logEvent_same (e : Event) (s : State) :
    ∃ v t, (PreSail.logEvent e : SailM Unit) s = .ok v t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags := ⟨_, _, rfl, rfl, rfl, rfl⟩

theorem ps_occLabel (n : Nat) : Ps W sX (PreSail.occLabel n : SailM ChoiceLabel) := ps_of_same (occLabel_same n)
theorem pt_occLabel (n : Nat) : Pt W sX (PreSail.occLabel n : SailM ChoiceLabel) := pt_of_same (occLabel_same n)
theorem pw_occLabel (n : Nat) : Pw W sX (PreSail.occLabel n : SailM ChoiceLabel) := pw_of_same (occLabel_same n)
theorem ps_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) : Ps W sX (PreSail.chooseAt q l : SailM q.reflect) :=
  ps_of_same (chooseAt_same q l)
theorem pt_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) : Pt W sX (PreSail.chooseAt q l : SailM q.reflect) :=
  pt_of_same (chooseAt_same q l)
theorem pw_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) : Pw W sX (PreSail.chooseAt q l : SailM q.reflect) :=
  pw_of_same (chooseAt_same q l)
theorem ps_choose (q : Sail.Primitive) : Ps W sX (PreSail.choose q : SailM q.reflect) := ps_of_same (choose_same q)
theorem pt_choose (q : Sail.Primitive) : Pt W sX (PreSail.choose q : SailM q.reflect) := pt_of_same (choose_same q)
theorem pw_choose (q : Sail.Primitive) : Pw W sX (PreSail.choose q : SailM q.reflect) := pw_of_same (choose_same q)
theorem ps_logEvent (e : Event) : Ps W sX (PreSail.logEvent e : SailM Unit) := ps_of_same (logEvent_same e)
theorem pt_logEvent (e : Event) : Pt W sX (PreSail.logEvent e : SailM Unit) := pt_of_same (logEvent_same e)
theorem pw_logEvent (e : Event) : Pw W sX (PreSail.logEvent e : SailM Unit) := pw_of_same (logEvent_same e)

/-- An assertion whose condition holds is `pure ()`. (A failing assertion is a model error: no rule.) -/
theorem ps_assert (b : Bool) (msg : String) (hb : b = true) : Ps W sX (ArmFull.assert b msg) := by
  subst hb; exact ps_pure ()
theorem pt_assert (b : Bool) (msg : String) (hb : b = true) : Pt W sX (ArmFull.assert b msg) := by
  subst hb; exact pt_pure ()
theorem pw_assert (b : Bool) (msg : String) (hb : b = true) : Pw W sX (ArmFull.assert b msg) := by
  subst hb; exact pw_pure ()

/-! ## Try/catch: the handler runs from the error state of a `User` error -/

private theorem tryCatch_cases {α : Type} (p : SailM α) (h : exception → SailM α) (s : State) :
    (PreSail.sailTryCatch p h) s =
      match p s with
      | .error (.User u) t => h u t
      | r => r := by
  unfold PreSail.sailTryCatch
  simp only [EStateM.tryCatch]
  rcases p s with ⟨v, t⟩ | ⟨e, t⟩
  · rfl
  · cases e <;> rfl

/-- `Ps` try/catch: the handler must be fine from any state the body's `User` error is allowed at. -/
theorem ps_tryCatch {α : Type} {p : SailM α} {h : exception → SailM α} (hp : Ps W sX p)
    (hh : ∀ u t, RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)
      (.error (.User u) t : EStateM.Result (Sail.Error exception) State α) →
      RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (h u t)) :
    Ps W sX (PreSail.sailTryCatch p h) := fun s hs => by
  rw [tryCatch_cases]
  have hr := hp s hs
  revert hr
  rcases p s with ⟨v, t⟩ | ⟨e, t⟩
  · exact id
  · cases e with
    | User u => exact hh u t
    | _ => exact id
theorem pt_tryCatch {α : Type} {p : SailM α} {h : exception → SailM α} (hp : Pt W sX p)
    (hh : ∀ u t, RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
      (.error (.User u) t : EStateM.Result (Sail.Error exception) State α) →
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (h u t)) :
    Pt W sX (PreSail.sailTryCatch p h) := fun s hs => by
  rw [tryCatch_cases]
  have hr := hp s hs
  revert hr
  rcases p s with ⟨v, t⟩ | ⟨e, t⟩
  · exact id
  · cases e with
    | User u => exact hh u t
    | _ => exact id
theorem pw_tryCatch {α : Type} {p : SailM α} {h : exception → SailM α} (hp : Pw W sX p)
    (hh : ∀ u t, RunOK (ExecW sX) (ExcTakenDone W sX)
      (.error (.User u) t : EStateM.Result (Sail.Error exception) State α) →
      RunOK (ExecW sX) (ExcTakenDone W sX) (h u t)) :
    Pw W sX (PreSail.sailTryCatch p h) := fun s hs => by
  rw [tryCatch_cases]
  have hr := hp s hs
  revert hr
  rcases p s with ⟨v, t⟩ | ⟨e, t⟩
  · exact id
  · cases e with
    | User u => exact hh u t
    | _ => exact id

/-! ## Frames from the copy equation (bridge for the generator's `sum_wr`) -/

private theorem copy_foldr_disj (l : Loc) (a rs : Regs) :
    ∀ L : List Loc, (∀ l' ∈ L, UserView.LocAlg.overlap l l' = false) →
      l.copy rs (L.foldr (fun l' acc => l'.copy a acc) rs) = L.foldr (fun l' acc => l'.copy a acc) rs
  | [], _ => UserView.LocAlg.copy_self l rs
  | l' :: L, hd => by
    simp only [List.foldr_cons]
    rw [UserView.LocAlg.copy_comm l l' (hd l' (List.mem_cons_self ..)),
      copy_foldr_disj l a rs L (fun l'' h => hd l'' (List.mem_cons_of_mem _ h))]

private theorem restore_foldr_copy (a rs : Regs) :
    ∀ L : List Loc, L.Pairwise Exception.Disj →
      Footprint.restore L rs (L.foldr (fun l acc => l.copy a acc) rs) = rs
  | [], _ => rfl
  | l :: L, hp => by
    rw [List.pairwise_cons] at hp
    simp only [Footprint.restore, List.foldl_cons, List.foldr_cons]
    rw [UserView.LocAlg.copy_dst, copy_foldr_disj l a rs L (fun l' h => (hp.1 l' h).1)]
    exact restore_foldr_copy a rs L hp.2

/-- **Frames from the copy equation.** If `g rs` is `rs` with the locations `L` copied from `g rs`, and `L` is
pairwise disjoint, then `g` changes nothing outside `L`. -/
theorem frames_of_copy_gen (g : Regs → Regs) (L : Footprint) (hd : L.Pairwise Exception.Disj)
    (heq : ∀ rs, g rs = L.foldr (fun l acc => l.copy (g rs) acc) rs) : L.Frames g := fun rs => by
  conv => lhs; rw [heq rs]
  exact restore_foldr_copy (g rs) rs L hd

theorem frames_of_copy {α : Type} (r : RegisterRef Regs α) (x : α) (L : Footprint)
    (hd : L.Pairwise Exception.Disj)
    (heq : ∀ rs, r.set x rs = L.foldr (fun l acc => l.copy (r.set x rs) acc) rs) : L.Frames (r.set x) :=
  frames_of_copy_gen (r.set x) L hd heq

/-! ## Site rules -/

private theorem writeReg_run {α : Type} (r : RegisterRef Regs α) (x : α) (s : State) :
    (writeReg r x : SailM PUnit) s = .ok PUnit.unit {s with regs := r.set x s.regs} := rfl

/-- A register write inside `W ∩ s3DataLocs`, avoiding the entry reads, keeps the strong mode. -/
theorem ps_writeReg {α : Type} (hWd : W.Pairwise Exception.Disj) (r : RegisterRef Regs α) (x : α)
    (fp : Footprint) (hfr : fp.Frames (r.set x)) (hfpW : ∀ l ∈ fp, l ∈ W) (hfp : ∀ l ∈ fp, l ∈ s3DataLocs)
    (hd : ∀ e ∈ Exception.Iesb.entryReadLocs, ∀ l ∈ fp, UserView.LocAlg.overlap e l = false) :
    Ps W sX (writeReg r x : SailM PUnit) := fun s hs => by
  rw [writeReg_run]
  exact execInvW_set W hWd (fun _ => r.set x) fp hfpW hfp hd (fun _ => hfr) s hs

/-- A register write inside `s3DataLocs` (possibly an entry read) is a terminal write. -/
theorem pt_writeReg {α : Type} (r : RegisterRef Regs α) (x : α) (fp : Footprint) (hfr : fp.Frames (r.set x))
    (hfp : ∀ l ∈ fp, l ∈ s3DataLocs) : Pt W sX (writeReg r x : SailM PUnit) := fun s hs => by
  rw [writeReg_run]
  exact execW_set (fun _ => r.set x) fp hfp (fun _ => hfr) s (execW_of_execInvW hs)

/-- A register write inside `s3DataLocs` keeps the weak mode. -/
theorem pw_writeReg {α : Type} (r : RegisterRef Regs α) (x : α) (fp : Footprint) (hfr : fp.Frames (r.set x))
    (hfp : ∀ l ∈ fp, l ∈ s3DataLocs) : Pw W sX (writeReg r x : SailM PUnit) := fun s hs => by
  rw [writeReg_run]
  exact execW_set (fun _ => r.set x) fp hfp (fun _ => hfr) s hs

/-- An untaken raise (UNDEFINED, SEE, UNPREDICTABLE) is allowed in every mode: strong. -/
theorem ps_throw {α : Type} (e : exception) (hk : RaiseKind.of e ∈ [RaiseKind.undefined, .see, .unpredictable]) :
    Ps W sX (throw (.User e) : SailM α) := fun s hs => by
  have h := raiseOK2_untaken (E := ExcTakenDone W sX) (fun _ => execW_of_execInvW) e s hk hs
  exact h

theorem pt_throw {α : Type} (e : exception) (hk : RaiseKind.of e ∈ [RaiseKind.undefined, .see, .unpredictable]) :
    Pt W sX (throw (.User e) : SailM α) :=
  pt_of_ps (ps_throw e hk)

theorem pw_throw {α : Type} (e : exception) (hk : RaiseKind.of e ∈ [RaiseKind.undefined, .see, .unpredictable]) :
    Pw W sX (throw (.User e) : SailM α) := fun s hs => by
  have h := runOK_lateRaise (I := ExecW sX) (E := ExcTakenDone W sX) e s hk hs
  exact h

/-- Exception-entry callee: `AArch64_SystemAccessTrap` (premises of `systemAccessTrap_runOK2`; the target and
class are fixed per call site, the EL2 disjunct as a premise on every strong state). -/
theorem ps_systemAccessTrap (hW : WriteFpOK W) (ha64 : sX.regs.PSTATE.nRW = 0#1) (target : BitVec 2) (ec : Int)
    (hEc : ec = 0 ∨ ec = 7 ∨ ec = 24)
    (hTarget : ∀ u, ExecInvW W sX u → target = 1#2 ∨ (target = 2#2 ∧ (Regime.el2Enabled u).1 = true)) :
    Ps W sX (AArch64_SystemAccessTrap target ec) :=
  fun u hu => systemAccessTrap_runOK2 hW ha64 hu target ec hEc (hTarget u hu)

end


end IsaWitness.Std.Cycle.Proof
