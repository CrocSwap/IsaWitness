/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Defs
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Defs
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.P.Model.Closure.CS
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.UserView.LocAlg
import IsaWitness.ModelIface.Core.P.Model.LocFrame.Copy

@[expose] public noncomputable section

/-!
# Effect summaries (S1): proved laws (core; split from Laws for the 60 s budget)

The S1 statements of the signed Phase-0 statement file
(`docs/armcert/l1-summary-phase0-statements.lean.txt`),
each with its statement text unchanged and a proof in place of its Phase-0 placeholder. Not yet
here:
the S1.4 bridge `prog_respects`. (`respects_memRead` is the S1.3 statement as amended by Doug on
2026-12-09.)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.SummaryPhase0
set_option autoImplicit false

open IsaWitness.Std
open IsaWitness.Std.Kit.Closure (St M)
open IsaWitness.Std.Kit.Closure.CS (ClosedCS)

theorem Summary.le_refl (σ : Summary) : σ.Le σ := ⟨fun _ h => h, id, fun _ h => h, fun _ h => h, id⟩
theorem Summary.le_trans {σ τ υ : Summary} : σ.Le τ → τ.Le υ → σ.Le υ := fun ⟨a1, b1, c1, d1, e1⟩
    ⟨a2, b2, c2, d2, e2⟩ =>
  ⟨fun l h => a2 l (a1 l h), fun h => b2 (b1 h), fun k h => c2 k (c1 k h), fun c h => d2 c (d1 c h),
    fun h => e2 (e1 h)⟩
theorem Summary.le_join_left (σ τ : Summary) : σ.Le (σ.join τ) := ⟨fun _ h =>
    List.mem_append_left _ h, fun h => (by simp [Summary.join, h]),
  fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_left _ h, fun h =>
      (by simp [Summary.join, h])⟩
theorem Summary.le_join_right (σ τ : Summary) : τ.Le (σ.join τ) := ⟨fun _ h =>
    List.mem_append_right _ h, fun h => (by simp [Summary.join, h]),
  fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h, fun h =>
      (by simp [Summary.join, h])⟩
theorem Summary.join_le {σ τ υ : Summary} : σ.Le υ → τ.Le υ → (σ.join τ).Le υ := by
  intro ⟨a1, b1, c1, d1, e1⟩ ⟨a2, b2, c2, d2, e2⟩
  refine ⟨fun l h => (List.mem_append.1 h).elim (a1 l) (a2 l), fun h => ?_,
    fun k h => (List.mem_append.1 h).elim (c1 k) (c2 k), fun c h =>
        (List.mem_append.1 h).elim (d1 c) (d2 c),
    fun h => ?_⟩
  · simp only [Summary.join, Bool.or_eq_true] at h
    exact h.elim b1 b2
  · simp only [Summary.join, Bool.or_eq_true] at h
    exact h.elim e1 e2
theorem Summary.bot_le (σ : Summary) : Summary.bot.Le σ := ⟨fun _ h => (by simp [Summary.bot] at h),
    fun h => (by simp [Summary.bot] at h),
  fun _ h => (by simp [Summary.bot] at h), fun _ h => (by simp [Summary.bot] at h), fun h =>
      (by simp [Summary.bot] at h)⟩

/-! ## Proof helpers (not statements; private to this file) -/

theorem agree_refl {l : Loc} {r : Regs} : Agree [l] r r := by
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  exact IsaWitness.Std.UserView.LocAlg.copy_self _ _

theorem agree_trans {l : Loc} {a b c : Regs} (h1 : Agree [l] a b) (h2 : Agree [l] b c) : Agree [l] a
    c := by
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  have e1 := h1 m (List.mem_singleton_self _)
  have e2 := h2 m (List.mem_singleton_self _)
  rw [← e1, IsaWitness.Std.UserView.LocAlg.copy_src] at e2
  exact e2

theorem outside_append {ws ws' : List Loc} {l : Loc} (h : Outside (ws ++ ws') l) :
    Outside ws l ∧ Outside ws' l :=
  ⟨fun w hw => h w (List.mem_append_left _ hw), fun w hw => h w (List.mem_append_right _ hw)⟩

theorem nomem_append {cs cs' : List CallKind} (h : ∀ k ∈ memWriteKinds, k ∉ cs ++ cs') :
    (∀ k ∈ memWriteKinds, k ∉ cs) ∧ (∀ k ∈ memWriteKinds, k ∉ cs') :=
  ⟨fun k hk hc => h k hk (List.mem_append_left _ hc), fun k hk hc =>
      h k hk (List.mem_append_right _ hc)⟩

theorem false_of_le {b c : Bool} (hle : b = true → c = true) (hc : c = false) : b = false := by
  cases b
  · rfl
  · rw [hle rfl] at hc; exact absurd hc (by decide)

theorem rr_mono {α : Type} {σ τ : Summary} {s : St} {r : EStateM.Result (Sail.Error
    ArmFull.exception) St α}
    (h : RespectsResult σ s r) (hle : σ.Le τ) : RespectsResult τ s r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  obtain ⟨l1, l2, l3, l4, l5⟩ := hle
  exact ⟨fun l hl => h1 l (fun w hw => hl w (l1 w hw)), fun he => h2 (false_of_le l2 he),
    fun e s' he => l3 _ (h3 e s' he), fun hf => h4 (false_of_le l5 hf),
    fun hm => h5 (fun k hk hkc => hm k hk (l4 k hkc))⟩

theorem rr_refl {α : Type} {σ : Summary} {s : St} {a : α} :
    RespectsResult (α := α) σ s (.ok a s) :=
  ⟨fun _ _ => agree_refl, fun _ => rfl, fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun
      _ => ⟨rfl, rfl⟩⟩

theorem rr_same {α : Type} {σ : Summary} {s s' : St} {a : α} (hr : s'.regs = s.regs) (hm : s'.mem =
    s.mem)
    (ht : s'.tags = s.tags) : RespectsResult (α := α) σ s (.ok a s') :=
  ⟨fun _ _ => (by show Agree _ s.regs s'.regs; rw [hr]; exact agree_refl), fun _ =>
      (by show s'.regs.PSTATE.EL = _; rw [hr]),
    fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), fun _ => ⟨hm, ht⟩⟩

theorem rr_throwUser {α : Type} {σ : Summary} {s : St} {e : ArmFull.exception} (h : RaiseKind.of e ∈
    σ.raises) :
    RespectsResult (α := α) σ s (.error (.User e) s) :=
  ⟨fun _ _ => agree_refl, fun _ => rfl, fun e' s' he => (by cases he; exact h), fun _ _ _ he =>
      (by cases he; exact ⟨_, rfl⟩),
    fun _ => ⟨rfl, rfl⟩⟩

theorem rr_throwFail {α : Type} {σ : Summary} {s : St} {e : Sail.Error ArmFull.exception}
    (hu : ∀ u, e ≠ .User u) (h : σ.mayFail = true) : RespectsResult (α := α) σ s (.error e s) :=
  ⟨fun _ _ => agree_refl, fun _ => rfl, fun e' s' he => (by cases he; exact absurd rfl (hu e')),
    fun hf => (by rw [h] at hf; exact absurd hf (by decide)), fun _ => ⟨rfl, rfl⟩⟩

theorem rr_error_cast {α β : Type} {σ : Summary} {s s₁ : St} {e : Sail.Error ArmFull.exception}
    (h : RespectsResult (α := α) σ s (.error e s₁)) : RespectsResult (α := β) σ s (.error e s₁) :=
        by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  exact ⟨h1, h2, fun e' s' he => h3 e' s' (by cases he; rfl), fun hf e' s' he =>
      h4 hf e' s' (by cases he; rfl), h5⟩

/-- Sequencing two results: the first ends in state `s₁`, the second starts there. -/
theorem rr_seq {α β : Type} {σ τ : Summary} {s s₁ : St} {r₁ : EStateM.Result (Sail.Error
    ArmFull.exception) St α}
    {r : EStateM.Result (Sail.Error ArmFull.exception) St β}
    (h1 : RespectsResult σ s r₁) (hs : resultState r₁ = s₁) (h2 : RespectsResult τ s₁ r) :
    RespectsResult (σ.join τ) s r := by
  subst hs
  obtain ⟨a1, b1, _, _, e1⟩ := h1
  obtain ⟨a2, b2, c2, d2, e2⟩ := h2
  refine ⟨fun l hl => ?_, fun he => ?_, fun e s' he => List.mem_append_right _ (c2 e s' he), fun
      hf => ?_,
    fun hm => ?_⟩
  · obtain ⟨o1, o2⟩ := outside_append hl
    exact agree_trans (a1 l o1) (a2 l o2)
  · simp only [Summary.join, Bool.or_eq_false_iff] at he
    exact (b2 he.2).trans (b1 he.1)
  · simp only [Summary.join, Bool.or_eq_false_iff] at hf
    exact d2 hf.2
  · obtain ⟨n1, n2⟩ := nomem_append hm
    obtain ⟨m1, t1⟩ := e1 n1
    obtain ⟨m2, t2⟩ := e2 n2
    exact ⟨m2.trans m1, t2.trans t1⟩

/-- A byte read either succeeds without a state change or fails with `OutOfMemoryRange` (a model
  error). -/
theorem readByte_cases (addr : Nat) (s : St) :
    (∃ v, (Sail.ConcurrencyInterfaceV1.PreSail.readByte addr : M (BitVec 8)) s = .ok v s) ∨
    (∃ a, (Sail.ConcurrencyInterfaceV1.PreSail.readByte addr : M (BitVec 8)) s = .error
        (.OutOfMemoryRange a) s) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.readByte
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  cases s.mem.get? addr with
  | some b => exact .inl ⟨b, rfl⟩
  | none => exact .inr ⟨_, rfl⟩

theorem readBytes_cases (n addr : Nat) (s : St) :
    (∃ v, (Sail.ConcurrencyInterfaceV1.PreSail.readBytes n addr : M _) s = .ok v s) ∨
    (∃ a, (Sail.ConcurrencyInterfaceV1.PreSail.readBytes n addr : M _) s = .error (.OutOfMemoryRange
        a) s) := by
  induction n generalizing addr with
  | zero => exact .inl ⟨_, rfl⟩
  | succ n ih =>
    rcases n with _ | n
    · unfold Sail.ConcurrencyInterfaceV1.PreSail.readBytes
      simp only [bind, EStateM.bind]
      rcases readByte_cases addr s with ⟨v, h⟩ | ⟨e, h⟩ <;> rw [h]
      · exact .inl ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩
    · unfold Sail.ConcurrencyInterfaceV1.PreSail.readBytes
      simp only [bind, EStateM.bind]
      rcases readByte_cases addr s with ⟨v, h⟩ | ⟨e, h⟩ <;> rw [h]
      · rcases ih (addr + 1) with ⟨w, h'⟩ | ⟨e', h'⟩ <;> simp only [h']
        · exact .inl ⟨_, rfl⟩
        · exact .inr ⟨_, rfl⟩
      · exact .inr ⟨_, rfl⟩

/-- The proof of `respects_memRead` (S1.3 as amended by Doug 2026-12-09). -/
theorem memRead_of_mayFail {τ : Summary} {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) (h : τ.mayFail = true) :
    Respects (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _) τ := by
  intro s
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read
  simp only [Bind.bind, EStateM.bind]
  rcases readBytes_cases n req.pa.toNat
    { s with events := s.events.push (.memRead req.pa.toNat n (req.va.map (·.toNat)) req.access_kind
               req.tag) }
    with ⟨v, hv⟩ | ⟨a, he⟩
  · simp only [Sail.ConcurrencyInterfaceV1.PreSail.logEvent, modify, modifyGet,
      MonadStateOf.modifyGet,
      EStateM.modifyGet] at hv ⊢
    rw [hv]; dsimp only; exact rr_same rfl rfl rfl
  · simp only [Sail.ConcurrencyInterfaceV1.PreSail.logEvent, modify, modifyGet,
      MonadStateOf.modifyGet,
      EStateM.modifyGet] at he ⊢
    rw [he]; dsimp only
    exact ⟨fun _ _ => agree_refl, fun _ => rfl, fun e' s' hx => (by cases hx),
      fun hf => (by rw [h] at hf; exact absurd hf (by decide)), fun _ => ⟨rfl, rfl⟩⟩

theorem bind_join_aux {α β : Type} {σ υ : Summary} (p : M α) (f : α → M β) :
    Respects p σ → (∀ a, Respects (f a) υ) → Respects (p >>= f) (σ.join υ) := by
  intro hp hf s
  have h0 := hp s
  simp only [Bind.bind, EStateM.bind]
  revert h0
  cases p s with
  | ok a s₁ => intro h0; exact rr_seq h0 rfl (hf a s₁)
  | error e s₁ => intro h0; exact rr_error_cast (rr_mono h0 (Summary.le_join_left _ _))

theorem respects_iff_on {α : Type} (m : M α) (σ : Summary) : Respects m σ ↔ RespectsOn (fun _ =>
    True) m σ :=
  ⟨fun h s _ => h s, fun h s => h s trivial⟩

theorem respects_mono {α : Type} {m : M α} {σ τ : Summary} : Respects m σ → σ.Le τ → Respects m τ :=
  fun h hle s => rr_mono (h s) hle

/-- The EL flag is implied by the footprint (a consistency check on the cached flag). -/
theorem elChange_of_writes {α : Type} {m : M α} {σ : Summary} (h : Outside σ.writes (.pstate .EL)) :
    Respects m σ → Respects m { σ with elChange := false } :=
  by
  intro hm s
  obtain ⟨h1, _, h3, h4, h5⟩ := hm s
  refine ⟨h1, fun _ => ?_, h3, h4, h5⟩
  have hc := h1 (.pstate .EL) h (.pstate .EL) (List.mem_singleton_self _)
  have := congrArg (fun r : Regs => r.PSTATE.EL) hc
  exact this.symm

/-! ## S1.3 Closure

For a fixed target `τ`, `RespectsP τ` holds for every construct the ArmFull translation emits, given
a side
condition `τ` must satisfy at each effect site. With `τ = σ_f` the generator proves `f`'s lemma by
the
`ClosedCS` head rules plus four site rules (`throw`, `writeReg`, `writeByte`, callee). Each site
rule's side
condition is a `Summary.Le` or a membership, closed by `decide`. A callee `g` is closed by its own
lemma
`Respects (g xs) σ_g` and `σ_g.Le σ_f` (`respects_call`). -/

section Closure
variable {τ : Summary}

theorem respects_pure {α : Type} (a : α) : Respects (pure a : M α) τ := fun _ => rr_refl

/-- Sequencing within a fixed target (the `ClosedCS.bind` shape). -/
theorem respects_bind {α β : Type} (p : M α) (f : α → M β) :
    Respects p τ → (∀ a, Respects (f a) τ) → Respects (p >>= f) τ := fun hp hf =>
  respects_mono (bind_join_aux p f hp hf) (Summary.join_le (Summary.le_refl _) (Summary.le_refl _))

/-- Sequencing with the join (the shape the generator uses to compute `σ_f`). -/
theorem respects_bind_join {α β : Type} {σ υ : Summary} (p : M α) (f : α → M β) :
    Respects p σ → (∀ a, Respects (f a) υ) → Respects (p >>= f) (σ.join υ) := bind_join_aux p f

/-- The join for branches. -/
theorem respects_ite {α : Type} {σ υ : Summary} (c : Prop) [Decidable c] (p q : M α) :
    Respects p σ → Respects q υ → Respects (if c then p else q) (σ.join υ) := by
  intro hp hq
  split
  · exact respects_mono hp (Summary.le_join_left _ _)
  · exact respects_mono hq (Summary.le_join_right _ _)

theorem respects_dite {α : Type} {σ υ : Summary} (c : Prop) [Decidable c] (p : c → M α) (q : ¬ c → M
    α) :
    (∀ h, Respects (p h) σ) → (∀ h, Respects (q h) υ) → Respects (dite c p q) (σ.join υ) :=
  by
  intro hp hq
  split
  · next h => exact respects_mono (hp h) (Summary.le_join_left _ _)
  · next h => exact respects_mono (hq h) (Summary.le_join_right _ _)

theorem respects_tryCatch {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α) :
    Respects p τ → (∀ e, Respects (h e) τ) → Respects (EStateM.tryCatch p h : M α) τ :=
  by
  intro hp hh s
  have h0 := hp s
  simp only [EStateM.tryCatch]
  revert h0
  cases p s with
  | ok a s₁ => intro h0; exact h0
  | error e s₁ =>
    intro h0
    exact rr_mono (rr_seq h0 rfl (hh e s₁)) (Summary.join_le (Summary.le_refl _) (Summary.le_refl
        _))

/-- Library primitives with no register, EL, exception or memory effect (`choiceState`/`choiceOcc`/
`events` are not summarised). -/
theorem respects_readReg {α : Type} (r : RegisterRef ArmFull.Regs α) : Respects (readReg r : M α) τ
    :=
  fun _ => rr_refl
theorem respects_logEvent (e : Sail.ConcurrencyInterfaceV1.Event) :
    Respects (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit) τ := fun _ =>
        rr_same rfl rfl rfl
theorem respects_occLabel (n : Nat) : Respects (occLabel n : M ChoiceLabel) τ := fun _ =>
    rr_same rfl rfl rfl
theorem respects_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) :
    Respects (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect) τ := fun _ => rr_refl
theorem respects_choose (q : Sail.Primitive) :
    Respects (Sail.ConcurrencyInterfaceV1.PreSail.choose q : M q.reflect) τ := fun _ =>
        rr_same rfl rfl rfl
/-- S1.3 amended by Doug 2026-12-09: a memory read may end in a model error (`readByte` throws
`OutOfMemoryRange` on an absent address), so it is a site rule needing `mayFail`. -/
theorem respects_memRead {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) (h : τ.mayFail = true) :
    Respects (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _) τ := memRead_of_mayFail
        req h

/-- Site rule: an architectural exception of a listed kind. -/
theorem respects_throwUser {α : Type} (e : ArmFull.exception) (h : RaiseKind.of e ∈ τ.raises) :
    Respects (EStateM.throw (.User e) : M α) τ := fun _ => rr_throwUser h

/-- Site rule: any other `Sail.Error` (assert, unreachable, fuel) needs `mayFail`. -/
theorem respects_throwFail {α : Type} (e : Sail.Error ArmFull.exception) (hu : ∀ u, e ≠ .User u)
    (h : τ.mayFail = true) : Respects (EStateM.throw e : M α) τ := fun _ => rr_throwFail hu h

/-- Site rule: a register write is inside the footprint (the side condition is per register, closed
by
unfolding `RegisterRef.set` and `Loc.copy`, as `reg_read_eq` does for `WKeep`). -/
theorem respects_writeReg {α : Type} (r : RegisterRef ArmFull.Regs α) (x : α)
    (hw : ∀ (rs : ArmFull.Regs) (l : Loc), Outside τ.writes l → Agree [l] rs (r.set x rs))
    (hel : τ.elChange = false → ∀ rs : ArmFull.Regs, (r.set x rs).PSTATE.EL = rs.PSTATE.EL) :
    Respects (writeReg r x : M PUnit) τ := fun s => by
  refine ⟨fun l hl => hw s.regs l hl, fun he => hel he s.regs, fun _ _ h => (by cases h), fun _ _ _
      h => (by cases h),
    fun _ => ⟨rfl, rfl⟩⟩

/-- Site rule: a byte write needs a memory-write kind. -/
theorem respects_writeByte (a : Nat) (v : BitVec 8) (h : CallKind.write ∈ τ.calls) :
    Respects (Sail.ConcurrencyInterfaceV1.PreSail.writeByte a v : M PUnit) τ := fun s =>
        ⟨fun l _ => agree_refl, fun _ => rfl, fun _ _ h => (by cases h), fun _ _ _ h =>
        (by cases h),
  fun hm => absurd h (hm CallKind.write (by simp [memWriteKinds]))⟩

/-- Site rule: a callee closed by its own generated lemma. -/
theorem respects_call {α : Type} {σ : Summary} (m : M α) (hm : Respects m σ) (hle : σ.Le τ) :
    Respects m τ := respects_mono hm hle

/-- A target that already allows every exception kind, every model error and memory writes needs no
site
condition except register writes, so `RespectsP τ` is `ClosedCS` outright. (`ClosedCS` has no
register-write
field: like `WKeep`, the property adds its own `writeReg` rule.) -/
theorem respects_closedCS (hr : ∀ k : RaiseKind, k ∈ τ.raises) (hf : τ.mayFail = true)
    (hm : CallKind.write ∈ τ.calls) : ClosedCS (RespectsP τ) := {
  pure := fun a => respects_pure a
  bind := fun p f hp hf => respects_bind p f hp hf
  throw := fun e => by
    cases e with
    | User u => exact respects_throwUser u (hr _)
    | _ => exact respects_throwFail _ (fun _ h => nomatch h) hf
  readReg := fun r => respects_readReg r
  logEvent := fun e => respects_logEvent e
  occLabel := fun n => respects_occLabel n
  chooseAt := fun q l => respects_chooseAt q l
  memRead := fun req => respects_memRead req hf
  writeByte := fun a v => respects_writeByte a v hm
  tryCatch := fun p h hp hh => respects_tryCatch p h hp hh }

end Closure

/-! ## S1.4 Bridge from the spec-program vocabulary -/

section Bridge

open IsaWitness.Std.UserView.LocAlg

/-- A successful step that changes registers only within `σ.writes`, under a summary that allows EL
change,
and keeps memory. -/
theorem rr_okStep {α : Type} {σ : Summary} {s s' : St} {a : α}
    (hr : ∀ l, Outside σ.writes l → Agree [l] s.regs s'.regs) (he : σ.elChange = true)
    (hm : s'.mem = s.mem) (ht : s'.tags = s.tags) : RespectsResult (α := α) σ s (.ok a s') :=
  ⟨hr, (fun h => by rw [he] at h; cases h), (fun _ _ h => by cases h), (fun _ _ _ h => by cases h),
      (fun _ => ⟨hm, ht⟩)⟩

/-- Restoring a footprint disjoint from `l` keeps `l`. -/
theorem agree_restore {l : Loc} {a : Regs} : ∀ (fp : List Loc) (y : Regs),
    (∀ w ∈ fp, w.overlaps l = false) → Agree [l] y (Footprint.restore fp a y)
  | [], _, _ => agree_refl
  | w :: fp, y, h => by
    show Agree [l] y (Footprint.restore fp a (w.copy a y))
    exact agree_trans (Loc.copy_frame w l (h w List.mem_cons_self) a y)
      (agree_restore fp _ (fun w' hw' => h w' (List.mem_cons_of_mem _ hw')))

/-- A framed register update keeps every location outside its footprint. -/
theorem agree_of_frames {fp : List Loc} {g : Regs → Regs} (fr : Footprint.Frames fp g) {l : Loc}
    (h : ∀ w ∈ fp, w.overlaps l = false) (r : Regs) : Agree [l] r (g r) := by
  have h1 : Agree [l] (g r) r := by
    have := agree_restore (a := r) fp (g r) h
    rwa [fr r] at this
  have h2 : AgreeAt l (g r) r := h1 l (List.mem_singleton_self l)
  intro m hm
  simp only [List.mem_singleton] at hm
  subst hm
  exact agreeAt_symm h2

theorem respects_getBind {α : Type} {τ : Summary} (f : St → M α)
    (h : ∀ s, RespectsResult τ s (f s s)) : Respects (get >>= f : M α) τ := fun s => h s

theorem respects_skipSites {τ : Summary} : ∀ ks : List Nat, Respects (skipSites ks) τ
  | [] => respects_pure ()
  | k :: ks => respects_bind _ _ (respects_occLabel k) (fun _ => respects_skipSites ks)

/-- Unfold the head constant of a `Respects m τ` goal's program (a model draw generator). -/
local elab "unfold_head" : tactic => Lean.Elab.Tactic.withMainContext do
  let t ← Lean.instantiateMVars (← Lean.Elab.Tactic.getMainTarget)
  let some m := (if t.isAppOfArity ``Respects 3 then some (t.getArg! 1) else
      none) | Lean.throwError "not Respects"
  let some c := m.getAppFn.constName? | Lean.throwError "no head"
  Lean.Elab.Tactic.evalTactic (← `(tactic| unfold $(Lean.mkIdent c)))

/-- `Unreachable` thrown through `MonadExcept` (empty `range` / pick list). -/
theorem respects_unreachable {α : Type} {τ : Summary} (hf : τ.mayFail = true) :
    Respects (throw Sail.Error.Unreachable : M α) τ :=
  respects_throwFail _ (by intro u h; cases h) hf

/-- Closure steps for draw generators, at reducible transparency (cheap to fail); `unfold_head`
exposes the
next generator, draw primitive or `internal_pick_at`. -/
local macro "draw_close" hf:term : tactic => `(tactic| repeat' first
  | with_reducible exact respects_pure _
  | with_reducible exact respects_chooseAt _ _
  | with_reducible exact respects_unreachable $hf
  | with_reducible refine respects_bind _ _ ?_ (fun _ => ?_)
  | (exfalso; contradiction)
  | split
  | exact respects_chooseAt _ _
  | exact respects_pure _
  | exact respects_unreachable $hf
  | unfold_head
  | refine respects_bind _ _ ?_ (fun _ => ?_))

end Bridge

end IsaWitness.Std.SummaryPhase0
