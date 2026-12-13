/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.Summary.Gen.Defs
import IsaWitness.ModelIface.Core.P.Model.Summary.Gen.Defs
public import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws
import IsaWitness.ModelIface.Core.P.Model.Summary.Laws.Core
public import IsaWitness.ModelIface.Core.P.Model.Closure.Core
public import IsaWitness.ModelIface.Core.P.Model.LocFrame.Copy
public meta import Lean

@[expose] public noncomputable section

/-!
# Effect summaries (S2): the generator

`#sum_gen root` proves, for every monadic `ArmFull.Functions` definition `f` reachable from `root`
(callees first,
the order of `#prop_gen`), a summary `Auto.sig.f : Summary` and a lemma `Auto.ok.f : ∀ xs, RespectsP
sig.f (f xs)`.

* **Summary pass** (meta, no proof): `sig.f` is computed from `f`'s body: the locations of every
register write,
  the exception kinds it names, model-error sources, memory writes, and the summaries of its
  callees.
* **Proof pass**: the closure rules below, one per construct the translation emits. A site rule's
side condition
  (a membership in `sig.f`'s lists or a callee's `Le`) is closed by `decide`. A callee is closed by
  its own lemma
  and `Le`, never by its body.
* Functions that take a register reference as an argument (the field setters `_set_*`) get no lemma.
They are
  inlined at each call, where the reference is a concrete register.

Early-return blocks (`PreSailME.run`) are v1-conservative: their target allows every raise kind and
model errors.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

set_option Elab.async false

namespace IsaWitness.Std.SummaryPhase0.Gen
set_option autoImplicit false

open IsaWitness.Std IsaWitness.Std.SummaryPhase0
open IsaWitness.Std.Kit.Closure (St M)

theorem allMem_nil {α : Type} {W : List α} : ∀ l ∈ ([] : List α), l ∈ W := by
  intro l hl; cases hl

theorem allMem_cons {α : Type} {a : α} {L W : List α} (h : a ∈ W) (t : ∀ l ∈ L, l ∈ W) : ∀ l ∈ a ::
    L, l ∈ W := by
  intro l hl
  cases hl with
  | head => exact h
  | tail _ hl => exact t l hl

theorem le_of {σ τ : Summary} (hw : ∀ l ∈ σ.writes, l ∈ τ.writes) (he : σ.elChange = true →
    τ.elChange = true)
    (hr : ∀ k ∈ σ.raises, k ∈ τ.raises) (hc : ∀ c ∈ σ.calls, c ∈ τ.calls)
    (hm : σ.mayFail = true → τ.mayFail = true) : σ.Le τ := ⟨hw, he, hr, hc, hm⟩

section Rules
variable {τ : Summary}

theorem adm_of_error {α : Type} {s s₁ : St} {e : Sail.Error ArmFull.exception}
    (h : RespectsResult (α := α) τ s (.error e s₁)) : Admissible τ e := by
  obtain ⟨_, _, h3, h4, _⟩ := h
  cases e with
  | User u => exact h3 u s₁ rfl
  | _ =>
    show τ.mayFail = true
    cases hm : τ.mayFail
    · obtain ⟨u, hu⟩ := h4 hm _ s₁ rfl
      cases hu
    · rfl

theorem pureG {α : Type} (a : α) : RespectsP τ (pure a : M α) := respects_pure a

theorem bindG {α β : Type} (p : M α) (f : α → M β) (hp : RespectsP τ p) (hf : ∀ a, RespectsP τ (f
    a)) :
    RespectsP τ (p >>= f) := respects_bind p f hp hf

theorem readRegG {α : Type} (r : RegisterRef ArmFull.Regs α) : RespectsP τ (readReg r : M α) :=
    respects_readReg r
theorem logEventG (e : Sail.ConcurrencyInterfaceV1.Event) :
    RespectsP τ (Sail.ConcurrencyInterfaceV1.PreSail.logEvent e : M Unit) := respects_logEvent e
theorem occLabelG (n : Nat) : RespectsP τ (occLabel n : M ChoiceLabel) := respects_occLabel n
theorem chooseAtG (q : Sail.Primitive) (l : ChoiceLabel) :
    RespectsP τ (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt q l : M q.reflect) :=
        respects_chooseAt q l
theorem chooseG (q : Sail.Primitive) :
    RespectsP τ (Sail.ConcurrencyInterfaceV1.PreSail.choose q : M q.reflect) := respects_choose q
theorem memReadG {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_read_request n vasize (BitVec pa_size) ts Arch.arch_ak) (h : τ.mayFail = true) :
    RespectsP τ (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read req : M _) := respects_memRead
        req h
theorem writeByteG (a : Nat) (v : BitVec 8) (h : CallKind.write ∈ τ.calls) :
    RespectsP τ (Sail.ConcurrencyInterfaceV1.PreSail.writeByte a v : M PUnit) := respects_writeByte
        a v h
theorem throwUserG {α : Type} (e : ArmFull.exception) (h : RaiseKind.of e ∈ τ.raises) :
    RespectsP τ (EStateM.throw (.User e) : M α) := respects_throwUser e h
theorem throwFailG {α : Type} (e : Sail.Error ArmFull.exception) (hu : ∀ u, e ≠ .User u) (h :
    τ.mayFail = true) :
    RespectsP τ (EStateM.throw e : M α) := respects_throwFail e hu h
theorem throwAdmG {α : Type} (e : Sail.Error ArmFull.exception) (h : Admissible τ e) :
    RespectsP τ (EStateM.throw e : M α) := by
  cases e with
  | User u => exact throwUserG u h
  | _ => exact throwFailG _ (fun _ hx => by cases hx) h

theorem armThrowG {α : Type} (e : ArmFull.exception) (h : RaiseKind.of e ∈ τ.raises) :
    RespectsP τ (ArmFull.sailThrow e : M α) := throwUserG e h

theorem callG {α : Type} {σ : Summary} (m : M α) (hm : RespectsP σ m) (hle : σ.Le τ) : RespectsP τ m
    :=
  respects_call m hm hle

/-- A register write whose new register file equals copying the locations `L` from it: it frames
outside
`τ.writes` when `L ⊆ τ.writes`. -/
theorem writeRegG {α : Type} (r : RegisterRef ArmFull.Regs α) (x : α) (L : List Loc) (hL : ∀ l ∈ L,
    l ∈ τ.writes)
    (heq : ∀ rs, r.set x rs = L.foldr (fun l acc => l.copy (r.set x rs) acc) rs)
    (hel : τ.elChange = false → ∀ rs : ArmFull.Regs, (r.set x rs).PSTATE.EL = rs.PSTATE.EL) :
    RespectsP τ (writeReg r x : M PUnit) := by
  refine respects_writeReg r x (fun rs l hl => ?_) hel
  rw [heq rs]
  clear heq
  generalize r.set x rs = src
  induction L with
  | nil => exact agree_refl
  | cons l₁ rest ih =>
    have h₁ : l₁.overlaps l = false := hl l₁ (hL l₁ (List.mem_cons_self ..))
    exact agree_trans (ih (fun l' hl' => hL l' (List.mem_cons_of_mem _ hl')))
      (Loc.copy_frame l₁ l h₁ _ _)

/-- A GPR write is its own copy: copying GPR `i` from the written file into the old one gives the
written
file. This is the frame equation `writeRegG` needs for `Regs.ref_gpr` (not `rfl`: it reads through
`Vector.set`/`getElem`). -/
theorem gpr_copy_set (i : Nat) (h : i < 31) (x : BitVec 64) (rs : ArmFull.Regs) :
    (ArmFull.Regs.ref_gpr i h).set x rs =
      (Loc.gpr ⟨i, h⟩).copy ((ArmFull.Regs.ref_gpr i h).set x rs) rs := by
  simp only [Loc.copy, ArmFull.Regs.ref_gpr, Fin.getElem_fin, Vector.getElem_set_self]

/-- A whole `PSTATE` write is the copy of its 29 locations (NZCV and the 28 other fields cover
`ProcState`), in
the order `regLocs` lists them. -/
theorem pstate_copy_set (w : ArmFull.ProcState) (rs : ArmFull.Regs) :
    ArmFull.Register.PSTATE.set w rs =
      ([.nzcv, .pstate .D, .pstate .A, .pstate .I, .pstate .F, .pstate .EXLOCK, .pstate .PAN,
          .pstate .UAO, .pstate .DIT,
         .pstate .TCO, .pstate .PM, .pstate .PPEND, .pstate .BTYPE, .pstate .ZA, .pstate .SM,
             .pstate .ALLINT, .pstate .SS,
         .pstate .IL, .pstate .EL, .pstate .nRW, .pstate .SP, .pstate .Q, .pstate .GE, .pstate
             .SSBS, .pstate .IT, .pstate .J,
         .pstate .T, .pstate .E, .pstate .M] : List Loc).foldr
        (fun l acc => l.copy (ArmFull.Register.PSTATE.set w rs) acc) rs := by
  simp only [List.foldr, Loc.copy, ArmFull.Register.PSTATE, PField.set, PField.get]

/-! Whole-vector writes of `_P` / `_Z`: the copy of every lane. -/

theorem vecFoldr_get {α : Type} {n : Nat} (v w : Vector α n) (L : List (Fin n)) (j : Fin n) :
    (L.foldr (fun i acc => acc.set i v[i]) w)[j] = if j ∈ L then v[j] else w[j] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.foldr, Fin.getElem_fin, Vector.getElem_set, List.mem_cons] at ih ⊢
    by_cases h : a = j
    · subst h; simp
    · have h' : (a : Nat) ≠ j := fun e => h (Fin.ext e)
      simp [h', ih, Ne.symm h]

theorem vecFoldr_all {α : Type} {n : Nat} (v w : Vector α n) :
    (List.finRange n).foldr (fun i acc => acc.set i v[i]) w = v := by
  apply Vector.ext; intro j hj
  have := vecFoldr_get v w (List.finRange n) ⟨j, hj⟩
  simpa [List.mem_finRange] using this

theorem copyP_foldr (src rs : ArmFull.Regs) (L : List (Fin 16)) :
    (L.map Loc.p).foldr (fun l acc => l.copy src acc) rs =
      { rs with _P := L.foldr (fun (i : Fin 16) acc => acc.set i src._P[i]) rs._P } := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.map_cons, List.foldr_cons, ih]; rfl

theorem copyZ_foldr (src rs : ArmFull.Regs) (L : List (Fin 32)) :
    (L.map Loc.z).foldr (fun l acc => l.copy src acc) rs =
      { rs with _Z := L.foldr (fun (i : Fin 32) acc => acc.set i src._Z[i]) rs._Z } := by
  induction L with
  | nil => rfl
  | cons a L ih => rw [List.map_cons, List.foldr_cons, ih]; rfl

theorem p_copy_set (v : Vector (BitVec 256) 16) (rs : ArmFull.Regs) :
    ArmFull.Register._P.set v rs =
      [Loc.p 0, Loc.p 1, Loc.p 2, Loc.p 3, Loc.p 4, Loc.p 5, Loc.p 6, Loc.p 7, Loc.p 8, Loc.p 9,
          Loc.p 10, Loc.p 11, Loc.p 12, Loc.p 13, Loc.p 14, Loc.p 15].foldr (fun l acc =>
          l.copy (ArmFull.Register._P.set v rs) acc) rs := by
  rw [show [Loc.p 0, Loc.p 1, Loc.p 2, Loc.p 3, Loc.p 4, Loc.p 5, Loc.p 6, Loc.p 7, Loc.p 8, Loc.p
      9, Loc.p 10, Loc.p 11, Loc.p 12, Loc.p 13, Loc.p 14, Loc.p 15] = (List.finRange 16).map Loc.p
      from by decide, copyP_foldr]
  simp only [ArmFull.Register._P, vecFoldr_all]

theorem z_copy_set (v : Vector (BitVec 2048) 32) (rs : ArmFull.Regs) :
    ArmFull.Register._Z.set v rs =
      [Loc.z 0, Loc.z 1, Loc.z 2, Loc.z 3, Loc.z 4, Loc.z 5, Loc.z 6, Loc.z 7, Loc.z 8, Loc.z 9,
          Loc.z 10, Loc.z 11, Loc.z 12, Loc.z 13, Loc.z 14, Loc.z 15, Loc.z 16, Loc.z 17, Loc.z 18,
          Loc.z 19, Loc.z 20, Loc.z 21, Loc.z 22, Loc.z 23, Loc.z 24, Loc.z 25, Loc.z 26, Loc.z 27,
          Loc.z 28, Loc.z 29, Loc.z 30, Loc.z 31].foldr (fun l acc =>
          l.copy (ArmFull.Register._Z.set v rs) acc) rs := by
  rw [show [Loc.z 0, Loc.z 1, Loc.z 2, Loc.z 3, Loc.z 4, Loc.z 5, Loc.z 6, Loc.z 7, Loc.z 8, Loc.z
      9, Loc.z 10, Loc.z 11, Loc.z 12, Loc.z 13, Loc.z 14, Loc.z 15, Loc.z 16, Loc.z 17, Loc.z 18,
      Loc.z 19, Loc.z 20, Loc.z 21, Loc.z 22, Loc.z 23, Loc.z 24, Loc.z 25, Loc.z 26, Loc.z 27,
      Loc.z 28, Loc.z 29, Loc.z 30, Loc.z 31] = (List.finRange 32).map Loc.z from by decide,
      copyZ_foldr]
  simp only [ArmFull.Register._Z, vecFoldr_all]

theorem tryCatchG {α : Type} (p : M α) (h : Sail.Error ArmFull.exception → M α) (hp : RespectsP τ p)
    (hh : ∀ e, Admissible τ e → RespectsP τ (h e)) : RespectsP τ (EStateM.tryCatch p h : M α) := by
  intro s
  have h0 := hp s
  simp only [EStateM.tryCatch]
  revert h0
  cases p s with
  | ok a s₁ => intro h0; exact h0
  | error e s₁ =>
    intro h0
    exact rr_mono (rr_seq h0 rfl (hh e (adm_of_error h0) s₁))
      (Summary.join_le (Summary.le_refl _) (Summary.le_refl _))

theorem sailTryCatchG {α : Type} (p : M α) (h : ArmFull.exception → M α) (hp : RespectsP τ p)
    (hh : ∀ u, RaiseKind.of u ∈ τ.raises → RespectsP τ (h u)) :
    RespectsP τ (Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch p h : M α) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch
  refine tryCatchG _ _ hp (fun e he => ?_)
  cases e with
  | User u => exact hh u he
  | _ => exact throwAdmG _ he

theorem armTryCatchG {α : Type} (p : M α) (h : ArmFull.exception → M α) (hp : RespectsP τ p)
    (hh : ∀ u, RaiseKind.of u ∈ τ.raises → RespectsP τ (h u)) : RespectsP τ (ArmFull.sailTryCatch p
        h : M α) := by
  unfold ArmFull.sailTryCatch
  exact sailTryCatchG p h hp hh

theorem natFixG {α : Sort _} {β : Type} (h : α → Nat)
    (F : (x : α) → ((y : α) → InvImage (· < ·) h y x → M β) → M β)
    (hF : ∀ x (rec : (y : α) → InvImage (· < ·) h y x → M β), (∀ y hy, RespectsP τ (rec y hy)) →
      RespectsP τ (F x rec)) (x : α) :
    RespectsP τ (WellFounded.Nat.fix (motive := fun _ => M β) h F x) := by
  suffices H : ∀ n x, h x < n → RespectsP τ (WellFounded.Nat.fix (motive := fun _ => M β) h F x)
      from
    H _ x (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro x hx; exact absurd hx (Nat.not_lt_zero _)
  | succ n ih =>
    intro x hx
    rw [WellFounded.Nat.fix_eq]
    exact hF x _ (fun y hy => ih y (Nat.lt_of_lt_of_le hy (Nat.le_of_lt_succ hx)))

theorem iteG {α : Type} (c : Prop) {inst : Decidable c} (p q : M α) (hp : RespectsP τ p) (hq :
    RespectsP τ q) :
    RespectsP τ (@ite _ c inst p q) := by
  split
  · exact hp
  · exact hq

theorem diteG {α : Type} (c : Prop) {inst : Decidable c} (p : c → M α) (q : ¬ c → M α)
    (hp : ∀ h, RespectsP τ (p h)) (hq : ∀ h, RespectsP τ (q h)) : RespectsP τ (@dite _ c inst p q)
        := by
  split
  · next h => exact hp h
  · next h => exact hq h

theorem mapG {α β : Type} (f : α → β) (p : M α) (hp : RespectsP τ p) : RespectsP τ (f <$> p) := by
  have : (f <$> p) = (p >>= fun a => pure (f a)) := rfl
  rw [this]
  exact bindG _ _ hp (fun _ => pureG _)

theorem ndrecG {γ β : Type} {a b : γ} (m : M β) (h : b = a) (hm : RespectsP τ m) :
    RespectsP τ (@Eq.ndrec_symm γ a (fun _ => M β) m b h) := by
  subst h; exact hm

/-! ### ExceptT (early-return blocks), stated on `ExceptT.run` -/

theorem bindE {ε α β : Type} (x : ExceptT ε M α) (f : α → ExceptT ε M β) (hx : RespectsP τ x.run)
    (hf : ∀ a, RespectsP τ (f a).run) : RespectsP τ (x >>= f).run := by
  show RespectsP τ (x.run >>= ExceptT.bindCont f)
  refine bindG _ _ hx (fun r => ?_)
  cases r with
  | error e => exact pureG _
  | ok a => exact hf a

theorem pureE {ε α : Type} (a : α) : RespectsP τ (pure a : ExceptT ε M α).run := pureG _
theorem throwE {ε α : Type} (e : ε) : RespectsP τ (throw e : ExceptT ε M α).run := pureG _
theorem liftE {ε α : Type} (m : M α) (hm : RespectsP τ m) : RespectsP τ (ExceptT.lift m : ExceptT ε
    M α).run :=
  mapG _ _ hm
theorem monadLiftE {ε α : Type} (m : M α) (hm : RespectsP τ m) :
    RespectsP τ (monadLift m : ExceptT ε M α).run := mapG _ _ hm

theorem iteE {ε α : Type} (c : Prop) {inst : Decidable c} (p q : ExceptT ε M α) (hp : RespectsP τ
    p.run)
    (hq : RespectsP τ q.run) : RespectsP τ (@ite _ c inst p q).run := by
  split
  · exact hp
  · exact hq

theorem diteE {ε α : Type} (c : Prop) {inst : Decidable c} (p : c → ExceptT ε M α) (q : ¬ c →
    ExceptT ε M α)
    (hp : ∀ h, RespectsP τ (p h).run) (hq : ∀ h, RespectsP τ (q h).run) : RespectsP τ (@dite _ c
        inst p q).run := by
  split
  · next h => exact hp h
  · next h => exact hq h

theorem mapE {ε α β : Type} (f : α → β) (x : ExceptT ε M α) (hx : RespectsP τ x.run) :
    RespectsP τ (f <$> x).run := by
  show RespectsP τ (ExceptT.map f x).run
  simp only [ExceptT.map, ExceptT.run_mk]
  refine bindG _ _ hx (fun r => ?_)
  cases r <;> exact pureG _

/-- v1-conservative: an early-return block rethrows whatever it caught, so the target allows
  everything. -/
theorem runME {α : Type} (m : PreSailME ArmFull.Regs oracleChoiceSource ArmFull.exception α α)
    (hm : RespectsP τ m.run) (hr : ∀ k : RaiseKind, k ∈ τ.raises) (hf : τ.mayFail = true) :
    RespectsP τ (Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run m) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run
  refine bindG _ _ hm (fun r => ?_)
  rcases r with (e | e) | e
  · exact throwAdmG _ (by cases e <;> first | exact hr _ | exact hf)
  · exact pureG _
  · exact pureG _

theorem runSME {α : Type} (m : ArmFull.SailME α α) (hm : RespectsP τ (ExceptT.run m))
    (hr : ∀ k : RaiseKind, k ∈ τ.raises) (hf : τ.mayFail = true) : RespectsP τ (ArmFull.SailME.run
        m) := by
  unfold ArmFull.SailME.run
  exact runME m hm hr hf

theorem throwSME {ε α : Type} (e : ε) : RespectsP τ (ExceptT.run (ArmFull.SailME.throw e :
    ArmFull.SailME ε α)) := by
  unfold ArmFull.SailME.throw Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw
  exact pureG _

theorem sailTryCatchE {β α : Type} (p : ExceptT β M α) (h : ArmFull.exception → ExceptT β M α)
    (hp : RespectsP τ p.run) (hh : ∀ u, RaiseKind.of u ∈ τ.raises → RespectsP τ (h u).run) :
    RespectsP τ (Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatchE p h).run := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatchE
  refine tryCatchG _ _ hp (fun e he => ?_)
  cases e with
  | User u => exact hh u he
  | _ => exact throwAdmG _ he

/-! ### Library functions -/

theorem assertG (b : Bool) (msg : String) (hf : τ.mayFail = true) :
    RespectsP τ (Sail.ConcurrencyInterfaceV1.PreSail.assert b msg : M Unit) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.assert
  cases b
  · exact throwFailG _ (fun _ h => by cases h) hf
  · exact pureG _

theorem pickG {α : Type} (l : ChoiceLabel) (xs : List α) (hf : τ.mayFail = true) :
    RespectsP τ (Sail.ConcurrencyInterfaceV1.PreSail.internal_pick_at l xs : M α) := by
  cases xs with
  | nil => exact throwFailG _ (fun _ h => by cases h) hf
  | cons a rest =>
    show RespectsP τ (Sail.ConcurrencyInterfaceV1.PreSail.chooseAt (.fin rest.length) l >>= fun
        idx =>
      pure ((a :: rest).get idx))
    exact bindG _ _ (chooseAtG _ _) (fun _ => pureG _)

theorem rangeG (l : ChoiceLabel) (lo hi : Int) (hf : τ.mayFail = true) :
    RespectsP τ (Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at l lo hi : M Int) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.undefined_range_at
  refine iteG _ _ _ ?_ (throwFailG _ (fun _ h => by cases h) hf)
  exact bindG _ _ (chooseAtG _ _) (fun _ => pureG _)

theorem forMG {β : Type} (l : List β) (f : β → M PUnit) (hf : ∀ b, RespectsP τ (f b)) :
    RespectsP τ (List.forM l f) := by
  induction l with
  | nil => exact pureG _
  | cons b bs ih => exact bindG _ _ (hf b) (fun _ => ih)

theorem writeBytesG (n a : Nat) (v : BitVec (8 * n)) (hw : CallKind.write ∈ τ.calls) :
    RespectsP τ (Sail.ConcurrencyInterfaceV1.PreSail.writeBytes a v : M Bool) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.writeBytes
  exact bindG _ _ (forMG _ _ (fun _ => writeByteG _ _ hw)) (fun _ => pureG _)

theorem memWriteG {n vasize pa_size : Nat} {ts : Type}
    (req : Mem_write_request n vasize (BitVec pa_size) ts Arch.arch_ak) (hw : CallKind.write ∈
        τ.calls) :
    RespectsP τ (Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_write req : M _) := by
  unfold Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_write
  refine bindG _ _ (logEventG _) (fun _ => ?_)
  dsimp only
  split
  · exact bindG _ _ (writeBytesG _ _ _ hw) (fun _ => pureG _)
  · exact bindG _ _ (pureG _) (fun _ => pureG _)

/-! ### Loops -/

theorem forInListG {σ β : Type} (l : List σ) (b : β) (f : σ → β → M (ForInStep β))
    (hf : ∀ a b, RespectsP τ (f a b)) : RespectsP τ (forIn l b f) := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact pureG _
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine bindG _ _ (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact pureG _
    | yield b' => exact ih b'

theorem forInListE {ε σ β : Type} (l : List σ) (b : β) (f : σ → β → ExceptT ε M (ForInStep β))
    (hf : ∀ a b, RespectsP τ (f a b).run) : RespectsP τ (forIn l b f).run := by
  induction l generalizing b with
  | nil => simp only [List.forIn_nil]; exact pureE _
  | cons a rest ih =>
    rw [List.forIn_cons]
    refine bindE _ _ (hf a b) (fun r => ?_)
    cases r with
    | done b' => exact pureE _
    | yield b' => exact ih b'

theorem intLoopG {β : Type} (range : IntRange) (f : (i : Int) → i ∈ range → β → M (ForInStep β))
    (hf : ∀ i h b, RespectsP τ (f i h b)) (b : β) (i : Int) (hs : (i - range.start) % range.step =
        0) :
    RespectsP τ (IntRange.forIn'.loop range f b i hs) := by
  induction b, i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs hmem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true hmem)]
    refine bindG _ _ (hf _ _ _) (fun r => ?_)
    cases r with
    | done b' => exact pureG _
    | yield b' => exact ih b'
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false hmem)]; exact pureG _

theorem intLoopE {ε β : Type} (range : IntRange) (f : (i : Int) → i ∈ range → β → ExceptT ε M
    (ForInStep β))
    (hf : ∀ i h b, RespectsP τ (f i h b).run) (b : β) (i : Int) (hs : (i - range.start) % range.step
        = 0) :
    RespectsP τ (IntRange.forIn'.loop range f b i hs).run := by
  induction b, i, hs using IntRange.forIn'.loop.induct range with
  | case1 b i hs hmem ih =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_left_of_eq_true (eq_true hmem)]
    refine bindE _ _ (hf _ _ _) (fun r => ?_)
    cases r with
    | done b' => exact pureE _
    | yield b' => exact ih b'
  | case2 b i hs hmem =>
    rw [IntRange.forIn'.loop.eq_1, dite_eq_right_of_eq_false (eq_false hmem)]; exact pureE _

theorem forInIntG {β : Type} (r : IntRange) (b : β) (f : Int → β → M (ForInStep β))
    (hf : ∀ a b, RespectsP τ (f a b)) : RespectsP τ (forIn r b f) := by
  show RespectsP τ (IntRange.forIn' r b (fun a _ c => f a c))
  unfold IntRange.forIn'
  exact intLoopG _ _ (fun i _ c => hf i c) _ _ _

theorem forInIntE {ε β : Type} (r : IntRange) (b : β) (f : Int → β → ExceptT ε M (ForInStep β))
    (hf : ∀ a b, RespectsP τ (f a b).run) : RespectsP τ (forIn r b f).run := by
  show RespectsP τ (IntRange.forIn' r b (fun a _ c => f a c)).run
  unfold IntRange.forIn'
  exact intLoopE _ _ (fun i _ c => hf i c) _ _ _

theorem realG {R : Type} [SailReal R] (l : ChoiceLabel) : RespectsP τ (ArmFull.undefined_real_at (R
    := R) l () : M R) := by
  unfold ArmFull.undefined_real_at Sail.ConcurrencyInterfaceV1.PreSail.undefined_int_at
    Sail.ConcurrencyInterfaceV1.PreSail.undefined_nat_at
  exact bindG _ _ (chooseAtG _ _) (fun _ => bindG _ _ (chooseAtG _ _) (fun _ => pureG _))

theorem sqrtG {R : Type} [SailReal R] (x : R) (hf : τ.mayFail = true) : RespectsP τ
    (ArmFull.sqrt_real x : M R) := by
  unfold ArmFull.sqrt_real
  split
  · exact pureG _
  · exact throwFailG _ (fun _ h => by cases h) hf

theorem fuelOutG {α : Type} (hf : τ.mayFail = true) : RespectsP τ (ArmFull.loopFuelExhausted () : M
    α) := by
  unfold ArmFull.loopFuelExhausted; exact throwFailG _ (fun _ h => by cases h) hf

theorem untilG {α : Type} (fuel : Nat) (cond : α → M Bool) (init : α) (f : α → M α)
    (hc : ∀ a, RespectsP τ (cond a)) (hf : ∀ a, RespectsP τ (f a)) (hm : τ.mayFail = true) :
    RespectsP τ (ArmFull.sailUntilFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact fuelOutG hm
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact bindG _ _ (hf _) (fun x => bindG _ _ (hc x) (fun _ => iteG _ _ _ (pureG _) (ih _)))

theorem untilE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε M Bool) (init : α) (f : α → ExceptT ε
    M α)
    (hc : ∀ a, RespectsP τ (cond a).run) (hf : ∀ a, RespectsP τ (f a).run) (hm : τ.mayFail = true) :
    RespectsP τ (ArmFull.sailUntilFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailUntilFuelM]; exact monadLiftE _ (fuelOutG hm)
  | succ n ih =>
    rw [ArmFull.sailUntilFuelM]
    exact bindE _ _ (hf _) (fun x => bindE _ _ (hc x) (fun _ => iteE _ _ _ (pureE _) (ih _)))

theorem whileG {α : Type} (fuel : Nat) (cond : α → M Bool) (init : α) (f : α → M α)
    (hc : ∀ a, RespectsP τ (cond a)) (hf : ∀ a, RespectsP τ (f a)) (hm : τ.mayFail = true) :
    RespectsP τ (ArmFull.sailWhileFuelM fuel cond init f) := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact fuelOutG hm
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact bindG _ _ (hc _) (fun _ => iteG _ _ _ (bindG _ _ (hf _) (fun y => ih y)) (pureG _))

theorem whileE {ε α : Type} (fuel : Nat) (cond : α → ExceptT ε M Bool) (init : α) (f : α → ExceptT ε
    M α)
    (hc : ∀ a, RespectsP τ (cond a).run) (hf : ∀ a, RespectsP τ (f a).run) (hm : τ.mayFail = true) :
    RespectsP τ (ArmFull.sailWhileFuelM fuel cond init f).run := by
  induction fuel generalizing init with
  | zero => rw [ArmFull.sailWhileFuelM]; exact monadLiftE _ (fuelOutG hm)
  | succ n ih =>
    rw [ArmFull.sailWhileFuelM]
    exact bindE _ _ (hc _) (fun _ => iteE _ _ _ (bindE _ _ (hf _) (fun y => ih y)) (pureE _))

end Rules

/-! ## Summary pass (meta) -/

open Lean Meta Elab Term Command Tactic

/-- A proof of `∀ l ∈ L, l ∈ W` for list literals, built from each element's index in `W` (no
decision
procedure: `List.Mem.tail`^j `List.Mem.head`). `none` if an element of `L` is not syntactically in
`W`. -/
meta def allMemProof (α : Expr) (L W : Array Expr) : MetaM (Option Expr) := do
  -- suffixes of `W` as shared list literals
  let mut suff : Array Expr := Array.replicate (W.size + 1) (mkApp (Lean.mkConst ``List.nil [0]) α)
  for k' in [0:W.size] do
    let k := W.size - 1 - k'
    suff := suff.set! k (mkApp3 (Lean.mkConst ``List.cons [0]) α W[k]! suff[k+1]!)
  let memAt (j : Nat) : Expr := Id.run do
    let mut pf := mkApp3 (Lean.mkConst ``List.Mem.head [0]) α W[j]! suff[j+1]!
    let mut k := j
    while k > 0 do
      k := k - 1
      pf := mkApp5 (Lean.mkConst ``List.Mem.tail [0]) α W[j]! W[k]! suff[k+1]! pf
    return pf
  let Wl := suff[0]!
  let mut acc := mkApp2 (Lean.mkConst ``allMem_nil) α Wl
  let mut Ltail := mkApp (Lean.mkConst ``List.nil [0]) α
  for i' in [0:L.size] do
    let i := L.size - 1 - i'
    let some j := W.findIdx? (· == L[i]!) | return none
    acc := mkAppN (Lean.mkConst ``allMem_cons) #[α, L[i]!, Ltail, Wl, memAt j, acc]
    Ltail := mkApp3 (Lean.mkConst ``List.cons [0]) α L[i]! Ltail
  return some acc

/-- `σ.Le τ` for two generated summary constants: the writes part by `allMemProof`, the rest by
  `decide`. -/
meta def leProof (σc τc : Name) : TacticM Expr := do
  let σd ← readSig σc
  let τd ← readSig τc
  let some hw ← allMemProof (Lean.mkConst ``Loc) σd.writes
      τd.writes | throwError "le: writes not included"
  let σe := Lean.mkConst σc
  let τe := Lean.mkConst τc
  let ty := mkApp2 (Lean.mkConst ``le_of) σe τe
  let fty ← inferType (mkApp ty hw)
  -- the remaining four premises: small (flags; raise and call kinds), closed by `decide`
  let .forallE _ heT b1 _ := fty | throwError "le: shape"
  let he ← mkFreshExprMVar heT
  let .forallE _ hrT b2 _ := b1.instantiate1 he | throwError "le: shape"
  let hr ← mkFreshExprMVar hrT
  let .forallE _ hcT b3 _ := b2.instantiate1 hr | throwError "le: shape"
  let hc ← mkFreshExprMVar hcT
  let .forallE _ hmT _ _ := b3.instantiate1 hc | throwError "le: shape"
  let hm ← mkFreshExprMVar hmT
  for m in [he, hr, hc, hm] do
    let [] ← Lean.Elab.Tactic.run m.mvarId! (evalTactic (← `(tactic|
        decide))) | throwError "le: side"
  instantiateMVars (mkAppN ty #[hw, he, hr, hc, hm])

/-- `pure a` closed by `pureG` at the goal's own type arguments (as `ev_pure`). -/
elab "sum_pure" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``RespectsP 3 do throwError "not a RespectsP goal"
  let p := t.getArg! 2
  unless p.isAppOfArity ``Pure.pure 4 do throwError "not pure"
  g.assign (mkAppN (Lean.mkConst ``pureG) #[t.getArg! 0, p.getArg! 2, p.getArg! 3])
  replaceMainGoal []

/-- A call `g xs` of a function with a generated lemma: `callG (g xs) (ok.g xs) le`, with `le :
sig.g.Le τ`
taken from the context when present, else proved by `decide`. -/
elab "sum_known" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``RespectsP 3 do throwError "not a RespectsP goal"
  let τ := t.getArg! 0
  let p := t.getArg! 2
  let some n := p.getAppFn.constName? | throwError "no head"
  let lem := okName autoPfx n
  unless (← getEnv).contains lem do throwError "no lemma for {n}"
  let pf := mkAppN (Lean.mkConst lem p.getAppFn.constLevels!) p.getAppArgs
  let sig := Lean.mkConst (sigName autoPfx n)
  let leTy := mkApp2 (Lean.mkConst ``Summary.Le) sig τ
  let mut hle? : Option Expr := none
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type) == leTy then hle? := some d.toExpr; break
  let hle ← match hle? with
    | some h => pure h
    | none => do
      match τ.constName? with
      | some τc => leProof (sigName autoPfx n) τc
      | none =>
        let m ← mkFreshExprMVar leTy
        let [] ← Lean.Elab.Tactic.run m.mvarId! (evalTactic (← `(tactic|
            (refine le_of ?_ ?_ ?_ ?_ ?_ <;> decide))))
          | throwError "le: components left goals"
        pure m
  let call := mkAppN (Lean.mkConst ``callG) #[τ, t.getArg! 1, sig, p, pf, hle]
  unless ← isDefEq (← inferType call) t do throwError "sum_known: type mismatch for {n}"
  g.assign call
  replaceMainGoal []

/-- A register write `writeReg r x` (any of the write heads): `writeRegG` with `r`'s canonical
  locations. -/
elab "sum_wr" : tactic => withMainContext do
  let g ← getMainGoal
  let t ← instantiateMVars (← g.getType)
  unless t.isAppOfArity ``RespectsP 3 do throwError "not a RespectsP goal"
  let p := t.getArg! 2
  let some h := p.getAppFn.constName? | throwError "no head"
  unless writeHeads.contains h do throwError "not a register write"
  let args := p.getAppArgs
  let r := args[args.size - 2]!
  let x := args[args.size - 1]!
  let ls ← regLocs r
  let L ← mkListLit (Lean.mkConst ``Loc) ls.toList
  let α ← inferType x
  let head := mkAppN (Lean.mkConst ``writeRegG) #[t.getArg! 0, α, r, x, L]
  let gs ← g.apply head
  -- the three side goals, in order: `hL` (membership), `heq` (frame equation), `hel` (EL)
  let [gL, gEq, gEl] := gs | throwError "sum_wr: unexpected goals"
  let τd ← match (t.getArg! 0).constName? with
    | some c => pure (some (← readSig c))
    | none => pure none
  let mut rest := []
  match τd with
  | some d =>
    match ← allMemProof (Lean.mkConst ``Loc) ls d.writes with
    | some pf => unless ← isDefEq (mkMVar gL) pf do throwError "sum_wr: membership mismatch"
    | none => rest := rest ++ (← Lean.Elab.Tactic.run gL (evalTactic (← `(tactic| decide))))
  | none => rest := rest ++ (← Lean.Elab.Tactic.run gL (evalTactic (← `(tactic| decide))))
  let tEq ← `(tactic| first
      | (intro rs; exact gpr_copy_set _ _ _ rs)
      | (intro rs; exact pstate_copy_set _ rs)
      | (intro rs; exact p_copy_set _ rs)
      | (intro rs; exact z_copy_set _ rs)
      | (intro _; rfl))
  rest := rest ++ (← Lean.Elab.Tactic.run gEq (evalTactic tEq))
  let tEl ← `(tactic| first
      | (intro h; exact absurd h (by decide))
      | (intro _ _; rfl))
  rest := rest ++ (← Lean.Elab.Tactic.run gEl (evalTactic tEl))
  replaceMainGoal rest

/-- `throw e`: an architectural exception of a listed kind (literal, or a caught one by hypothesis),
or a model
error under `mayFail`. -/
macro "sum_throw" : tactic => `(tactic| first
  | exact throwUserG _ (by assumption)
  | exact throwUserG _ (by decide)
  | exact throwFailG _ (fun _ h => by cases h) (by decide)
  | exact throwAdmG _ (by assumption))

/-- One head-directed step. -/
macro "sum_heads" : tactic => `(tactic| first
  | ev_beta
  | sum_pure
  | ev_jp
  | ev_hyp
  | sum_known
  | sum_wr
  | (ev_head Bind.bind; refine bindG _ _ ?_ (fun _ => ?_))
  | (ev_head ite; refine iteG _ _ _ ?_ ?_)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatch; refine sailTryCatchG _ _ ?_ (fun _
       _ => ?_))
  | (ev_head ArmFull.sailTryCatch; refine armTryCatchG _ _ ?_ (fun _ _ => ?_))
  | (ev_head WellFounded.Nat.fix; refine natFixG _ _ (fun _ _ _ => ?_) _)
  | (ev_head dite; refine diteG _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Functor.map; refine mapG _ _ ?_)
  | (ev_head Pure.pure; exact pureG _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact readRegG _)
  | (ev_head EStateM.throw; sum_throw)
  | (ev_head MonadExcept.throw; sum_throw)
  | (ev_head MonadExceptOf.throw; sum_throw)
  | (ev_head ArmFull.sailThrow;
       first | exact armThrowG _ (by assumption) | exact armThrowG _ (by decide)
             | exact armThrowG _ (by simp only [RaiseKind.of]; decide))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.sailThrow; unfold
       Sail.ConcurrencyInterfaceV1.PreSail.sailThrow; sum_throw)
  | (ev_head EStateM.tryCatch; refine tryCatchG _ _ ?_ (fun _ _ => ?_))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.logEvent; exact logEventG _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact occLabelG _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact chooseAtG _ _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.choose; exact chooseG _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.sail_mem_read; exact memReadG _ (by decide))
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run; refine runME _ ?_ (fun k =>
       by cases k <;> decide) (by decide))
  | (ev_head Eq.ndrec_symm; refine ndrecG _ _ ?_)
  | (ev_head run Bind.bind; refine bindE _ _ ?_ (fun _ => ?_))
  | (ev_head run ite; refine iteE _ _ _ ?_ ?_)
  | (ev_head run dite; refine diteE _ _ _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head run Pure.pure; exact pureE _)
  | (ev_head run MonadExcept.throw; exact throwE _)
  | (ev_head run MonadExceptOf.throw; exact throwE _)
  | (ev_head run ExceptT.lift; refine liftE _ ?_)
  | (ev_head run MonadLiftT.monadLift; refine monadLiftE _ ?_)
  | (ev_head run MonadLift.monadLift; refine monadLiftE _ ?_)
  | (ev_head run liftM; refine monadLiftE _ ?_)
  | (ev_head run Functor.map; refine mapE _ _ ?_)
  | (ev_head run Sail.ConcurrencyInterfaceV1.PreSail.sailTryCatchE; refine sailTryCatchE _ _ ?_ (fun
       _ _ => ?_))
  | (ev_head run ArmFull.sailTryCatchE; refine sailTryCatchE _ _ ?_ (fun _ _ => ?_))
  | (ev_head run ArmFull.sailUntilFuelM; refine untilE _ _ _ _ (fun _ => ?_) (fun _ => ?_) (by
       decide))
  | (ev_head run ArmFull.sailWhileFuelM; refine whileE _ _ _ _ (fun _ => ?_) (fun _ => ?_) (by
       decide))
  | (ev_head ArmFull.sailUntilFuelM; refine untilG _ _ _ _ (fun _ => ?_) (fun _ => ?_) (by decide))
  | (ev_head ArmFull.sailWhileFuelM; refine whileG _ _ _ _ (fun _ => ?_) (fun _ => ?_) (by decide))
  | (ev_head run ForIn.forIn;
      first | refine forInIntE _ _ _ (fun _ _ => ?_) | refine forInListE _ _ _ (fun _ _ => ?_))
  | (ev_head ForIn.forIn;
      first | refine forInIntG _ _ _ (fun _ _ => ?_) | refine forInListG _ _ _ (fun _ _ => ?_))
  | (ev_casesOn)
  | (ev_cases)
  | (ev_head ArmFull.SailME.run; refine runSME _ ?_ (fun k => by cases k <;> decide) (by decide))
  | (ev_head run ArmFull.SailME.throw; exact throwSME _)
  | ev_asrun)

/-- Primitive fallbacks by definitional unfolding (wrappers such as `ArmFull.readReg`,
  `ArmFull.sailThrow`). -/
macro "sum_prims" : tactic => `(tactic| first
  | exact readRegG _
  | exact logEventG _
  | exact occLabelG _
  | exact chooseAtG _ _
  | exact chooseG _
  | exact pureG _
  | exact throwUserG _ (by assumption)
  | exact throwUserG _ (by decide)
  | exact throwFailG _ (fun _ h => by cases h) (by decide)
  | exact assertG _ _ (by decide)
  | exact pickG _ _ (by decide)
  | exact rangeG _ _ _ (by decide)
  | exact realG _
  | exact sqrtG _ (by decide)
  | exact memReadG _ (by decide)
  | exact memWriteG _ (by decide)
  | exact writeBytesG _ _ _ (by decide)
  | exact writeByteG _ _ (by decide))

/-- Close a `RespectsP` goal over the ArmFull constructs, primitives and generated callee lemmas. -/
macro "sum_free" : tactic => `(tactic| repeat' (first
  | sum_heads
  | sum_prims
  | (ev_unfold_head)
  | (subst_vars; dsimp -zeta only [Eq.ndrec_symm])))

/-! ## The driver -/

/-- Generate `sig.f` and `ok.f` for one monadic function `n` whose callees already have theirs.
Returns `none` when
there is nothing to do (not monadic, already done, or a register-reference setter inlined at its
calls), else
whether the lemma was proved. Logs one line to `$SUM_GEN_LOG` when set:
`name<TAB>ok|FAIL|NOSUM<TAB>ms<TAB>heartbeats/1000<TAB>|writes|<TAB>|raises|<TAB>flags`; first
errors go to
`$SUM_GEN_LOG.err`. A failed lemma is rolled back, so no caller can cite it. -/
meta def genOne (n : Name) (logPath? : Option String) : CommandElabM (Option Bool) := do
  unless ← IsaWitness.Std.Kit.Closure.isMonadicFn n do return none
  if (← getEnv).contains (okName autoPfx n) then return none
  if ← liftTermElabM (takesRegRef n) then return none
  let some (.defnInfo d) := (← getEnv).find? n | return none
  let t0 ← IO.monoMsNow
  let hb0 ← IO.getNumHeartbeats
  -- summary pass (a failure here is recorded, and the function gets no lemma)
  let sn := sigName autoPfx n
  let sd? ← try
      let sd ← liftTermElabM (summarize autoPfx n d.value)
      let sigE ← liftTermElabM sd.toExpr
      let dv : DefinitionVal :=
        { name := sn, levelParams := [], type := Lean.mkConst ``Summary, value := sigE, hints :=
            .abbrev,
          safety := .safe }
      liftCoreM <| addDecl (Declaration.defnDecl dv) (forceExpose := true)
      pure (some sd)
    catch ex =>
      logWarning m!"#sum_gen: no summary for {n}: {ex.toMessageData}"
      pure none
  let some sd := sd? | do
    if let some path := logPath? then
      let h ← IO.FS.Handle.mk path .append
      h.putStr s!"{n}\tNOSUM\t0\t0\t0\t0\t---\n"
    return some false
  -- proof pass
  let fn : TSyntax `ident := mkCIdent n
  let ln : TSyntax `ident := mkIdent (`_root_ ++ okName autoPfx n)
  let sid : TSyntax `ident := mkIdent (`_root_ ++ sn)
  -- per-function budget: `$SUM_GEN_HB` (≤ 4000000), default 400000; a heartbeat timeout is retried
  -- once at
  -- 4000000 (the failed attempt's environment and messages are discarded first)
  -- D720: functions known to need the larger budget skip the failed first attempt
  let hbOpt := if n == `ArmFull.Functions.CheckTransactionalSystemAccess then 4000000 else 0
  let hbEnv := (← IO.getEnv "SUM_GEN_HB").bind String.toNat? |>.getD 400000
  let hb := min 4000000 (if hbOpt > 0 then hbOpt else hbEnv)
  let attempt (hb : Nat) : CommandElabM Unit := do
    let hbLit := Syntax.mkNumLit (toString hb)
    let stx ← `(command|
      set_option Elab.async false in
      set_option maxRecDepth 100000 in
      set_option maxHeartbeats $hbLit in
      set_option synthInstance.maxHeartbeats 200000 in
      set_option synthInstance.maxSize 4096 in
      theorem $ln : prop_stmt% @$fn (@RespectsP $sid) := by
        intros
        first | (delta $fn:ident; ev_head WellFounded.Nat.fix) | (delta $fn:ident; ev_head_unary)
              | unfold $fn:ident
        sum_free
        done)
    withEnableInfoTree false (elabCommand stx)
  let msgLog ← (·.messages) <$> get
  let before := msgLog.toList.length
  let envBefore ← getEnv
  attempt hb
  let mut msgs := (← get).messages.toList.drop before
  let mut timedOut := false
  for m in msgs do
    if m.severity == .error && ((← m.data.toString).splitOn "maximum number of heartbeats").length >
        1 then
      timedOut := true
  if timedOut && hb < 4000000 then
    setEnv envBefore
    modify fun st => { st with messages := msgLog }
    attempt 4000000
    msgs := (← get).messages.toList.drop before
  -- No per-lemma `collectAxioms` (it re-walked the whole dependency closure per function;
  -- Fast-proofs rule,
  -- decision 101): the integration collects axioms, and `-EhasSorry` makes any error-recovery
  -- `sorryAx` fail.
  let good := !(msgs.any (·.severity == .error)) && (← getEnv).contains (okName autoPfx n)
  if !good then
    if let some path := logPath? then
      let first ← match msgs.find? (·.severity == .error) with
        | some m => m.data.toString
        | none => pure "lemma missing"
      let flat := ((first.replace "\n" " | ").take 1500).toString
      let h ← IO.FS.Handle.mk (path ++ ".err") .append
      h.putStr s!"{n}\t{flat}\n"
  -- a failed lemma is added with `sorryAx` by error recovery: remove it, so no caller can use it
  unless good do setEnv envBefore
  let dt := (← IO.monoMsNow) - t0
  let dhb := (← IO.getNumHeartbeats) - hb0
  if let some path := logPath? then
    let st := if good then "ok" else "FAIL"
    let el := if sd.elChange then "EL" else "-"
    let mf := if sd.mayFail then "F" else "-"
    let mw := if sd.calls.isEmpty then "-" else "W"
    let line :=
        s!"{n}\t{st}\t{dt}\t{dhb / 1000}\t{sd.writes.size}\t{sd.raises.size}\t{el}{mf}{mw}\n"
    let h ← IO.FS.Handle.mk path .append
    h.putStr line
  return some good

/-- Generate `sig.f` and `ok.f` for the monadic functions reachable from `root`, callees first (see
  `genOne`). -/
elab "#sum_gen " root:ident : command => do
  let order := IsaWitness.Std.Kit.Closure.callOrder (← getEnv) root.getId
  let logPath? ← IO.getEnv "SUM_GEN_LOG"
  let mut ok : Nat := 0
  let mut failed : Array Name := #[]
  for n in order do
    match ← genOne n logPath? with
    | some true => ok := ok + 1
    | some false => failed := failed.push n
    | none => pure ()
  if failed.isEmpty then
    logInfo m!"#sum_gen {root.getId}: proved {ok}; failed 0"
  else
    logError m!"#sum_gen {root.getId}: proved {ok}; failed {failed.size}: {failed.toList.take 40}"

/-- `#sum_gen_slice [f₁, …, fₖ]`: `genOne` for exactly these functions, in this (callee-first)
order. Every monadic
callee outside the slice must already have its `ok` lemma (imported from an earlier module): the
command fails before
proving anything otherwise, and never re-proves a callee. Any failed function is an error. -/
elab "#sum_gen_slice " "[" fs:ident,* "]" : command => do
  let names := fs.getElems.map (·.getId)
  let inSlice : NameSet := names.foldl (·.insert ·) {}
  let mut missing : Array (Name × Name) := #[]
  for n in names do
    unless (← getEnv).contains n do throwError "#sum_gen_slice: unknown function {n}"
    for c in ← monadicCallees n do
      if inSlice.contains c then continue
      if (← getEnv).contains (okName autoPfx c) then continue
      if ← liftTermElabM (takesRegRef c) then continue
      missing := missing.push (n, c)
  unless missing.isEmpty do
    throwError "#sum_gen_slice: {missing.size} callees outside the slice have no lemma (first: \
        {missing.toList.take 10})"
  let logPath? ← IO.getEnv "SUM_GEN_LOG"
  let mut ok : Nat := 0
  let mut failed : Array Name := #[]
  for n in names do
    match ← genOne n logPath? with
    | some true => ok := ok + 1
    | some false => failed := failed.push n
    | none => pure ()
  if failed.isEmpty then
    logInfo m!"#sum_gen_slice: {names.size} functions; proved {ok}; failed 0"
  else
    logError m!"#sum_gen_slice: {names.size} functions; proved {ok}; failed {failed.size}: \
        {failed.toList.take 40}"

end IsaWitness.Std.SummaryPhase0.Gen
