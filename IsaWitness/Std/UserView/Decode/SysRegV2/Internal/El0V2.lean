/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2Defs
import all IsaWitness.Std.UserView.Decode.SysRegV2.Internal.El0V2Defs
public import IsaWitness.Std.Arch.Exception.Internal.RestoreAlg

/-! (V2) Combinators for the pinned EL0 predicates of `El0V2Defs`, mirroring `Outcome.Internal.El0User`. -/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode.V2
set_option autoImplicit false

theorem sameRMT_refl (s : State) : SameRMT s s := rfl

@[simp] theorem sameRMT_self (s : State) : SameRMT s s := rfl

theorem sameRMT_of {s t : State} (hr : t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags) :
    SameRMT s t := by
  unfold SameRMT; rw [hr, hm, ht]

theorem SameRMT.trans {s t u : State} (h1 : SameRMT s t) (h2 : SameRMT t u) : SameRMT s u := by
  unfold SameRMT at *; exact h2.trans h1

theorem SameRMT.regs {s t : State} (h : SameRMT s t) : t.regs = s.regs := by
  unfold SameRMT at h; exact congrArg (·.1) h
theorem SameRMT.mem {s t : State} (h : SameRMT s t) : t.mem = s.mem := by
  unfold SameRMT at h; exact congrArg (·.2.1) h
theorem SameRMT.tags {s t : State} (h : SameRMT s t) : t.tags = s.tags := by
  unfold SameRMT at h; exact congrArg (·.2.2) h

/-! ### `LazyCfgEq` (D421) -/

theorem lazyCfgRegs_pw : LazyCfgRegs.Pairwise (fun l l' => UserView.LocAlg.overlap l l' = false) := by decide

theorem lazyCfgEq_refl (r : Regs) : LazyCfgEq r r := Exception.restore_self _ r

theorem lazyCfgEq_of_eq {a b : Regs} (h : b = a) : LazyCfgEq a b := h ▸ lazyCfgEq_refl a

theorem LazyCfgEq.trans {a b c : Regs} (h1 : LazyCfgEq a b) (h2 : LazyCfgEq b c) : LazyCfgEq a c := by
  unfold LazyCfgEq at *
  rw [← Exception.restore_restore _ lazyCfgRegs_pw a b c, h2, h1]

theorem LazyCfgEq.pstate {a b : Regs} (h : LazyCfgEq a b) : b.PSTATE = a.PSTATE := by
  have e := congrArg Regs.PSTATE h
  simpa only [LazyCfgRegs, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy] using e

theorem LazyCfgEq.featureImpl {a b : Regs} (h : LazyCfgEq a b) : b.FeatureImpl = a.FeatureImpl := by
  have e := congrArg Regs.FeatureImpl h
  simpa only [LazyCfgRegs, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy] using e

theorem LazyCfgEq.featureAt {a b : Regs} (h : LazyCfgEq a b) (f : Feature) : featureAt b f = featureAt a f := by
  unfold IsaWitness.Std.featureAt; rw [h.featureImpl]

theorem LazyCfgEq.haveEL {a b : Regs} (h : LazyCfgEq a b) (el : BitVec 2) :
    IsaWitness.Std.Regime.haveEL b el = IsaWitness.Std.Regime.haveEL a el := by
  unfold IsaWitness.Std.Regime.haveEL; simp only [h.featureAt]

theorem LazyCfgEq.numPmu {a b : Regs} (h : LazyCfgEq a b) :
    Register.NUM_PMU_COUNTERS.get b = Register.NUM_PMU_COUNTERS.get a := by
  have e := congrArg (fun r : Regs => r.bank_Int .NUM_PMU_COUNTERS) h
  simpa [LazyCfgRegs, Footprint.restore, Loc.copy, RegMap.set] using e

/-- Writing one of `LazyCfgRegs` keeps `LazyCfgEq` (as `S3SysGenMdselr.restore_setInt`). -/
theorem lazyCfgEq_setInt (k : Bank_Int) (hk : Loc.bInt k ∈ LazyCfgRegs) (v : Int) (r : Regs) :
    LazyCfgEq r ({ r with bank_Int := RegMap.set r.bank_Int k v }) := by
  unfold LazyCfgEq
  cases r
  simp only [LazyCfgRegs, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy]
  congr 1
  funext j
  simp only [LazyCfgRegs, List.mem_cons, Loc.bInt.injEq, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;>
    by_cases h1 : j = .__num_ctx_breakpoints <;> by_cases h2 : j = .NUM_WATCHPOINTS <;>
    by_cases h3 : j = .NUM_BREAKPOINTS <;> simp_all [RegMap.set]

/-! ### `SameRMTL` -/

theorem sameRMTL_refl (s : State) : SameRMTL s s := ⟨lazyCfgEq_refl _, rfl, rfl⟩

theorem SameRMT.toL {s t : State} (h : SameRMT s t) : SameRMTL s t := ⟨lazyCfgEq_of_eq h.regs, h.mem, h.tags⟩

theorem SameRMTL.trans {s t u : State} (h1 : SameRMTL s t) (h2 : SameRMTL t u) : SameRMTL s u :=
  ⟨h1.1.trans h2.1, h2.2.1.trans h1.2.1, h2.2.2.trans h1.2.2⟩

theorem TrapFrom.of_sameL {s t u : State} (h : SameRMTL s t) (ht : TrapFrom t u) : TrapFrom s u := by
  obtain ⟨target, ec, v, hv, hr, he⟩ := ht
  exact ⟨target, ec, v, h.trans hv, hr, he⟩

theorem TrapFrom.of_same {s t u : State} (h : SameRMT s t) (ht : TrapFrom t u) : TrapFrom s u :=
  ht.of_sameL h.toL

theorem ErrV2.of_sameL {s t u : State} {e : exception} (h : SameRMTL s t) (he : ErrV2 t e u) : ErrV2 s e u := by
  rcases he with ⟨rfl, hu⟩ | ⟨rfl, hu⟩
  · exact .inl ⟨rfl, h.trans hu⟩
  · exact .inr ⟨rfl, hu.of_sameL h⟩

theorem ErrV2.of_same {s t u : State} {e : exception} (h : SameRMT s t) (he : ErrV2 t e u) : ErrV2 s e u :=
  he.of_sameL h.toL

theorem ErrV2.cases {s t : State} {e : exception} (h : ErrV2 s e t) :
    e = .Error_Undefined () ∨ e = .Error_ExceptionTaken () := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact .inl rfl
  · exact .inr rfl

theorem El0UserOK.of_sameL {α : Type} {s t : State} {r : EStateM.Result (Error exception) State α}
    (h : SameRMTL s t) (hr : El0UserOK t r) : El0UserOK s r := by
  cases r with
  | ok a u => exact hr
  | error e u => cases e <;> first | exact ErrV2.of_sameL h hr | exact hr

theorem El0UserOK.of_same {α : Type} {s t : State} {r : EStateM.Result (Error exception) State α}
    (h : SameRMT s t) (hr : El0UserOK t r) : El0UserOK s r :=
  El0UserOK.of_sameL h.toL hr

theorem SysEl0Ctx.of_sameL {s t : State} (h : SameRMTL s t) (hd : DebugResourcesWellFormed t.regs)
    (ctx : SysEl0Ctx s) : SysEl0Ctx t where
  el0 := by rw [h.1.pstate]; exact ctx.el0
  a64 := by rw [h.1.pstate]; exact ctx.a64
  noRme := by rw [h.1.featureAt]; exact ctx.noRme
  pmu := by unfold PmuCountersWellFormed; rw [h.1.numPmu]; exact ctx.pmu
  dbg := hd
  trapOK := fun target ec u hu hr _ => ctx.trapOK target ec u (h.trans hu) hr (fun _ => ctx.el2)
  el2 := by rw [h.1.haveEL]; exact ctx.el2

theorem SysEl0Ctx.of_same {s t : State} (h : SameRMT s t) (ctx : SysEl0Ctx s) : SysEl0Ctx t :=
  ctx.of_sameL h.toL (by rw [h.regs]; exact ctx.dbg)

theorem errV2_undef (s : State) : ErrV2 s (.Error_Undefined ()) s := .inl ⟨rfl, sameRMTL_refl s⟩

/-! ### `KeepsEl0Read` combinators -/

theorem kr_pure {α : Type} (a : α) : KeepsEl0Read (pure a : SailM α) :=
  fun _ _ _ => rfl

theorem kr_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsEl0Read m) (hk : ∀ a, KeepsEl0Read (k a)) : KeepsEl0Read (m >>= k) := by
  intro s h0 hn
  have h1 := hm s h0 hn
  cases o : m s with
  | ok a t =>
    rw [o] at h1
    have h2 := hk a t (by rw [h1.regs]; exact h0) (by rw [h1.regs]; exact hn)
    simp only [bind, EStateM.bind, o]
    cases o2 : k a t with
    | ok b u => rw [o2] at h2; exact h1.trans h2
    | error e u =>
      rw [o2] at h2
      cases e with
      | User e => exact h2.of_same h1
      | _ => exact h2
  | error e t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    cases e <;> exact h1

theorem kr_readReg {α : Type} (r : RegisterRef Regs α) : KeepsEl0Read (readReg r) :=
  fun _ _ _ => rfl

theorem kr_throwUndef {α : Type} : KeepsEl0Read (sailThrow (.Error_Undefined ()) : SailM α) :=
  fun s _ _ => errV2_undef s

theorem kr_chooseAt (p : Primitive) (l : ChoiceLabel) : KeepsEl0Read (PreSail.chooseAt p l) :=
  fun _ _ _ => rfl

theorem kr_occLabel (site : Nat) : KeepsEl0Read (occLabel site) :=
  fun _ _ _ => rfl

theorem kr_assert (g : Bool) (msg : String) (hg : g = true) : KeepsEl0Read (ArmFull.assert g msg) := by
  subst hg; exact fun _ _ _ => rfl

theorem kr_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsEl0Read a) (hb : ¬ c → KeepsEl0Read b) : KeepsEl0Read (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem kr_dite {α : Type} {c : Prop} [Decidable c] {a : c → SailM α} {b : ¬ c → SailM α}
    (ha : ∀ h, KeepsEl0Read (a h)) (hb : ∀ h, KeepsEl0Read (b h)) :
    KeepsEl0Read (if h : c then a h else b h) := by
  by_cases h : c
  · simpa only [dite_eq_left h] using ha h
  · simpa only [dite_eq_right h] using hb h

theorem kr_map {α β : Type} (f : α → β) {m : SailM α} (hm : KeepsEl0Read m) :
    KeepsEl0Read (f <$> m) := kr_bind hm (fun a => kr_pure (f a))

/-- Eliminates `if (el == EL0)` on `KeepsEl0Read` when reading `PSTATE` at EL0. -/
theorem kr_bind_readPstate {α : Type} {k : ProcState → SailM α}
    (hk : ∀ p : ProcState, p.EL = 0#2 → p.nRW = 0#1 → KeepsEl0Read (k p)) :
    KeepsEl0Read (readReg Register.PSTATE >>= k) := by
  intro s h0 hn
  simp only [bind, EStateM.bind, readReg, PreSail.readReg_apply, Std.pstate_get]
  exact hk s.regs.PSTATE h0 hn s h0 hn

/-! ### `KeepsEl0User` combinators (register writes; no error after them) -/

theorem ku_pure {α : Type} (a : α) : KeepsEl0User (pure a : SailM α) :=
  fun _ h0 hn => ⟨h0, hn⟩

theorem ku_bind {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : KeepsEl0User m) (hk : ∀ a, KeepsEl0User (k a)) : KeepsEl0User (m >>= k) := by
  intro s h0 hn
  have h1 := hm s h0 hn
  cases o : m s with
  | ok a t =>
    rw [o] at h1
    simp only [bind, EStateM.bind, o]
    exact hk a t h1.1 h1.2
  | error e t =>
    rw [o] at h1
    exact h1.elim

/-- A read step before a register-writing tail. The read raises nothing on this path, since the tail may
write. -/
theorem ku_bind_read {α β : Type} {m : SailM α} {k : α → SailM β}
    (hm : ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → ∃ a t, m s = .ok a t ∧ SameRMT s t)
    (hk : ∀ a, KeepsEl0User (k a)) : KeepsEl0User (m >>= k) := by
  intro s h0 hn
  obtain ⟨a, t, o, ht⟩ := hm s h0 hn
  simp only [bind, EStateM.bind, o]
  exact hk a t (by rw [ht.regs]; exact h0) (by rw [ht.regs]; exact hn)

theorem ku_writeReg {α : Type} (r : RegisterRef Regs α) (v : α)
    (hp : ∀ regs, (r.set v regs).PSTATE.EL = regs.PSTATE.EL ∧
      (r.set v regs).PSTATE.nRW = regs.PSTATE.nRW) :
    KeepsEl0User (writeReg r v) := by
  intro s h0 hn
  simp only [writeReg, PreSail.writeReg_apply]
  exact ⟨(hp s.regs).1.trans h0, (hp s.regs).2.trans hn⟩

theorem ku_writeReg_nonPstate {α : Type} (r : RegisterRef Regs α) (v : α)
    (hp : ∀ regs, (r.set v regs).PSTATE = regs.PSTATE) :
    KeepsEl0User (writeReg r v) :=
  ku_writeReg r v (fun regs => ⟨congrArg (·.EL) (hp regs), congrArg (·.nRW) (hp regs)⟩)

theorem ku_ite {α : Type} {c : Prop} [Decidable c] {a b : SailM α}
    (ha : c → KeepsEl0User a) (hb : ¬ c → KeepsEl0User b) : KeepsEl0User (if c then a else b) := by
  by_cases h : c
  · simpa only [ite_eq_left h] using ha h
  · simpa only [ite_eq_right h] using hb h

theorem ku_dite {α : Type} {c : Prop} [Decidable c] {a : c → SailM α} {b : ¬ c → SailM α}
    (ha : ∀ h, KeepsEl0User (a h)) (hb : ∀ h, KeepsEl0User (b h)) :
    KeepsEl0User (if h : c then a h else b h) := by
  by_cases h : c
  · simpa only [dite_eq_left h] using ha h
  · simpa only [dite_eq_right h] using hb h

end IsaWitness.Std.UserView.Decode.V2
