/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Tools.ReadCongr
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.Core.Tactic

@[expose] public noncomputable section

/-! Structural read congruence for `lowerUsing32` (replaces `drive_interface` + `read_congr`
which exceeded C4): `lowerUsing32` reads only `PSTATE.{EL,nRW}`, `SCR_EL3`, `SCR`, `HCR_EL2` and
`FeatureImpl`, and every `undefined_*` / `__UNKNOWN_boolean` draw is either dead or gated by
`ArmFull.assert known`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure

namespace IsaWitness.Std.Exception
set_option maxRecDepth 4000

private def Lo32Rel (a s : State) : Prop :=
  a.regs.PSTATE.nRW = s.regs.PSTATE.nRW ∧
  a.regs.bank_BitVec_64 .SCR_EL3 = s.regs.bank_BitVec_64 .SCR_EL3 ∧
  a.regs.bank_BitVec_32 .SCR = s.regs.bank_BitVec_32 .SCR ∧
  a.regs.bank_BitVec_64 .HCR_EL2 = s.regs.bank_BitVec_64 .HCR_EL2 ∧
  a.regs.PSTATE.EL = s.regs.PSTATE.EL ∧
  a.regs.FeatureImpl = s.regs.FeatureImpl

private def Lo32H {α : Type} (Q : α → α → Prop) (p : SailM α) : Prop :=
  ∀ a s, Lo32Rel a s → ∀ v ta, p a = .ok v ta →
    ∃ v_ ts, p s = .ok v_ ts ∧ Q v v_ ∧ Lo32Rel ta ts

private def Lo32H2 {α : Type} (Q : α → α → Prop) (p1 p2 : SailM α) : Prop :=
  ∀ a s, Lo32Rel a s → ∀ v ta, p1 a = .ok v ta →
    ∃ v_ ts, p2 s = .ok v_ ts ∧ Q v v_ ∧ Lo32Rel ta ts

private abbrev Lo32Eq {α : Type} (p : SailM α) : Prop := Lo32H Eq p

private theorem lo32H_pure {α : Type} {Q : α → α → Prop} {x : α} (hx : Q x x) :
    Lo32H Q (pure x) := by
  intro a s hrel v ta h
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨x, s, rfl, hx, hrel⟩

private theorem lo32H2_pure {α : Type} {Q : α → α → Prop} {x y : α} (hxy : Q x y) :
    Lo32H2 Q (pure x) (pure y) := by
  intro a s hrel v ta h
  simp only [pure, EStateM.pure, EStateM.Result.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨y, s, rfl, hxy, hrel⟩

private theorem lo32H_bind {α β : Type} {Q1 : α → α → Prop} {Q2 : β → β → Prop}
    {p : SailM α} {k : α → SailM β}
    (hp : Lo32H Q1 p) (hk : ∀ x y, Q1 x y → Lo32H2 Q2 (k x) (k y)) :
    Lo32H Q2 (p >>= k) := by
  intro a s hrel v ta h
  simp only [bind, EStateM.bind] at h ⊢
  cases hpa : p a with
  | error e u => rw [hpa] at h; cases h
  | ok x u =>
    rw [hpa] at h
    obtain ⟨y, u_, hps, hxy, hrel_⟩ := hp a s hrel x u hpa
    rw [hps]
    exact hk x y hxy u u_ hrel_ v ta h

private theorem lo32H2_bind {α β : Type} {Q1 : α → α → Prop} {Q2 : β → β → Prop}
    {p1 p2 : SailM α} {k1 k2 : α → SailM β}
    (hp : Lo32H2 Q1 p1 p2) (hk : ∀ x y, Q1 x y → Lo32H2 Q2 (k1 x) (k2 y)) :
    Lo32H2 Q2 (p1 >>= k1) (p2 >>= k2) := by
  intro a s hrel v ta h
  simp only [bind, EStateM.bind] at h ⊢
  cases hpa : p1 a with
  | error e u => rw [hpa] at h; cases h
  | ok x u =>
    rw [hpa] at h
    obtain ⟨y, u_, hps, hxy, hrel_⟩ := hp a s hrel x u hpa
    rw [hps]
    exact hk x y hxy u u_ hrel_ v ta h

private theorem lo32H_bind_eq {α β : Type} {Q2 : β → β → Prop}
    {p : SailM α} {k : α → SailM β}
    (hp : Lo32H Eq p) (hk : ∀ x, Lo32H Q2 (k x)) : Lo32H Q2 (p >>= k) :=
  lo32H_bind hp (fun x _ hxy => hxy ▸ hk x)

private theorem lo32H_bind_any {α β : Type} {Q2 : β → β → Prop}
    {p : SailM α} {k : SailM β}
    (hp : Lo32H (fun _ _ => True) p) (hk : Lo32H Q2 k) : Lo32H Q2 (p >>= fun _ => k) :=
  lo32H_bind hp (fun _ _ _ => hk)

private theorem lo32H_ite {α : Type} {Q : α → α → Prop} {c : Bool} {t e : SailM α}
    (ht : Lo32H Q t) (he : Lo32H Q e) : Lo32H Q (if c then t else e) := by
  cases c <;> assumption

private theorem lo32H_assert {c : Bool} {msg : String} : Lo32H Eq (ArmFull.assert c msg) := by
  intro a s hrel v ta h
  cases c
  · simp [ArmFull.assert, PreSail.assert] at h
    cases h
  · simp only [ArmFull.assert, PreSail.assert, ite_true] at h
    cases h
    exact ⟨(), s, rfl, rfl, hrel⟩

private theorem lo32H_unreachable_bind {β : Type} {Q : β → β → Prop} {k : Unit → SailM β} :
    Lo32H Q (Unreachable () >>= k) := by
  intro a s _ v ta h
  simp [Unreachable, bind, EStateM.bind, ArmFull.assert, PreSail.assert] at h
  cases h

private theorem lo32H_readReg {α : Type} (r : RegisterRef Regs α)
    (hr : ∀ a s, Lo32Rel a s → r.get a.regs = r.get s.regs) :
    Lo32H Eq (readReg r) := by
  intro a s hrel v ta h
  simp only [PreSail.readReg_apply, EStateM.Result.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨r.get s.regs, s, PreSail.readReg_apply r s, hr a s hrel, hrel⟩

private theorem lo32H_read_pstate :
    Lo32H (fun p1 p2 => p1.EL = p2.EL ∧ p1.nRW = p2.nRW) (readReg Register.PSTATE) := by
  intro a s hrel v ta h
  simp only [PreSail.readReg_apply, EStateM.Result.ok.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨s.regs.PSTATE, s, PreSail.readReg_apply _ s, ⟨hrel.2.2.2.2.1, hrel.1⟩, hrel⟩

private theorem lo32H_occLabel (n : Nat) : Lo32H (fun _ _ => True) (PreSail.occLabel n) := by
  intro a s hrel v ta h
  simp only [PreSail.occLabel] at h
  cases h
  exact ⟨_, _, rfl, trivial, hrel⟩

private theorem lo32H2_chooseAt (p : Primitive) (l1 l2 : ChoiceLabel) :
    Lo32H2 (fun _ _ => True) (PreSail.chooseAt p l1) (PreSail.chooseAt p l2) := by
  intro a s hrel v ta h
  simp only [PreSail.chooseAt] at h
  cases h
  exact ⟨_, _, rfl, trivial, hrel⟩

private theorem lo32H2_undef_bool (l1 l2 : ChoiceLabel) :
    Lo32H2 (fun _ _ => True) (undefined_bool_at l1 ()) (undefined_bool_at l2 ()) :=
  lo32H2_chooseAt Primitive.bool l1 l2

private theorem lo32H2_undef_bv (l1 l2 : ChoiceLabel) (n : Nat) :
    Lo32H2 (fun _ _ => True) (undefined_bitvector_at l1 n) (undefined_bitvector_at l2 n) :=
  lo32H2_chooseAt (Primitive.bitvector n) l1 l2

private theorem lo32H_unk_bool : Lo32H (fun _ _ => True) (__UNKNOWN_boolean ()) := by
  unfold __UNKNOWN_boolean
  exact lo32H_bind (lo32H_occLabel _) (fun l1 l2 _ => lo32H2_undef_bool l1 l2)

private theorem lo32H_isFeatureImpl (f : Feature) : Lo32Eq (IsFeatureImplemented f) := by
  unfold IsFeatureImplemented
  exact lo32H_bind_eq (lo32H_readReg Register.FeatureImpl (fun _ _ h => h.2.2.2.2.2))
    (fun _ => lo32H_pure rfl)

private theorem lo32H_impdef_secureOnly :
    Lo32Eq (__IMPDEF_boolean "Secure-only implementation") := by
  have h : __IMPDEF_boolean "Secure-only implementation" = pure true := by
    unfold __IMPDEF_boolean ImpDefBool; rfl
  rw [h]; exact lo32H_pure rfl

private theorem lo32H_haveEL (el : BitVec 2) : Lo32Eq (HaveEL el) := by
  unfold HaveEL
  repeat (first
    | exact lo32H_pure rfl | exact lo32H_isFeatureImpl _
    | refine lo32H_bind_eq ?_ (fun _ => ?_) | refine lo32H_ite ?_ ?_)

private theorem lo32H_haveAArch64 : Lo32Eq (HaveAArch64 ()) := by
  unfold HaveAArch64
  repeat (first
    | exact lo32H_pure rfl | exact lo32H_isFeatureImpl _
    | refine lo32H_bind_eq ?_ (fun _ => ?_) | refine lo32H_ite ?_ ?_)

private theorem lo32H_scr_gen_read : Lo32Eq (SCR_GEN_read ()) := by
  unfold SCR_GEN_read
  refine lo32H_bind_eq (lo32H_haveEL _) fun _ =>
    lo32H_bind_eq lo32H_assert fun _ =>
    lo32H_bind_any (lo32H_bind (lo32H_occLabel _) fun l1 l2 _ => lo32H2_undef_bv l1 l2 _) <|
    lo32H_bind_eq lo32H_haveAArch64 fun _ =>
    lo32H_bind_eq (lo32H_ite
      (lo32H_bind_eq (lo32H_readReg Register.SCR (fun _ _ h => h.2.2.1)) fun _ => lo32H_pure rfl)
      (lo32H_readReg Register.SCR_EL3 (fun _ _ h => h.2.1)))
    fun _ => lo32H_pure rfl

local macro "lo32_eq_tac" : tactic =>
  `(tactic| repeat' (first
    | ev_beta
    | ev_jp
    | ev_hyp
    | exact lo32H_unreachable_bind
    | (ev_head Pure.pure; exact lo32H_pure rfl)
    | (ev_head ArmFull.assert; exact lo32H_assert)
    | (ev_head ArmFull.Functions.IsFeatureImplemented; exact lo32H_isFeatureImpl _)
    | (ev_head ArmFull.Functions.__IMPDEF_boolean; exact lo32H_impdef_secureOnly)
    | (ev_head ArmFull.Functions.HaveEL; exact lo32H_haveEL _)
    | (ev_head ArmFull.Functions.HaveAArch64; exact lo32H_haveAArch64)
    | (ev_head ArmFull.Functions.SCR_GEN_read; exact lo32H_scr_gen_read)
    | exact lo32H_readReg Register.FeatureImpl (fun _ _ h => h.2.2.2.2.2)
    | exact lo32H_readReg Register.SCR_EL3 (fun _ _ h => h.2.1)
    | exact lo32H_readReg Register.SCR (fun _ _ h => h.2.2.1)
    | exact lo32H_readReg Register.HCR_EL2 (fun _ _ h => h.2.2.2.1)
    | (ev_head Bind.bind; refine lo32H_bind_eq ?_ (fun _ => ?_))
    | (ev_head ite; refine lo32H_ite ?_ ?_)
    | (ev_unfold_head)))

private theorem lo32H_haveAArch32EL (el : BitVec 2) : Lo32Eq (HaveAArch32EL el) := by
  unfold HaveAArch32EL; lo32_eq_tac

private theorem lo32H_isSecureBelowEL3 : Lo32Eq (IsSecureBelowEL3 ()) := by
  unfold IsSecureBelowEL3; lo32_eq_tac

private theorem lo32H_elStateUsingAArch32K (el : BitVec 2) (secure : Bool) :
    Lo32H (fun r1 r2 => r1.1 = r2.1 ∧ (r1.1 = true → r1.2 = r2.2))
      (ELStateUsingAArch32K el secure) := by
  unfold ELStateUsingAArch32K
  refine lo32H_bind_eq (lo32H_haveAArch32EL el) fun _ =>
    lo32H_ite (lo32H_pure ⟨rfl, fun _ => rfl⟩) ?_
  refine lo32H_ite (lo32H_pure ⟨rfl, fun _ => rfl⟩) ?_
  refine lo32H_bind_eq lo32H_haveAArch64 fun _ =>
    lo32H_ite (lo32H_pure ⟨rfl, fun _ => rfl⟩) ?_
  refine lo32H_bind lo32H_unk_bool fun a1 a2 _ => ?_
  refine lo32H2_bind (by show Lo32Eq _; lo32_eq_tac) fun b1 b2 hb => ?_; subst hb
  refine lo32H2_bind (by show Lo32Eq _; lo32_eq_tac) fun c1 c2 hc => ?_; subst hc
  refine lo32H2_bind (Q1 := fun p1 p2 => p1.2 = p2.2 ∧ (p1.2 = true → p1.1 = p2.1)) ?_ ?_
  · cases ((el == EL0) && (!c1))
    · exact lo32H2_pure ⟨rfl, fun _ => rfl⟩
    · refine lo32H2_bind lo32H_read_pstate fun p1 p2 hp => ?_
      rw [hp.1]
      cases (p2.EL == EL0)
      · exact lo32H2_pure ⟨rfl, fun h => by cases h⟩
      · refine lo32H2_bind lo32H_read_pstate fun q1 q2 hq => ?_
        rw [hq.2]
        exact lo32H2_pure ⟨rfl, fun _ => rfl⟩
  · intro ⟨x1, k1⟩ ⟨x2, k2⟩ ⟨hk, hx⟩
    subst hk
    cases k1
    · refine lo32H2_bind lo32H_unk_bool fun _ _ _ => lo32H2_pure ⟨rfl, fun h => by cases h⟩
    · have hxeq := hx rfl; subst hxeq
      exact lo32H2_bind (lo32H2_pure rfl) fun _ _ h => h ▸ lo32H2_pure ⟨rfl, fun _ => rfl⟩

private theorem lo32H_elStateUsingAArch32 (el : BitVec 2) (secure : Bool) :
    Lo32Eq (ELStateUsingAArch32 el secure) := by
  unfold ELStateUsingAArch32
  refine lo32H_bind_any (lo32H_bind (lo32H_occLabel _) fun l1 l2 _ => lo32H2_undef_bool l1 l2) <|
    lo32H_bind_any (lo32H_bind (lo32H_occLabel _) fun l1 l2 _ => lo32H2_undef_bool l1 l2) <|
    lo32H_bind (lo32H_elStateUsingAArch32K el secure) fun ⟨k1, a1⟩ ⟨k2, a2⟩ ⟨hk, ha⟩ => ?_
  subst hk
  cases k1
  · intro a s _ v ta h
    simp [bind, EStateM.bind, ArmFull.assert, PreSail.assert] at h
    cases h
  · have haeq := ha rfl; subst haeq
    exact lo32H_bind_eq lo32H_assert fun _ => lo32H_pure rfl

private theorem lo32H_elUsingAArch32 (el : BitVec 2) : Lo32Eq (ELUsingAArch32 el) := by
  unfold ELUsingAArch32
  exact lo32H_bind_eq lo32H_isSecureBelowEL3 fun _ => lo32H_elStateUsingAArch32 el _

private theorem lo32H_el2Enabled : Lo32Eq (EL2Enabled ()) := by
  unfold EL2Enabled
  repeat' (first
    | ev_beta | ev_jp | ev_hyp
    | (ev_head Pure.pure; exact lo32H_pure rfl)
    | (ev_head ArmFull.Functions.ELStateUsingAArch32; exact lo32H_elStateUsingAArch32 _ _)
    | (ev_head ArmFull.Functions.IsSecureBelowEL3; exact lo32H_isSecureBelowEL3)
    | (ev_head ArmFull.Functions.__IMPDEF_boolean; exact lo32H_impdef_secureOnly)
    | (ev_head ArmFull.Functions.HaveEL; exact lo32H_haveEL _)
    | (ev_head ArmFull.Functions.HaveAArch64; exact lo32H_haveAArch64)
    | (ev_head ArmFull.Functions.IsFeatureImplemented; exact lo32H_isFeatureImpl _)
    | (ev_head ArmFull.Functions.SCR_GEN_read; exact lo32H_scr_gen_read)
    | exact lo32H_readReg Register.SCR_EL3 (fun _ _ h => h.2.1)
    | (ev_head Bind.bind; refine lo32H_bind_eq ?_ (fun _ => ?_))
    | (ev_head ite; refine lo32H_ite ?_ ?_)
    | (ev_unfold_head))

private theorem lo32H_elIsInHost (el : BitVec 2) : Lo32Eq (ELIsInHost el) := by
  unfold ELIsInHost
  repeat' (first
    | ev_beta | ev_jp | ev_hyp
    | exact lo32H_unreachable_bind
    | (ev_head Pure.pure; exact lo32H_pure rfl)
    | (ev_head ArmFull.Functions.EL2Enabled; exact lo32H_el2Enabled)
    | (ev_head ArmFull.Functions.ELStateUsingAArch32; exact lo32H_elStateUsingAArch32 _ _)
    | (ev_head ArmFull.Functions.IsSecureBelowEL3; exact lo32H_isSecureBelowEL3)
    | (ev_head ArmFull.Functions.IsFeatureImplemented; exact lo32H_isFeatureImpl _)
    | (ev_head ArmFull.Functions.HaveEL; exact lo32H_haveEL _)
    | exact lo32H_readReg Register.HCR_EL2 (fun _ _ h => h.2.2.2.1)
    | (ev_head Bind.bind; refine lo32H_bind_eq ?_ (fun _ => ?_))
    | (ev_head ite; refine lo32H_ite ?_ ?_)
    | (ev_unfold_head))

private theorem lo32H_isInHost : Lo32Eq (IsInHost ()) := by
  unfold IsInHost
  refine lo32H_bind lo32H_read_pstate fun p1 p2 hp => ?_
  rw [hp.1]
  exact lo32H_elIsInHost p2.EL

private theorem lo32H_lowerUsing32 (el : BitVec 2) : Lo32Eq (lowerUsing32 el) := by
  unfold lowerUsing32
  refine lo32H_ite
    (lo32H_bind_eq lo32H_el2Enabled fun _ =>
      lo32H_ite (lo32H_elUsingAArch32 _) (lo32H_elUsingAArch32 _))
    (lo32H_bind_eq ?_ fun _ =>
      lo32H_ite (lo32H_elUsingAArch32 _) (lo32H_elUsingAArch32 _))
  refine lo32H_bind_eq lo32H_isInHost fun b => ?_
  dsimp only
  cases b
  · exact lo32H_bind_eq (lo32H_pure rfl) fun _ => lo32H_pure rfl
  · refine lo32H_bind_eq
      (lo32H_bind lo32H_read_pstate fun p1 p2 hp => by rw [hp.1]; exact lo32H2_pure rfl)
      fun _ => lo32H_pure rfl

theorem lo32_congr (el : BitVec 2) (a s : State)
    (hnRW : a.regs.PSTATE.nRW = s.regs.PSTATE.nRW)
    (h3 : a.regs.bank_BitVec_64 .SCR_EL3 = s.regs.bank_BitVec_64 .SCR_EL3)
    (hS : a.regs.bank_BitVec_32 .SCR = s.regs.bank_BitVec_32 .SCR)
    (hH : a.regs.bank_BitVec_64 .HCR_EL2 = s.regs.bank_BitVec_64 .HCR_EL2)
    (hEL : a.regs.PSTATE.EL = s.regs.PSTATE.EL)
    (hF : a.regs.FeatureImpl = s.regs.FeatureImpl) :
    Kit.Tools.ReadCongr.OkCongr (lowerUsing32 el a) (lowerUsing32 el s) := by
  intro v ta h
  obtain ⟨v_, ts, hs, hveq, _⟩ :=
    lo32H_lowerUsing32 el a s ⟨hnRW, h3, hS, hH, hEL, hF⟩ v ta h
  exact ⟨ts, hveq ▸ hs⟩

end IsaWitness.Std.Exception
end
