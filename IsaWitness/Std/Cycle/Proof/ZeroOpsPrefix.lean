/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1NonMem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleExplicitV2
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallDischarge
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleMemCallPure
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysCore
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysFrames.F03
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkNoExplicit
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleWalkTranslate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleTranslateAux
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Translate
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Oracle
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Descriptor
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.MPAM
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Kit.SysTableCore
import IsaWitness.Std.Model.Closure.Core.Defs
import IsaWitness.Std.Kit.LoadStore.RegOffset
import IsaWitness.Std.Arch.Exception.Feat
import IsaWitness.Std.Model.Regime
import IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame

public import IsaWitness.Std.Cycle.Proof.ZeroWalkTyped
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1DcZva
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import IsaWitness.Std.Cycle.Proof.S3PacKeyed

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 40000
private def ZRO {α : Type} (m : SailM α) : Prop :=
  ∀ s a t, m s = .ok a t → t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events ∧ t.tags = s.tags

private theorem zr_pure {α : Type} (a : α) : ZRO (Pure.pure a : SailM α) := by
  intro s b t h
  obtain ⟨_, ht⟩ := pure_ok_elim h
  rw [ht]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem zr_bind {α β : Type} {x : SailM α} {k : α → SailM β} (hx : ZRO x) (hk : ∀ a, ZRO (k a)) :
    ZRO (x >>= k) := by
  intro s b t h
  obtain ⟨a, u, hxu, hku⟩ := bind_ok_elim h
  obtain ⟨r1, m1, e1, t1⟩ := hx s a u hxu
  obtain ⟨r2, m2, e2, t2⟩ := hk a u b t hku
  exact ⟨r2.trans r1, m2.trans m1, e2.trans e1, t2.trans t1⟩

private theorem zr_ite {α : Type} (c : Prop) [Decidable c] {x y : SailM α} (hx : ZRO x) (hy : ZRO y) :
    ZRO (if c then x else y) := by
  split
  · exact hx
  · exact hy

private theorem zr_readReg {α : Type} (r : RegisterRef Regs α) : ZRO (ArmFull.readReg r : SailM α) := by
  intro s a t h
  rw [readReg_ok h]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem zr_assert (c : Bool) (msg : String) : ZRO (ArmFull.assert c msg) := by
  intro s a t h
  rw [(assert_ok_elim c msg h).2]
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem zr_noOk {α : Type} {m : SailM α} (h : ∀ s a t, m s ≠ .ok a t) : ZRO m :=
  fun s a t hr => absurd hr (h s a t)

private theorem zr_of_run {α : Type} {m : SailM α} (f : State → α) (h : ∀ s, m s = .ok (f s) s) : ZRO m := by
  intro s a t hr
  rw [h s] at hr
  cases hr
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem zr_throw {α : Type} (e : Sail.Error exception) : ZRO (throw e : SailM α) :=
  by intro s a t h; cases h

private theorem zr_occLabel (n : Nat) : ZRO (ArmFull.occLabel n : SailM ChoiceLabel) :=
  by intro s a t h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem zr_map {α β : Type} (f : α → β) {x : SailM α} (hx : ZRO x) : ZRO (f <$> x) := by
  intro s b t h
  rw [← bind_pure_comp] at h
  exact zr_bind hx (fun a => zr_pure (f a)) s b t h

private theorem zr_occ (n : Nat) : ZRO (PreSail.occLabel n : SailM ChoiceLabel) := by
  intro s a t h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem zr_chooseAt (p : Sail.Primitive) (l : ChoiceLabel) : ZRO (PreSail.chooseAt p l : SailM p.reflect) := by
  intro s a t h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

private theorem zr_dite {α : Type} (c : Prop) [Decidable c] {x : c → SailM α} {y : ¬ c → SailM α}
    (hx : ∀ h, ZRO (x h)) (hy : ∀ h, ZRO (y h)) : ZRO (dite c x y) := by
  by_cases hc : c
  · rw [dite_eq_left hc]; exact hx hc
  · rw [dite_eq_right hc]; exact hy hc

private theorem zr_readRegP {α : Type} (r : RegisterRef Regs α) :
    ZRO (PreSail.readReg r : SailM α) :=
  zr_of_run _ (fun s => PreSail.readReg_apply r s)

private theorem zr_isFeatureImplemented (f : Feature) : ZRO (IsFeatureImplemented f) :=
  zr_of_run _ (Exception.isFeatureImplemented_run f)

private theorem zr_haveEL (el : BitVec 2) : ZRO (HaveEL el) :=
  zr_of_run _ (Regime.haveEL_run el)

private theorem zr_el2Enabled : ZRO (EL2Enabled ()) := by
  intro s a t h
  rw [Regime.el2Enabled_run] at h
  cases h
  obtain ⟨hr, hm, he, _, _, _, ht⟩ := Translate.Proof.el2Enabled_frame s
  exact ⟨hr, hm, he, ht⟩

private theorem zr_xRead (x : BitVec 5) : ZRO (X_read (x.toNat : Int) 64) :=
  zr_of_run _ (LdstKit.xm_read x)

/-- One head-directed step of a read-only proof (`ev_jp` proves each `do` join point once). -/
local macro "zr_step" : tactic => `(tactic| repeat' first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine zr_bind ?_ (fun _ => ?_))
  | (ev_head ite; refine zr_ite _ ?_ ?_)
  | (ev_head dite; refine zr_dite _ (fun _ => ?_) (fun _ => ?_))
  | (ev_head Functor.map; refine zr_map _ ?_)
  | (ev_head Pure.pure; exact zr_pure _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.readReg; exact zr_readRegP _)
  | (ev_head ArmFull.readReg; exact zr_readReg _)
  | (ev_head ArmFull.assert; exact zr_assert _ _)
  | (ev_head EStateM.throw; exact zr_throw _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.occLabel; exact zr_occ _)
  | (ev_head ArmFull.occLabel; exact zr_occLabel _)
  | (ev_head Sail.ConcurrencyInterfaceV1.PreSail.chooseAt; exact zr_chooseAt _ _)
  | (ev_head ArmFull.Functions.EL2Enabled; exact zr_el2Enabled)
  | (ev_head ArmFull.Functions.IsFeatureImplemented; exact zr_isFeatureImplemented _)
  | (ev_head ArmFull.Functions.HaveEL; exact zr_haveEL _)
  | (ev_head ArmFull.Functions.X_read; exact zr_xRead _)
  | (ev_head ArmFull.Functions.AArch64_SystemAccessTrap; exact zr_noOk (systemAccessTrap_noOk _ _))
  | ev_unfold_head)


private def ToZero (m : SailM Unit) : Prop :=
  ∀ s t, m s = .ok () t → ∃ u x, u.regs = s.regs ∧ u.mem = s.mem ∧
    u.events = s.events ∧ u.tags = s.tags ∧ AArch64_MemZero x .CacheType_Data u = .ok () t

private theorem toZero_bind {α : Type} {m : SailM α} {k : α → SailM Unit}
    (hm : ZRO m) (hk : ∀ a, ToZero (k a)) : ToZero (m >>= k) := by
  intro s t h
  obtain ⟨a, v, hv, ht⟩ := bind_ok_elim h
  obtain ⟨r, b, e, g⟩ := hm s a v hv
  obtain ⟨u, x, r1, b1, e1, g1, h1⟩ := hk a v t ht
  exact ⟨u, x, r1.trans r, b1.trans b, e1.trans e, g1.trans g, h1⟩

private theorem toZero_ite (c : Prop) [Decidable c] {x y : SailM Unit}
    (hx : ToZero x) (hy : ToZero y) : ToZero (if c then x else y) := by
  split <;> assumption

private theorem toZero_trap {m : SailM Unit} (h : ∀ s a t, m s ≠ .ok a t) : ToZero m :=
  fun s t hr => absurd hr (h s () t)

private theorem toZero_mem (x : BitVec 64) : ToZero (AArch64_MemZero x .CacheType_Data) :=
  fun s t h => ⟨s, x, rfl, rfl, rfl, rfl, h⟩

local macro "to_zero_step" : tactic => `(tactic| repeat' first
  | ev_beta
  | ev_jp
  | ev_hyp
  | (ev_head Bind.bind; refine toZero_bind (by zr_step; done) (fun _ => ?_))
  | (ev_head ite; refine toZero_ite _ ?_ ?_)
  | (ev_head ArmFull.Functions.AArch64_SystemAccessTrap; exact toZero_trap (systemAccessTrap_noOk _ _))
  | (ev_head ArmFull.Functions.AArch64_MemZero; exact toZero_mem _))

private theorem apply_toZero {m : SailM Unit} {s t : State} (h : m s = .ok () t) (p : ToZero m) :
    ∃ u v, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧ u.tags = s.tags ∧
      AArch64_MemZero v .CacheType_Data u = .ok () t := p s t h

/-- Every returning EL0 branch reaches the data operation after a read-only prefix. -/
public theorem zeroOps_prefix (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4)
    (op2 : BitVec 3) (crm : BitVec 4) (x : BitVec 5) :
    ∀ (s t : State), s.regs.PSTATE.EL = EL0 → DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm x.toNat s = .ok () t →
    ∃ u v, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧ u.tags = s.tags ∧
      AArch64_MemZero v .CacheType_Data u = .ok () t := by
  intro s t hel h
  unfold DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc at h
  have hp : (ArmFull.readReg Register.PSTATE : SailM ProcState) s = .ok s.regs.PSTATE s := rfl
  have hk := bind_ok_val s.regs.PSTATE h (fun _ _ he => by rw [hp] at he; cases he; exact ⟨rfl, rfl⟩)
  simp only [hel, beq_self_eq_true, ↓reduceIte] at hk
  exact apply_toZero hk (by to_zero_step)

end IsaWitness.Std.Leak

