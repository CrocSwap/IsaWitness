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
public import IsaWitness.Std.Cycle.Proof.ZeroOpsPrefix
import all IsaWitness.Std.Cycle.Proof.ZeroOpsPrefix
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1DcZva
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import IsaWitness.Std.Cycle.Proof.S3PacKeyed

/-! # D378/A26 ZeroOperandImage kit: the operand-pinned zero predicate

`ToZeroV x m`: every normal end of `m` reaches `AArch64_MemZero (rd64 x s.regs) .CacheType_Data` after a read-only
prefix. The rules: bind after a read-only step, if, a trap that never returns, and the leaf
`X_read Rt >>= AArch64_MemZero`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
namespace IsaWitness.Std.Leak
set_option autoImplicit false

open IsaWitness.Std.Forms.AddSubShift (rd64)

/-- A read-only run: every normal end keeps registers, memory, events and tags. -/
@[expose] public def ZROV {α : Type} (m : SailM α) : Prop :=
  ∀ s a t, m s = .ok a t → t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events ∧ t.tags = s.tags

public theorem zrv_pure {α : Type} (a : α) : ZROV (Pure.pure a : SailM α) := by
  intro s b t h
  obtain ⟨_, ht⟩ := pure_ok_elim h
  rw [ht]
  exact ⟨rfl, rfl, rfl, rfl⟩

public theorem zrv_bind {α β : Type} {x : SailM α} {k : α → SailM β} (hx : ZROV x) (hk : ∀ a, ZROV (k a)) :
    ZROV (x >>= k) := by
  intro s b t h
  obtain ⟨a, u, hxu, hku⟩ := bind_ok_elim h
  obtain ⟨r1, m1, e1, t1⟩ := hx s a u hxu
  obtain ⟨r2, m2, e2, t2⟩ := hk a u b t hku
  exact ⟨r2.trans r1, m2.trans m1, e2.trans e1, t2.trans t1⟩

public theorem zrv_ite {α : Type} (c : Prop) [Decidable c] {x y : SailM α} (hx : ZROV x) (hy : ZROV y) :
    ZROV (if c then x else y) := by
  split
  · exact hx
  · exact hy

public theorem zrv_dite {α : Type} (c : Prop) [Decidable c] {x : c → SailM α} {y : ¬ c → SailM α}
    (hx : ∀ h, ZROV (x h)) (hy : ∀ h, ZROV (y h)) : ZROV (dite c x y) := by
  by_cases hc : c
  · rw [dite_eq_left hc]; exact hx hc
  · rw [dite_eq_right hc]; exact hy hc

public theorem zrv_readReg {α : Type} (r : RegisterRef Regs α) : ZROV (ArmFull.readReg r : SailM α) := by
  intro s a t h
  rw [readReg_ok h]
  exact ⟨rfl, rfl, rfl, rfl⟩

public theorem zrv_assert (c : Bool) (msg : String) : ZROV (ArmFull.assert c msg) := by
  intro s a t h
  rw [(assert_ok_elim c msg h).2]
  exact ⟨rfl, rfl, rfl, rfl⟩

public theorem zrv_noOk {α : Type} {m : SailM α} (h : ∀ s a t, m s ≠ .ok a t) : ZROV m :=
  fun s a t hr => absurd hr (h s a t)

public theorem zrv_of_run {α : Type} {m : SailM α} (f : State → α) (h : ∀ s, m s = .ok (f s) s) : ZROV m := by
  intro s a t hr
  rw [h s] at hr
  cases hr
  exact ⟨rfl, rfl, rfl, rfl⟩

public theorem zrv_throw {α : Type} (e : Sail.Error exception) : ZROV (throw e : SailM α) :=
  by intro s a t h; cases h

public theorem zrv_occLabel (n : Nat) : ZROV (ArmFull.occLabel n : SailM ChoiceLabel) :=
  by intro s a t h; cases h; exact ⟨rfl, rfl, rfl, rfl⟩

public theorem zrv_map {α β : Type} (f : α → β) {x : SailM α} (hx : ZROV x) : ZROV (f <$> x) := by
  intro s b t h
  rw [← bind_pure_comp] at h
  exact zrv_bind hx (fun a => zrv_pure (f a)) s b t h

public theorem zrv_occ (n : Nat) : ZROV (PreSail.occLabel n : SailM ChoiceLabel) := by
  intro s a t h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

public theorem zrv_chooseAt (p : Sail.Primitive) (l : ChoiceLabel) :
    ZROV (PreSail.chooseAt p l : SailM p.reflect) := by
  intro s a t h
  cases h
  exact ⟨rfl, rfl, rfl, rfl⟩

public theorem zrv_readRegP {α : Type} (r : RegisterRef Regs α) : ZROV (PreSail.readReg r : SailM α) :=
  zrv_of_run _ (fun s => PreSail.readReg_apply r s)

public theorem zrv_isFeatureImplemented (f : Feature) : ZROV (IsFeatureImplemented f) :=
  zrv_of_run _ (Exception.isFeatureImplemented_run f)

public theorem zrv_haveEL (el : BitVec 2) : ZROV (HaveEL el) :=
  zrv_of_run _ (Regime.haveEL_run el)

public theorem zrv_el2Enabled : ZROV (EL2Enabled ()) := by
  intro s a t h
  rw [Regime.el2Enabled_run] at h
  cases h
  obtain ⟨hr, hm, he, _, _, _, ht⟩ := Translate.Proof.el2Enabled_frame s
  exact ⟨hr, hm, he, ht⟩

public theorem zrv_xRead (x : BitVec 5) : ZROV (X_read (x.toNat : Int) 64) :=
  zrv_of_run _ (LdstKit.xm_read x)

/-- Every normal end of `m` reaches `AArch64_MemZero (X[Rt]) .CacheType_Data` after a read-only prefix. -/
@[expose] public def ToZeroV (x : BitVec 5) (m : SailM Unit) : Prop :=
  ∀ s t, m s = .ok () t → ∃ u, u.regs = s.regs ∧ u.mem = s.mem ∧
    u.events = s.events ∧ u.tags = s.tags ∧ AArch64_MemZero (rd64 x s.regs) .CacheType_Data u = .ok () t

public theorem toZeroV_bind {α : Type} {x : BitVec 5} {m : SailM α} {k : α → SailM Unit}
    (hm : ZROV m) (hk : ∀ a, ToZeroV x (k a)) : ToZeroV x (m >>= k) := by
  intro s t h
  obtain ⟨a, v, hv, ht⟩ := bind_ok_elim h
  obtain ⟨r, b, e, g⟩ := hm s a v hv
  obtain ⟨u, r1, b1, e1, g1, h1⟩ := hk a v t ht
  rw [r] at h1
  exact ⟨u, r1.trans r, b1.trans b, e1.trans e, g1.trans g, h1⟩

public theorem toZeroV_ite {x : BitVec 5} (c : Prop) [Decidable c] {p q : SailM Unit}
    (hp : ToZeroV x p) (hq : ToZeroV x q) : ToZeroV x (if c then p else q) := by
  split <;> assumption

public theorem toZeroV_trap {x : BitVec 5} {m : SailM Unit} (h : ∀ s a t, m s ≠ .ok a t) : ToZeroV x m :=
  fun s t hr => absurd hr (h s () t)

public theorem toZeroV_leaf (x : BitVec 5) :
    ToZeroV x (X_read (x.toNat : Int) 64 >>= fun w => AArch64_MemZero w .CacheType_Data) := by
  intro s t h
  rw [Regime.bind_okS (LdstKit.xm_read x s)] at h
  exact ⟨s, rfl, rfl, rfl, rfl, h⟩

end IsaWitness.Std.Leak
