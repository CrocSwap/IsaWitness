/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.L6DcZva.ZeroDataImage
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.AddSubShift.Core.Defs
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException

/-! # D378/A26/D1046: operand-pinned read-only prefix kit for DC ZVA (M7 L3B) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem bind_ok_elim_z {α β : Type} {x : SailM α} {k : α → SailM β}
    {s t : State} {b : β} (h : (x >>= k) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.bind, ox] at h
  | ok a u => simp [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩

private theorem pure_ok_elim_z {α : Type} {a v : α} {s t : State}
    (h : (Pure.pure a : SailM α) s = .ok v t) : v = a ∧ t = s := by
  simp only [Pure.pure, EStateM.pure] at h
  cases h; exact ⟨rfl, rfl⟩

/-- `AArch64_SystemAccessTrap` never returns `.ok`. -/
theorem systemAccessTrap_noOk (target : BitVec 2) (ec : Int) (s t : State) (v : Unit) :
    AArch64_SystemAccessTrap target ec s ≠ .ok v t := by
  intro h
  unfold AArch64_SystemAccessTrap at h
  obtain ⟨_, u1, _, h⟩ := bind_ok_elim_z h
  obtain ⟨_, u2, _, h⟩ := bind_ok_elim_z h
  obtain ⟨_, u3, _, h⟩ := bind_ok_elim_z h
  obtain ⟨_, u4, _, h⟩ := bind_ok_elim_z h
  obtain ⟨_, u5, _, h⟩ := bind_ok_elim_z h
  exact IsaWitness.Std.UserView.Decode.takeException_noOk
    target _ _ _ u5 v t h

theorem bumpsState_events_eq (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).events = s.events := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ ks ih => exact ih _

theorem bumpsState_regs_z (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).regs = s.regs := BtiStep.bumpsState_regs ks s

theorem bumpsState_mem_z (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ ks ih => exact ih _

theorem bumpsState_tags_z (ks : List Nat) (s : State) :
    (BtiStep.bumpsState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => rfl
  | cons _ ks ih => exact ih _

/-- A read-only run at `s`: every normal end preserves `regs`, `mem`, `events`, `tags`. -/
def ZROVAt {α : Type} (s : State) (m : SailM α) : Prop :=
  ∀ u a t, u.regs = s.regs → u.mem = s.mem → u.events = s.events → u.tags = s.tags →
    m u = .ok a t →
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events ∧ t.tags = s.tags

theorem zrov_pure {α : Type} (s : State) (a : α) : ZROVAt s (pure a : SailM α) := by
  intro u b t hr hm he ht h
  obtain ⟨_, rfl⟩ := pure_ok_elim_z h
  exact ⟨hr, hm, he, ht⟩

theorem zrov_readReg {α : Type} (s : State) (r : RegisterRef Regs α) : ZROVAt s (readReg r) := by
  intro u a t hr hm he ht h
  cases h; exact ⟨hr, hm, he, ht⟩

theorem zrov_feature (s : State) (ft : Feature) : ZROVAt s (IsFeatureImplemented ft) := by
  intro u a t hr hm he ht h
  rw [feature_run] at h; cases h; exact ⟨hr, hm, he, ht⟩

theorem zrov_haveEL (s : State) (el : BitVec 2) : ZROVAt s (HaveEL el) := by
  intro u a t hr hm he ht h
  rw [Regime.haveEL_run] at h; cases h; exact ⟨hr, hm, he, ht⟩

theorem zrov_el2Enabled {s : State}
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ZROVAt s (EL2Enabled ()) := by
  intro u a t hr hm he ht h
  rw [SimdAccess.el2Query_run u (hr ▸ h32) (hr ▸ h64)] at h
  cases h
  exact ⟨(bumpsState_regs_z _ _).trans hr, (bumpsState_mem_z _ _).trans hm,
    (bumpsState_events_eq _ _).trans he, (bumpsState_tags_z _ _).trans ht⟩

theorem zrov_bind {α β : Type} {s : State} {x : SailM α} {k : α → SailM β}
    (hx : ZROVAt s x) (hk : ∀ a, ZROVAt s (k a)) : ZROVAt s (x >>= k) := by
  intro u b t hr hm he ht h
  obtain ⟨a, u1, h1, h2⟩ := bind_ok_elim_z h
  obtain ⟨r1, m1, e1, t1⟩ := hx u a u1 hr hm he ht h1
  exact hk a u1 b t r1 m1 e1 t1 h2

theorem zrov_bind_assoc {α β γ : Type} {s : State} {a : SailM α} {b : α → SailM β}
    {k : β → SailM γ} (h : ZROVAt s (a >>= fun x => b x >>= k)) :
    ZROVAt s ((a >>= b) >>= k) := by
  intro u v t hr hm he ht hrun
  have heq : ((a >>= b) >>= k) u = (a >>= fun x => b x >>= k) u := by
    simp only [bind, EStateM.bind]; cases a u <;> rfl
  rw [heq] at hrun
  exact h u v t hr hm he ht hrun

theorem zrov_bind_pure {α β : Type} {s : State} {a : α} {k : α → SailM β}
    (h : ZROVAt s (k a)) : ZROVAt s (pure a >>= k) := h

theorem zrov_bind_ite {α β : Type} {s : State} (c : Prop) [Decidable c] {a b : SailM α}
    {k : α → SailM β} (ha : c → ZROVAt s (a >>= k)) (hb : ¬ c → ZROVAt s (b >>= k)) :
    ZROVAt s ((if c then a else b) >>= k) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem zrov_ite {α : Type} {s : State} (c : Prop) [Decidable c] {a b : SailM α}
    (ha : c → ZROVAt s a) (hb : ¬ c → ZROVAt s b) : ZROVAt s (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

/-- Every normal end of `m` reaches `AArch64_MemZero (rd64 x s.regs) .CacheType_Data`
after a read-only prefix preserving `regs, mem, events, tags`. -/
def ToZeroVAt (x : BitVec 5) (s : State) (m : SailM Unit) : Prop :=
  ∀ u t, u.regs = s.regs → u.mem = s.mem → u.events = s.events → u.tags = s.tags →
    m u = .ok () t →
      ∃ u1, u1.regs = s.regs ∧ u1.mem = s.mem ∧ u1.events = s.events ∧ u1.tags = s.tags ∧
        AArch64_MemZero (rd64 x s.regs) .CacheType_Data u1 = .ok () t

theorem toZeroV_bind_readReg {α : Type} {x : BitVec 5} {s : State}
    {r : RegisterRef Regs α} {k : α → SailM Unit}
    (hk : ToZeroVAt x s (k (r.get s.regs))) : ToZeroVAt x s (readReg r >>= k) := by
  intro u t hr hm he ht hrun
  have heq : (readReg r >>= k) u = k (r.get s.regs) u := by
    change k (r.get u.regs) u = k (r.get s.regs) u; rw [hr]
  rw [heq] at hrun
  exact hk u t hr hm he ht hrun

theorem toZeroV_bind_zrov {α : Type} {x : BitVec 5} {s : State} {a : SailM α}
    {k : α → SailM Unit} (ha : ZROVAt s a) (hk : ∀ v, ToZeroVAt x s (k v)) :
    ToZeroVAt x s (a >>= k) := by
  intro u t hr hm he ht hrun
  obtain ⟨v, u1, h1, h2⟩ := bind_ok_elim_z hrun
  obtain ⟨r1, m1, e1, t1⟩ := ha u v u1 hr hm he ht h1
  exact hk v u1 t r1 m1 e1 t1 h2

theorem toZeroV_ite {x : BitVec 5} {s : State} (c : Prop) [Decidable c]
    {a b : SailM Unit} (ha : c → ToZeroVAt x s a) (hb : ¬ c → ToZeroVAt x s b) :
    ToZeroVAt x s (if c then a else b) := by
  by_cases h : c
  · simp only [h, ↓reduceIte]; exact ha h
  · simp only [h, ↓reduceIte]; exact hb h

theorem toZeroV_ite_true {x : BitVec 5} {s : State} {c : Bool} {a b : SailM Unit}
    (hc : c = true) (ha : ToZeroVAt x s a) : ToZeroVAt x s (if c = true then a else b) := by
  rw [hc]; exact ha

theorem toZeroV_trap {x : BitVec 5} {s : State} (target : BitVec 2) (ec : Int) :
    ToZeroVAt x s (AArch64_SystemAccessTrap target ec) :=
  fun u t _ _ _ _ h => absurd h (systemAccessTrap_noOk target ec u t ())

theorem xRead64_eq_rd64 (x : BitVec 5) (u : State) :
    X_read (x.toNat : Int) 64 u = .ok (rd64 x u.regs) u := by
  have hlt := x.isLt
  exact IsaWitness.Std.Regs.x_read64_total_spec x.toNat u (by omega)

theorem toZeroV_leaf (x : BitVec 5) (s : State) :
    ToZeroVAt x s (X_read (x.toNat : Int) 64 >>= fun v => AArch64_MemZero v .CacheType_Data) := by
  intro u t hr hm he ht hrun
  have hxr : X_read (x.toNat : Int) 64 u = .ok (rd64 x s.regs) u := by
    rw [xRead64_eq_rd64, hr]
  simp only [bind, EStateM.bind, hxr] at hrun
  exact ⟨u, hr, hm, he, ht, hrun⟩

end IsaWitness.Std.Leak
