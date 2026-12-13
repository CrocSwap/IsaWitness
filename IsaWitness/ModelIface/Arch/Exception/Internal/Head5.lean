/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Head5
import IsaWitness.ModelIface.Arch.Exception.Defs.Head5
public import IsaWitness.ModelIface.Arch.Exception.Internal.Seg5
public import IsaWitness.ModelIface.Arch.Exception.Feat
public import IsaWitness.ModelIface.Arch.Exception.Internal.PreEq
public import IsaWitness.ModelIface.Arch.Exception.Internal.Tail

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 step 3 (values): `head5` sets PSTATE.{EL, nRW, SP} := (el, 0, 1) and writes `ELR_ELx := ret`,
`SPSR_ELx := spsr`
at the target level; `SPSR_set` and `ELR_set__1` value lemmas. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000

theorem bind_ok {α β : Type} {x : SailM α} {f : α → SailM β} {s t : State} {v : β}
    (h : (x >>= f) s = .ok v t) : ∃ a u, x s = .ok a u ∧ f a u = .ok v t := by
  simp only [bind, EStateM.bind] at h
  rcases hx : x s with ⟨a, u⟩ | ⟨e, u⟩ <;> rw [hx] at h
  · exact ⟨a, u, rfl, h⟩
  · cases h

theorem el_cases (e : BitVec 2) (h : e ≠ 0#2) : e = 1#2 ∨ e = 2#2 ∨ e = 3#2 := by revert e; decide

theorem elr_set1_vals (v : BitVec 64) (u t : State) (h : ELR_set__1 v u = .ok () t) :
    u.regs.PSTATE.EL ≠ 0#2 ∧ t.regs.PSTATE = u.regs.PSTATE ∧
      t.regs.bank_BitVec_64 (elrOf u.regs.PSTATE.EL) = v ∧
      (∀ k, k ≠ elrOf u.regs.PSTATE.EL → t.regs.bank_BitVec_64 k = u.regs.bank_BitVec_64 k) := by
  generalize he : u.regs.PSTATE.EL = e
  have hp : Register.PSTATE.get u.regs = u.regs.PSTATE := rfl
  have hc : e = 0#2 ∨ e = 1#2 ∨ e = 2#2 ∨ e = 3#2 := by clear he h hp; revert e; decide
  rcases hc with rfl | rfl | rfl | rfl <;>
  · simp [ELR_set__1, ELR_set, bind, EStateM.bind, readReg, PreSail.readReg, writeReg,
      PreSail.writeReg, pure,
      EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet, ArmFull.assert, PreSail.assert, throw, throwThe, MonadExceptOf.throw,
          EStateM.throw,
      hp, he, EL0, EL1, EL2, EL3] at h
    try (cases h; simp [elrOf, RegMap.set]; try (intro k hk; simp [hk]))

set_option maxHeartbeats 400000 in
theorem usingAArch32_state (u u' : State) (b : Bool) (h : UsingAArch32 () u = .ok b u') : u' = u :=
    by
  rcases h0 : featureAt u.regs .FEAT_AA32EL0 <;> rcases h1 : featureAt u.regs .FEAT_AA64EL0 <;>
    rcases h2 : featureAt u.regs .FEAT_AA64EL1 <;> rcases h3 : featureAt u.regs .FEAT_AA64EL2 <;>
    rcases h4 : featureAt u.regs .FEAT_AA64EL3 <;> rcases h5 : u.regs.PSTATE.nRW == 1#1 <;>
    simp [UsingAArch32, HaveAArch32, HaveAArch64, bind, EStateM.bind, readReg, PreSail.readReg,
        pure,
      EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, ArmFull.assert, PreSail.assert,
      throw, throwThe, MonadExceptOf.throw, EStateM.throw, isFeatureImplemented_run, pstate_get,
      h0, h1, h2, h3, h4, h5]
          at h <;> first | exact h.2.symm | exact h.symm | (cases h; rfl) | simp_all

theorem upd_full64 (x v : BitVec 64) :
    Sail.BitVec.updateSubrange x (Int.toNatChecked 63) 0 (Sail.BitVec.extractLsb v (Int.toNatChecked
        63) 0) = v := by
  have h63 : Int.toNatChecked 63 = 63 := rfl
  rw [h63]
  ext i hi
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', Sail.BitVec.extractLsb,
      BitVec.getElem_or,
    BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft, hi]

theorem spsr_set64_vals (v : BitVec 64) (u t : State) (h : SPSR_set (N := 64) v u = .ok () t) :
    u.regs.PSTATE.EL ≠ 0#2 ∧ t.regs.PSTATE = u.regs.PSTATE ∧
      t.regs.bank_BitVec_64 (spsrOf u.regs.PSTATE.EL) = v ∧
      (∀ k, k ≠ spsrOf u.regs.PSTATE.EL → t.regs.bank_BitVec_64 k = u.regs.bank_BitVec_64 k) := by
  obtain ⟨b, u', hu, hk⟩ := bind_ok h
  rw [usingAArch32_state u u' b hu] at hk
  generalize he : u.regs.PSTATE.EL = e
  have hp : Register.PSTATE.get u.regs = u.regs.PSTATE := rfl
  have hc : e = 0#2 ∨ e = 1#2 ∨ e = 2#2 ∨ e = 3#2 := by clear he hk h hu; revert e; decide
  cases b
  · rcases hc with rfl | rfl | rfl | rfl <;>
    · simp [bind, EStateM.bind, readReg, PreSail.readReg, writeReg, PreSail.writeReg, pure,
        EStateM.pure, get, getThe, MonadStateOf.get, EStateM.get, modifyGet, MonadStateOf.modifyGet,
        EStateM.modifyGet, ArmFull.assert, PreSail.assert, throw, throwThe, MonadExceptOf.throw,
            EStateM.throw,
        Unreachable, hp, he, EL0, EL1, EL2, EL3] at hk
      try (cases hk; simp [spsrOf, RegMap.set, upd_full64]; try (intro k hk; simp [hk]))
  · simp [ArmFull.assert, PreSail.assert, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw,
      EStateM.throw] at hk

theorem tail5_eq (el : BitVec 2) (ret spsr : BitVec 64) (s : State) :
    tail5 el ret spsr s = (SPSR_set (N := 64) spsr >>= fun _ => ELR_set__1 ret)
      { s with regs := Register.PSTATE.set { s.regs.PSTATE with EL := el, nRW := 0#1, SP := 1#1 }
                 s.regs } := rfl

theorem tail5_vals (el : BitVec 2) (ret spsr : BitVec 64) (s t : State)
    (h : tail5 el ret spsr s = .ok () t) :
    el ≠ 0#2 ∧ t.regs.PSTATE = { s.regs.PSTATE with EL := el, nRW := 0#1, SP := 1#1 } ∧
      t.regs.bank_BitVec_64 (elrOf el) = ret ∧ t.regs.bank_BitVec_64 (spsrOf el) = spsr := by
  rw [tail5_eq] at h
  obtain ⟨_, u, hu, ht⟩ := bind_ok h
  obtain ⟨hne, hpu, hsv, -⟩ := spsr_set64_vals _ _ _ hu
  obtain ⟨-, hpt, hev, hek⟩ := elr_set1_vals _ _ _ ht
  have hel : u.regs.PSTATE.EL = el := by rw [hpu]; rfl
  rw [hel] at hev hek
  refine ⟨?_, ?_, hev, ?_⟩
  · have : el = (Register.PSTATE.set { s.regs.PSTATE with EL := el, nRW := 0#1, SP := 1#1 }
      s.regs).PSTATE.EL := rfl
    rw [this]; exact hne
  · rw [hpt, hpu]; rfl
  · have hd : spsrOf el ≠ elrOf el := by
      have : el = 1#2 ∨ el = 2#2 ∨ el = 3#2 ∨ el = 0#2 := by
          clear h hu ht hev hek hel hpu hpt hne hsv; revert el; decide
      rcases this with rfl | rfl | rfl | rfl <;> decide
    rw [hek _ hd]
    have : (Register.PSTATE.set { s.regs.PSTATE with EL := el, nRW := 0#1, SP := 1#1 }
        s.regs).PSTATE.EL = el := rfl
    rw [this] at hsv; exact hsv

theorem head5_split (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (from_32 :
    Bool) (vo : Int)
    (spsr : BitVec 64) : head5 el rec ret off false from_32 vo spsr = (gcs5 el >>= fun _ =>
        tail5 el ret spsr) := by
  simp only [head5, gcs5, tail5, bind_assoc, ite_bind_eq, pure_bind]

theorem head5_vals (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (from_32 :
    Bool) (vo : Int)
    (spsr : BitVec 64) (s t : State) (h : head5 el rec ret off false from_32 vo spsr s = .ok () t) :
    ∃ u : State, el ≠ 0#2 ∧ t.regs.PSTATE = { u.regs.PSTATE with EL := el, nRW := 0#1, SP := 1#1 } ∧
      t.regs.bank_BitVec_64 (elrOf el) = ret ∧ t.regs.bank_BitVec_64 (spsrOf el) = spsr := by
  rw [head5_split] at h
  obtain ⟨_, u, -, h⟩ := bind_ok h
  exact ⟨u, tail5_vals el ret spsr u t h⟩

end IsaWitness.Std.Exception
