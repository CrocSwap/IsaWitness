/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.IntEntries
import IsaWitness.ModelIface.Arch.Exception.Defs.IntEntries
public import IsaWitness.ModelIface.Arch.Exception.Internal.Fiq

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Interrupt entry hand-offs beyond IRQ/FIQ: physical SError from EL0, virtual IRQ, virtual FIQ and
virtual SError.
Each statement says the model's entry function leads, with registers, memory, tags and events
unchanged, to
`AArch64_TakeException` with the routed level, return address, vector offset and exception type. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 400000

theorem scr_ea_beq (x : BitVec 64) : (_get_SCR_EL3_Type_EA x == 1#1) = x.getLsbD 3 := by
  unfold _get_SCR_EL3_Type_EA; exact (bit1_beq _).trans (by simp [Sail.BitVec.extractLsb])
theorem hcr_amo_beq (x : BitVec 64) : (_get_HCR_EL2_Type_AMO x == 1#1) = x.getLsbD 5 := by
  unfold _get_HCR_EL2_Type_AMO; exact (bit1_beq _).trans (by simp [Sail.BitVec.extractLsb])

theorem pserrorEntry0 : PSErrorEntry0 := by
  intro s esb h3 ea el2 tge host amo hel hE3 hea hE2 htge hamo hHost hSyn hEdge
  have same_refl : Same s s := ⟨rfl, rfl, rfl, rfl⟩
  have same_trans : ∀ {a b c : State}, Same a b → Same b c → Same a c := fun h1 h2 =>
    ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
  have rdP : ∀ t, Same s t → Keeps (readReg Register.PSTATE : SailM ProcState) t s.regs.PSTATE :=
      fun t e =>
    ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
  have rdH : ∀ t, Same s t → Keeps (readReg Register.HCR_EL2 : SailM (BitVec 64)) t
      (Register.HCR_EL2.get s.regs) :=
    fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
  have rdS : ∀ t, Same s t → Keeps (readReg Register.SCR_EL3 : SailM (BitVec 64)) t
      (Register.SCR_EL3.get s.regs) :=
    fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
  unfold AArch64_TakePhysicalSErrorException
  -- route_to_el3
  refine lead_bindv (v := h3 && ea) ?_ fun t1 e1 => ?_
  · refine keeps_bindv (hE3 s same_refl) fun u eu => ?_
    cases h3
    · simp only [Bool.false_eq_true, ite_false, Bool.false_and]; exact keeps_pure _ _
    · simp only [ite_true, Bool.true_and]
      refine keeps_bindv (rdS u eu) fun w _ => ?_
      rw [scr_ea_beq, hea]; exact keeps_pure _ _
  -- route_to_el2
  refine lead_bindv (v := el2 && (tge || (!host && amo))) ?_ fun t2 e2 => ?_
  · refine keeps_bindv (rdP t1 e1) fun u eu => ?_
    have eu' := same_trans e1 eu
    simp only [hel, EL0, pure_bind, show (0#2 == 0#2) = true from rfl, ite_true]
    refine keeps_bindv (hE2 u eu') fun w ew => ?_
    have ew' := same_trans eu' ew
    cases el2
    · simp only [Bool.false_eq_true, ite_false, Bool.false_and]; exact keeps_pure _ _
    · simp only [ite_true, Bool.true_and]
      refine keeps_bindv (rdH w ew') fun x ex => ?_
      have ex' := same_trans ew' ex
      rw [hcr_tge_beq, htge]
      cases tge
      · simp only [pure_bind, Bool.false_eq_true, ite_false, Bool.false_or]
        refine keeps_bindv (hHost x ex') fun y ey => ?_
        cases host
        · simp only [pure_bind, Bool.not_false, ite_true, Bool.true_and]
          refine keeps_bindv (rdH y (same_trans ex' ey)) fun z _ => ?_
          rw [hcr_amo_beq, hamo]; exact keeps_pure _ _
        · simp only [pure_bind, Bool.not_true, Bool.false_eq_true, ite_false, Bool.false_and]
          exact keeps_pure _ _
      · simp only [pure_bind, ite_true, Bool.true_or]; exact keeps_pure _ _
  have e12 := same_trans e1 e2
  refine lead_bindv (thisInstrAddr_keeps t2) fun t3 e3 => ?_
  have e13 := same_trans e12 e3
  have hpc : t2.regs._PC = s.regs._PC := by rw [e12.1]
  rw [hpc]
  refine lead_bind (keeps_occ_draw 2419 _ (fun l t => ⟨_, rfl⟩) t3) fun _ t4 e4 => ?_
  have e14 := same_trans e13 e4
  -- w__13 and the target level
  refine lead_bindv (v := h3 && ea) ?_ fun t5 e5 => ?_
  · refine keeps_bindv (rdP t4 e14) fun u _ => ?_
    simp only [hel, EL3, pure_bind, show (0#2 == 3#2) = false from rfl, Bool.false_or]; exact
        keeps_pure _ _
  have e15 := same_trans e14 e5
  refine lead_bindv (v := serrorTarget0 h3 ea el2 tge host amo) ?_ fun t6 e6 => ?_
  · cases hR : (h3 && ea)
    · simp only [Bool.false_eq_true, ite_false]
      refine keeps_bindv (v := el2 && (tge || (!host && amo))) (keeps_bindv (rdP t5 e15) fun u _ =>
          ?_)
        fun u _ => ?_
      · simp only [hel, EL2, pure_bind, show (0#2 == 2#2) = false from rfl, Bool.false_or]; exact
          keeps_pure _ _
      · simp only [serrorTarget0, hR, Bool.false_eq_true, ite_false]
        cases (el2 && (tge || (!host && amo))) <;> simp only [Bool.false_eq_true, ite_false,
            ite_true, EL1, EL2] <;>
          exact keeps_pure _ _
    · simp only [ite_true, serrorTarget0, hR, EL3]; exact keeps_pure _ _
  have e16 := same_trans e15 e6
  obtain ⟨r0, hr0, hty, _⟩ := excSyndrome_keeps .Exception_SError t6
  refine lead_bindv hr0 fun t7 e7 => ?_
  have e17 := same_trans e16 e7
  refine lead_bind (hSyn t7 e17) fun syn t8 e8 => ?_
  have e18 := same_trans e17 e8
  refine lead_bind (hEdge t8 e18) fun edge t9 _ => ?_
  exact lead_refl _ _ _ ⟨_, by simpa using hty, rfl⟩

theorem hcr_tge_beq0 (x : BitVec 64) : (_get_HCR_EL2_Type_TGE x == 0#1) = !x.getLsbD 27 := by
  unfold _get_HCR_EL2_Type_TGE
  have h := hcr_tge_beq x
  unfold _get_HCR_EL2_Type_TGE at h
  generalize Sail.BitVec.extractLsb x 27 27 = y at h ⊢
  rw [← h]
  have hy := y.isLt
  obtain h | h : y.toNat = 0 ∨ y.toNat = 1 := by omega
  · have : y = 0#1 := BitVec.eq_of_toNat_eq (by simp [h])
    subst this; decide
  · have : y = 1#1 := BitVec.eq_of_toNat_eq (by simp [h])
    subst this; decide

theorem virqEntry : VirqEntry := by
  intro s hel hE2 htge himo
  have same_trans : ∀ {a b c : State}, Same a b → Same b c → Same a c := fun h1 h2 =>
    ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
  have rdP : ∀ t, Same s t → Keeps (readReg Register.PSTATE : SailM ProcState) t s.regs.PSTATE :=
      fun t e =>
    ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
  have rdH : ∀ t, Same s t → Keeps (readReg Register.HCR_EL2 : SailM (BitVec 64)) t
      (Register.HCR_EL2.get s.regs) :=
    fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
  unfold AArch64_TakeVirtualIRQException
  refine lead_bindv (v := true) ?_ fun t1 e1 => ?_
  · refine keeps_bindv (rdP s ⟨rfl, rfl, rfl, rfl⟩) fun u eu => ?_
    rcases hel with h | h
    · simp only [h, EL0, pure_bind, show (0#2 == 0#2) = true from rfl, ite_true]
      exact hE2 u eu
    · simp only [h, EL0, EL1, pure_bind, show (1#2 == 0#2) = false from rfl, Bool.false_eq_true,
        ite_false]
      refine keeps_bindv (v := true) (keeps_bindv (rdP u eu) fun w _ => ?_) fun w ew => ?_
      · rw [h]; exact keeps_pure _ _
      · simp only [ite_true]; exact hE2 w (same_trans eu ew)
  refine lead_bindv (v := ()) ⟨t1, rfl, rfl, rfl, rfl, rfl⟩ fun t2 e2 => ?_
  have e12 := same_trans e1 e2
  refine lead_bindv (v := true) ?_ fun t3 e3 => ?_
  · refine keeps_bindv (rdH t2 e12) fun u eu => ?_
    simp only [hcr_tge_beq0, htge, pure_bind, Bool.not_false, ite_true]
    refine keeps_bindv (rdH u (same_trans e12 eu)) fun w _ => ?_
    simp only [hcr_imo_beq, himo]; exact keeps_pure _ _
  refine lead_bindv (v := ()) ⟨t3, rfl, rfl, rfl, rfl, rfl⟩ fun t4 e4 => ?_
  have e14 := same_trans (same_trans e12 e3) e4
  refine lead_bindv (thisInstrAddr_keeps t4) fun t5 e5 => ?_
  have e15 := same_trans e14 e5
  obtain ⟨r0, hr0, hty, hsy⟩ := excSyndrome_keeps .Exception_IRQ t5
  refine lead_bindv hr0 fun t6 e6 => ?_
  have hpc : t4.regs._PC = s.regs._PC := by rw [e14.1]
  rw [hpc]
  exact lead_refl _ _ _ ⟨r0, hty, hsy, rfl⟩

theorem vfiqEntry : VfiqEntry := by
  intro s hel hE2 htge himo
  have same_trans : ∀ {a b c : State}, Same a b → Same b c → Same a c := fun h1 h2 =>
    ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
  have rdP : ∀ t, Same s t → Keeps (readReg Register.PSTATE : SailM ProcState) t s.regs.PSTATE :=
      fun t e =>
    ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
  have rdH : ∀ t, Same s t → Keeps (readReg Register.HCR_EL2 : SailM (BitVec 64)) t
      (Register.HCR_EL2.get s.regs) :=
    fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
  unfold AArch64_TakeVirtualFIQException
  refine lead_bindv (v := true) ?_ fun t1 e1 => ?_
  · refine keeps_bindv (rdP s ⟨rfl, rfl, rfl, rfl⟩) fun u eu => ?_
    rcases hel with h | h
    · simp only [h, EL0, pure_bind, show (0#2 == 0#2) = true from rfl, ite_true]
      exact hE2 u eu
    · simp only [h, EL0, EL1, pure_bind, show (1#2 == 0#2) = false from rfl, Bool.false_eq_true,
        ite_false]
      refine keeps_bindv (v := true) (keeps_bindv (rdP u eu) fun w _ => ?_) fun w ew => ?_
      · rw [h]; exact keeps_pure _ _
      · simp only [ite_true]; exact hE2 w (same_trans eu ew)
  refine lead_bindv (v := ()) ⟨t1, rfl, rfl, rfl, rfl, rfl⟩ fun t2 e2 => ?_
  have e12 := same_trans e1 e2
  refine lead_bindv (v := true) ?_ fun t3 e3 => ?_
  · refine keeps_bindv (rdH t2 e12) fun u eu => ?_
    simp only [hcr_tge_beq0, htge, pure_bind, Bool.not_false, ite_true]
    refine keeps_bindv (rdH u (same_trans e12 eu)) fun w _ => ?_
    simp only [hcr_fmo_beq, himo]; exact keeps_pure _ _
  refine lead_bindv (v := ()) ⟨t3, rfl, rfl, rfl, rfl, rfl⟩ fun t4 e4 => ?_
  have e14 := same_trans (same_trans e12 e3) e4
  refine lead_bindv (thisInstrAddr_keeps t4) fun t5 e5 => ?_
  have e15 := same_trans e14 e5
  obtain ⟨r0, hr0, hty, hsy⟩ := excSyndrome_keeps .Exception_FIQ t5
  refine lead_bindv hr0 fun t6 e6 => ?_
  have hpc : t4.regs._PC = s.regs._PC := by rw [e14.1]
  rw [hpc]
  exact lead_refl _ _ _ ⟨r0, hty, hsy, rfl⟩

theorem lead_bind_ex {α : Type} {x : SailM α} {f : α → SailM Unit} {s : State} {P : SailM Unit →
    Prop}
    {Q : α → Prop} (hx : ∃ v, Keeps x s v ∧ Q v) (hf : ∀ v t, Q v → Same s t → Lead (f v) t P) :
    Lead (x >>= f) s P := by
  obtain ⟨v, hv, hq⟩ := hx
  exact lead_bindv hv (hf v · hq)

theorem vseEntry0 : VseEntry0 := by
  intro s ras hel hE2 htge hamo hRas
  have same_trans : ∀ {a b c : State}, Same a b → Same b c → Same a c := fun h1 h2 =>
    ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
  have rdP : ∀ t, Same s t → Keeps (readReg Register.PSTATE : SailM ProcState) t s.regs.PSTATE :=
      fun t e =>
    ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
  have rdH : ∀ t, Same s t → Keeps (readReg Register.HCR_EL2 : SailM (BitVec 64)) t
      (Register.HCR_EL2.get s.regs) :=
    fun t e => ⟨t, by rw [← e.1]; rfl, rfl, rfl, rfl, rfl⟩
  unfold AArch64_TakeVirtualSErrorException
  refine lead_bind (keeps_occ_draw 2420 _ (fun l t => ⟨_, rfl⟩) s) fun _ t0 e0 => ?_
  refine lead_bindv (v := true) ?_ fun t1 e1 => ?_
  · refine keeps_bindv (rdP t0 e0) fun u eu => ?_
    simp only [hel, EL0, pure_bind, show (0#2 == 0#2) = true from rfl, ite_true]
    exact hE2 u (same_trans e0 eu)
  have e01 := same_trans e0 e1
  refine lead_bindv (v := ()) ⟨t1, rfl, rfl, rfl, rfl, rfl⟩ fun t2 e2 => ?_
  have e02 := same_trans e01 e2
  refine lead_bindv (v := true) ?_ fun t3 e3 => ?_
  · refine keeps_bindv (rdH t2 e02) fun u eu => ?_
    simp only [hcr_tge_beq0, htge, pure_bind, Bool.not_false, ite_true]
    refine keeps_bindv (rdH u (same_trans e02 eu)) fun w _ => ?_
    simp only [hcr_amo_beq, hamo]; exact keeps_pure _ _
  refine lead_bindv (v := ()) ⟨t3, rfl, rfl, rfl, rfl, rfl⟩ fun t4 e4 => ?_
  have e04 := same_trans (same_trans e02 e3) e4
  refine lead_bindv (thisInstrAddr_keeps t4) fun t5 e5 => ?_
  have e05 := same_trans e04 e5
  have hpc : t4.regs._PC = s.regs._PC := by rw [e04.1]
  rw [hpc]
  obtain ⟨r0, hr0, hty, _⟩ := excSyndrome_keeps .Exception_SError t5
  refine lead_bindv hr0 fun t6 e6 => ?_
  have e06 := same_trans e05 e6
  refine lead_bindv (hRas t6 e06) fun t7 e7 => ?_
  have e07 := same_trans e06 e7
  cases ras
  · simp only [Bool.false_eq_true, ite_false]
    refine lead_bind_ex (Q := fun r : ExceptionRecord => r.exceptype = .Exception_SError)
      ⟨_, keeps_bindv ⟨_, rfl, rfl, rfl, rfl, rfl⟩ fun _ _ => keeps_pure _ _, ?_⟩
      fun r t8 hr _ => lead_refl _ _ _ ⟨r, hr, rfl⟩
    split <;> simp [hty]
  · simp only [ite_true]
    refine lead_bindv ⟨t7, rfl, rfl, rfl, rfl, rfl⟩ fun t8 _ => ?_
    exact lead_refl _ _ _ ⟨_, by simp [hty], rfl⟩

end IsaWitness.Std.Exception
