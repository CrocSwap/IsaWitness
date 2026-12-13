/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Abt

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Proof of E3 v2 (IRQ entry hand-off). -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Exception.Drive
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000

theorem bit1_beq (y : BitVec 1) : (y == 1#1) = y.getLsbD 0 := by
  have hy := y.isLt
  obtain h | h : y.toNat = 0 ∨ y.toNat = 1 := by omega
  · have : y = 0#1 := BitVec.eq_of_toNat_eq (by simp [h])
    subst this; decide
  · have : y = 1#1 := BitVec.eq_of_toNat_eq (by simp [h])
    subst this; decide

theorem scr_irq_beq (x : BitVec 64) : (_get_SCR_EL3_Type_IRQ x == 1#1) = x.getLsbD 1 := by
  unfold _get_SCR_EL3_Type_IRQ; exact (bit1_beq _).trans (by simp [Sail.BitVec.extractLsb])
theorem hcr_tge_beq (x : BitVec 64) : (_get_HCR_EL2_Type_TGE x == 1#1) = x.getLsbD 27 := by
  unfold _get_HCR_EL2_Type_TGE; exact (bit1_beq _).trans (by simp [Sail.BitVec.extractLsb])
theorem hcr_imo_beq (x : BitVec 64) : (_get_HCR_EL2_Type_IMO x == 1#1) = x.getLsbD 4 := by
  unfold _get_HCR_EL2_Type_IMO; exact (bit1_beq _).trans (by simp [Sail.BitVec.extractLsb])

theorem cw63 (n : Nat) (hn : n = 63) (pc : BitVec 64) :
    Sail.BitVec.castWidth (Sail.BitVec.extractLsb pc n 0) = pc := by
  subst hn
  simp only [Sail.BitVec.castWidth, Sail.BitVec.extractLsb]
  apply BitVec.eq_of_toNat_eq
  simpa using pc.isLt

theorem pc_id (pc : BitVec 64) :
    Sail.BitVec.castWidth (Sail.BitVec.extractLsb pc (Sail.Int.toNatChecked (((64 : Nat) : Int) -
        1)) 0) = pc :=
  cw63 _ (by decide) pc

theorem thisInstrAddr_keeps (t : State) : Keeps (ThisInstrAddr 64) t t.regs._PC := by
  unfold ThisInstrAddr
  refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
  rw [← pc_id t.regs._PC]
  rfl

theorem bv2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have := x.isLt
  obtain h | h | h | h : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  · exact Or.inl (BitVec.eq_of_toNat_eq (by simp [h]))
  · exact Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by simp [h])))
  · exact Or.inr (Or.inr (Or.inl (BitVec.eq_of_toNat_eq (by simp [h]))))
  · exact Or.inr (Or.inr (Or.inr (BitVec.eq_of_toNat_eq (by simp [h]))))

theorem irqEntryV2 : IrqEntryV2 := by
  intro s h3 scr el2 tge imo hE3 hscr hE2 htge himo hcur
  have same_refl : Same s s := ⟨rfl, rfl, rfl, rfl⟩
  have same_trans : ∀ {a b c : State}, Same a b → Same b c → Same a c := fun h1 h2 =>
    ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
  unfold AArch64_TakePhysicalIRQException
  refine lead_bindv (v := h3 && scr) ?_ fun t1 e1 => ?_
  · refine keeps_bindv (hE3 s same_refl) fun t e => ?_
    cases h3
    · simp only [Bool.false_eq_true, ite_false, Bool.false_and]; exact keeps_pure _ _
    · simp only [ite_true, Bool.true_and]
      refine keeps_bindv (v := Register.SCR_EL3.get t.regs) ⟨t, rfl, rfl, rfl, rfl, rfl⟩ fun t' _ =>
          ?_
      rw [scr_irq_beq, e.1, hscr]; exact keeps_pure _ _
  have hr1 : t1.regs = s.regs := e1.1
  refine lead_bindv (v := ((s.regs.PSTATE.EL == 0#2 || s.regs.PSTATE.EL == 1#2) && el2 && (tge ||
      imo)))
    ?_ fun t2 e2 => ?_
  · refine keeps_bindv (v := t1.regs.PSTATE) ⟨t1, rfl, rfl, rfl, rfl, rfl⟩ fun t e => ?_
    have hc : t1.regs.PSTATE.EL = s.regs.PSTATE.EL := by rw [hr1]
    have et := same_trans e1 e
    have hrt : t.regs = s.regs := et.1
    rw [hc]
    -- the HCR tail: given EL2Enabled = true, the TGE / IMO test returns tge || imo
    have tail : ∀ u, Same s u → Keeps (do
        let w__7 ← readReg Register.HCR_EL2
        if (_get_HCR_EL2_Type_TGE w__7 == 1#1) = true then pure true else do
          let w__8 ← readReg Register.HCR_EL2
          pure (_get_HCR_EL2_Type_IMO w__8 == 1#1)) u (tge || imo) := by
      intro u eu
      refine keeps_bindv (v := Register.HCR_EL2.get u.regs) ⟨u, rfl, rfl, rfl, rfl, rfl⟩ fun u'
          eu' => ?_
      rw [hcr_tge_beq, eu.1, htge]
      cases tge
      · simp only [Bool.false_eq_true, ite_false, Bool.false_or]
        refine keeps_bindv (v := Register.HCR_EL2.get u'.regs) ⟨u', rfl, rfl, rfl, rfl, rfl⟩ fun u''
            _ => ?_
        rw [hcr_imo_beq, (same_trans eu eu').1, himo]; exact keeps_pure _ _
      · simp only [ite_true, Bool.true_or]; exact keeps_pure _ _
    have blk : ∀ u, Same s u → Keeps (do
        let b ← EL2Enabled ()
        if b = true then do
          let w__7 ← readReg Register.HCR_EL2
          if (_get_HCR_EL2_Type_TGE w__7 == 1#1) = true then pure true else do
            let w__8 ← readReg Register.HCR_EL2
            pure (_get_HCR_EL2_Type_IMO w__8 == 1#1)
        else pure false) u (el2 && (tge || imo)) := by
      intro u eu
      refine keeps_bindv (hE2 u eu) fun u' eu' => ?_
      cases el2
      · simp only [Bool.false_eq_true, ite_false, Bool.false_and]; exact keeps_pure _ _
      · simp only [ite_true, Bool.true_and]; exact tail u' (same_trans eu eu')
    rcases bv2_cases s.regs.PSTATE.EL with h | h | h | h <;> rw [h] <;>
      simp only [pure_bind, EL0, EL1, show (0#2 == 0#2) = true from rfl, show (1#2 == 0#2) = false
          from rfl,
        show (2#2 == 0#2) = false from rfl, show (3#2 == 0#2) = false from rfl, ite_true, ite_false,
        show (0#2 == 1#2) = false from rfl, show (1#2 == 1#2) = true from rfl,
        show (2#2 == 1#2) = false from rfl, show (3#2 == 1#2) = false from rfl,
        Bool.false_eq_true, Bool.true_or, Bool.false_or, Bool.true_and, Bool.false_and]
    · exact blk t et
    · refine keeps_bindv (v := true) (keeps_bindv (v := t.regs.PSTATE) ⟨t, rfl, rfl, rfl, rfl, rfl⟩
        fun u _ => by rw [hrt, h]; exact keeps_pure _ _) fun u eu => ?_
      simp only [ite_true]; exact blk u (same_trans et eu)
    · refine keeps_bindv (v := false) (keeps_bindv (v := t.regs.PSTATE) ⟨t, rfl, rfl, rfl, rfl, rfl⟩
        fun u _ => by rw [hrt, h]; exact keeps_pure _ _) fun u eu => ?_
      simp only [Bool.false_eq_true, ite_false]; exact keeps_pure _ _
    · refine keeps_bindv (v := false) (keeps_bindv (v := t.regs.PSTATE) ⟨t, rfl, rfl, rfl, rfl, rfl⟩
        fun u _ => by rw [hrt, h]; exact keeps_pure _ _) fun u eu => ?_
      simp only [Bool.false_eq_true, ite_false]; exact keeps_pure _ _
  have e12 := same_trans e1 e2
  refine lead_bindv (thisInstrAddr_keeps t2) fun t3 e3 => ?_
  have e13 := same_trans e12 e3
  obtain ⟨r0, hr0, hty, hsy⟩ := excSyndrome_keeps .Exception_IRQ t3
  refine lead_bindv hr0 fun t4 e4 => ?_
  have e14 := same_trans e13 e4
  have hpc : t2.regs._PC = s.regs._PC := by rw [e12.1]
  rw [hpc]
  have fin : ∀ (el cur : BitVec 2), irqTarget h3 scr el2 tge imo cur = el → ∀ u,
      Lead (AArch64_TakeException el r0 s.regs._PC ↑(128#8).toNat) u (fun Y =>
          ∃ rec : ExceptionRecord,
        rec.exceptype = .Exception_IRQ ∧ rec.syndrome = 0 ∧
        Y = AArch64_TakeException (irqTarget h3 scr el2 tge imo cur) rec s.regs._PC 0x80) :=
    fun el cur hel u => lead_refl _ _ _ ⟨r0, hty, hsy, by rw [hel]; rfl⟩
  cases hR : (h3 && scr)
  · simp only [Bool.false_eq_true, ite_false]
    have hr4 : t4.regs = s.regs := e14.1
    have hget : ∀ r : Regs, Register.PSTATE.get r = r.PSTATE := fun _ => rfl
    refine lead_bindv (keeps_bindv ⟨t4, rfl, rfl, rfl, rfl, rfl⟩ fun u _ =>
      keeps_bindv (keeps_pure _ u) fun u' _ => keeps_pure _ u') fun t5 e5 => ?_
    have hr5 : t5.regs = s.regs := (same_trans e14 e5).1
    rcases bv2_cases s.regs.PSTATE.EL with h | h | h | h
    rotate_left 3
    · rcases hcur with hc | hc
      · exact absurd h hc
      · rw [hR] at hc; exact absurd hc (by decide)
    · cases el2 <;> cases tge <;> cases imo <;> simp (config := { decide := true }) only [hr4, hget,
        h, EL0, EL1, EL2,
        Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
            Bool.true_or,
        Bool.false_or, ite_true, ite_false, Bool.false_eq_true] <;>
      first
      | (refine lead_bindv (v := t5.regs.PSTATE) ⟨t5, rfl, rfl, rfl, rfl, rfl⟩ fun t6 e6 => ?_
         simp only [hr5, hget, h]
         refine lead_bindv ⟨_, rfl, rfl, rfl, rfl, rfl⟩ fun t7 _ => ?_
         exact fin 2#2 _ (by rw [irqTarget, hR]; rfl) t7)
      | (refine lead_bindv (v := true) ?_ fun t6 _ => ?_
         · refine keeps_bindv ⟨t5, rfl, rfl, rfl, rfl, rfl⟩ fun u eu => ?_
           simp only [hr5, hget, h]
           simp (config := { decide := true }) only [EL0, EL1, pure_bind, ite_true, ite_false,
               Bool.false_eq_true]
           first
           | exact keeps_pure _ _
           | exact keeps_bindv ⟨u, rfl, rfl, rfl, rfl, rfl⟩ fun u' _ => by
               simp only [eu.1, hr5, hget, h]; exact keeps_pure _ _
         refine lead_bindv ⟨_, rfl, rfl, rfl, rfl, rfl⟩ fun t7 _ => ?_
         exact fin 1#2 _ (by rw [irqTarget, hR]; rfl) t7)
    · cases el2 <;> cases tge <;> cases imo <;> simp (config := { decide := true }) only [hr4, hget,
        h, EL0, EL1, EL2,
        Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
            Bool.true_or,
        Bool.false_or, ite_true, ite_false, Bool.false_eq_true] <;>
      first
      | (refine lead_bindv (v := t5.regs.PSTATE) ⟨t5, rfl, rfl, rfl, rfl, rfl⟩ fun t6 e6 => ?_
         simp only [hr5, hget, h]
         refine lead_bindv ⟨_, rfl, rfl, rfl, rfl, rfl⟩ fun t7 _ => ?_
         exact fin 2#2 _ (by rw [irqTarget, hR]; rfl) t7)
      | (refine lead_bindv (v := true) ?_ fun t6 _ => ?_
         · refine keeps_bindv ⟨t5, rfl, rfl, rfl, rfl, rfl⟩ fun u eu => ?_
           simp only [hr5, hget, h]
           simp (config := { decide := true }) only [EL0, EL1, pure_bind, ite_true, ite_false,
               Bool.false_eq_true]
           first
           | exact keeps_pure _ _
           | exact keeps_bindv ⟨u, rfl, rfl, rfl, rfl, rfl⟩ fun u' _ => by
               simp only [eu.1, hr5, hget, h]; exact keeps_pure _ _
         refine lead_bindv ⟨_, rfl, rfl, rfl, rfl, rfl⟩ fun t7 _ => ?_
         exact fin 1#2 _ (by rw [irqTarget, hR]; rfl) t7)
    · cases el2 <;> cases tge <;> cases imo <;> simp (config := { decide := true }) only [hr4, hget,
        h, EL0, EL1, EL2,
        Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
            Bool.true_or,
        Bool.false_or, ite_true, ite_false, Bool.false_eq_true]
      all_goals
        (refine lead_bindv (v := t5.regs.PSTATE) ⟨t5, rfl, rfl, rfl, rfl, rfl⟩ fun t6 e6 => ?_
         simp only [hr5, hget, h]
         refine lead_bindv ⟨_, rfl, rfl, rfl, rfl, rfl⟩ fun t7 _ => ?_
         exact fin 2#2 _ (by rw [irqTarget, hR]; rfl) t7)
  · simp only [ite_true]
    exact fin 3#2 _ (by rw [irqTarget, hR]; rfl) t4

end IsaWitness.Std.Exception
