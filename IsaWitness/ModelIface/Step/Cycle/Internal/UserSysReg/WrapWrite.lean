/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.WrapWriteKit
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.AutoGenWrite

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Step.S3DcVa
open IsaWitness.ModelIface.Step.SysReg.Projected

namespace IsaWitness.ModelIface.Step.SysReg.Projected.WrapWrite
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000
set_option maxRecDepth 8000

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hFC : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [hCfg : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [hES : IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [h03A : IsaWitness.ModelIface.Step.S3SysRegW.Facts03A]
  [h03B : IsaWitness.ModelIface.Step.S3SysRegW.Facts03B]

/-- Full `AArch64_SysRegWrite` wrapper under the V2/D357 encoding scope. -/
theorem sysRegWrite_gt {W : Footprint} {sX : State} {E : State → Prop}
    (ctx : SysRegCtx W sX E) (hTrap : SysTrapExc W sX E) (ex : SysRegWriteExtra W sX)
    (hPmuMask : Ps W sX (PMUCounterMask ()))
    (op0 op1 crn crm op2 t : Int)
    (ht : 0 ≤ t ∧ t ≤ 31)
    (hRange : (0 ≤ op0 ∧ op0 ≤ 3) ∧ (0 ≤ op1 ∧ op1 ≤ 7) ∧
              (0 ≤ crn ∧ crn ≤ 15) ∧ (0 ≤ crm ∧ crm ≤ 15) ∧ (0 ≤ op2 ∧ op2 ≤ 7))
    (hNotImp : ¬ ((op0 = 1 ∨ op0 = 3) ∧ (crn = 11 ∨ crn = 15)))
    (hNotPmu : ¬ (op0 = 3 ∧ op1 = 3 ∧
        ((crn = 9 ∧ ((crm = 12 ∧ 0 ≤ op2 ∧ op2 ≤ 3) ∨ (crm = 14 ∧ op2 = 3) ∨
            (crm = 13 ∧ (op2 = 1 ∨ op2 = 2)))) ∨
          (crn = 14 ∧ 8 ≤ crm ∧ crm ≤ 15))) ∧
      ¬ (op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 14 ∧ (op2 = 1 ∨ op2 = 2)))
    (hNotDbg : ¬ (op0 = 2 ∧ op1 = 0 ∧
        ((crn = 0 ∧ op2 = 5) ∨ (crn = 7 ∧ op2 = 6 ∧ (crm = 8 ∨ crm = 9)))))
    (hNotGic : ¬ (op0 = 3 ∧ crn = 12 ∧
        ((op1 = 0 ∧ crm = 8 ∧ op2 = 3) ∨ (op1 = 0 ∧ crm = 12 ∧ (op2 = 3 ∨ op2 = 4)) ∨
          (op1 = 6 ∧ crm = 12 ∧ op2 = 4)))) :
    GT W sX E (AArch64_SysRegWrite op0 op1 crn crm op2 t) := by
  have hf1 : ((((op0 == 2) && (crn == 0)) && (op1 == 0)) && (op2 == 5)) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact hNotDbg ⟨h.1.1.1, h.1.2, Or.inl ⟨h.1.1.2, h.2⟩⟩
  have hf2 : (((((op0 == 3) && (crn == 12)) && (op1 == 0)) && (op2 == 4)) && (crm == 12)) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact hNotGic ⟨h.1.1.1.1, h.1.1.1.2, Or.inr (Or.inl ⟨h.1.1.2, h.2, Or.inr h.1.2⟩)⟩
  have hf3 : (((((op0 == 3) && (crn == 12)) && (op1 == 6)) && (op2 == 4)) && (crm == 12)) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact hNotGic ⟨h.1.1.1.1, h.1.1.1.2, Or.inr (Or.inr ⟨h.1.1.2, h.2, h.1.2⟩)⟩
  have hf4 : (((((op0 == 3) && (crn == 12)) && (op1 == 0)) && (op2 == 3)) && (crm == 8)) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact hNotGic ⟨h.1.1.1.1, h.1.1.1.2, Or.inl ⟨h.1.1.2, h.2, h.1.2⟩⟩
  have hf5 : (((((op0 == 3) && (crn == 12)) && (op1 == 0)) && (op2 == 3)) && (crm == 12)) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact hNotGic ⟨h.1.1.1.1, h.1.1.1.2, Or.inr (Or.inl ⟨h.1.1.2, h.2, Or.inl h.1.2⟩)⟩
  have hf6 : (((((op0 == 3) && (crn == 9)) && (op1 == 3)) && (op2 == 3)) &&
      ((crm == 12) || (crm == 14))) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      rcases h.2 with h12 | h14
      · exact hNotPmu.1 ⟨h.1.1.1.1, h.1.1.2, Or.inl ⟨h.1.1.1.2, Or.inl ⟨h12, by omega, by omega⟩⟩⟩
      · exact hNotPmu.1 ⟨h.1.1.1.1, h.1.1.2, Or.inl ⟨h.1.1.1.2, Or.inr (Or.inl ⟨h14, h.1.2⟩)⟩⟩
  have hf7 : (((((op0 == 3) && (crn == 9)) && (op1 == 3)) &&
      ((op2 == 1) || (op2 == 2))) && (crm == 12)) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      exact hNotPmu.1 ⟨h.1.1.1.1, h.1.1.2, Or.inl ⟨h.1.1.1.2, Or.inl ⟨h.2, by omega, by omega⟩⟩⟩
  have hf8 : (((((op0 == 3) && (crn == 9)) && (op1 == 0)) &&
      ((op2 == 1) || (op2 == 2))) && (crm == 14)) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      exact hNotPmu.2 ⟨h.1.1.1.1, h.1.1.2, h.1.1.1.2, h.2, h.1.2⟩
  have hf9 : (((((op0 == 3) && (crn == 9)) && (op1 == 3)) && (op2 == 0)) && (crm == 12)) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact hNotPmu.1 ⟨h.1.1.1.1, h.1.1.2, Or.inl ⟨h.1.1.1.2, Or.inl ⟨h.2, by omega, by omega⟩⟩⟩
  have hf10 : ((((op0 == 3) && (crn == 14)) && (op1 == 3)) &&
      ((Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b10#2) ||
       (Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b11#2))) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      have hcrm : 8 ≤ crm ∧ crm ≤ 15 := by
        have hc : crm = 0 ∨ crm = 1 ∨ crm = 2 ∨ crm = 3 ∨ crm = 4 ∨ crm = 5 ∨ crm = 6 ∨ crm = 7 ∨
            crm = 8 ∨ crm = 9 ∨ crm = 10 ∨ crm = 11 ∨ crm = 12 ∨ crm = 13 ∨ crm = 14 ∨ crm = 15 :=
              by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | omega | (rcases h.2 with h2 | h2 <;> cases h2)
      exact hNotPmu.1 ⟨h.1.1.1, h.1.2, Or.inr ⟨h.1.1.2, hcrm⟩⟩
  have hf10c : ((((op0 == 3) && (crn == 14)) && (op1 == 3)) &&
      ((Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b10#2) ||
       ((Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b11#2) &&
        ((Sail.BitVec.castWidth (m := 5) ((integer_subrange crm 1 0) +++ (integer_subrange op2 2
          0))) != 0b11111#5)))) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      have hcrm : 8 ≤ crm ∧ crm ≤ 15 := by
        have hc : crm = 0 ∨ crm = 1 ∨ crm = 2 ∨ crm = 3 ∨ crm = 4 ∨ crm = 5 ∨ crm = 6 ∨ crm = 7 ∨
            crm = 8 ∨ crm = 9 ∨ crm = 10 ∨ crm = 11 ∨ crm = 12 ∨ crm = 13 ∨ crm = 14 ∨ crm = 15 :=
              by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | omega | (rcases h.2 with h2 | ⟨h2, _⟩ <;> cases h2)
      exact hNotPmu.1 ⟨h.1.1.1, h.1.2, Or.inr ⟨h.1.1.2, hcrm⟩⟩
  have hf10b : ((((op0 == 3) && (op1 == 3)) && (crn == 14)) &&
      ((Sail.BitVec.castWidth (m := 2) (integer_subrange crm 3 2) == 0b11#2))) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      have hcrm : 8 ≤ crm ∧ crm ≤ 15 := by
        have hc : crm = 0 ∨ crm = 1 ∨ crm = 2 ∨ crm = 3 ∨ crm = 4 ∨ crm = 5 ∨ crm = 6 ∨ crm = 7 ∨
            crm = 8 ∨ crm = 9 ∨ crm = 10 ∨ crm = 11 ∨ crm = 12 ∨ crm = 13 ∨ crm = 14 ∨ crm = 15 :=
              by omega
        rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
          rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals first | omega | cases h.2
      exact hNotPmu.1 ⟨h.1.1.1, h.1.1.2, Or.inr ⟨h.1.2, hcrm⟩⟩
  have hf11 : (((((op0 == 3) && (op1 == 3)) && (crn == 9)) && (crm == 13)) &&
      ((op2 == 1) || (op2 == 2))) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
      exact hNotPmu.1 ⟨h.1.1.1.1, h.1.1.1.2, Or.inl ⟨h.1.1.2, Or.inr (Or.inr ⟨h.1.2, h.2⟩)⟩⟩
  have hf11_w57 : (if (((((op0 == 3) && (op1 == 3)) && (crn == 9)) && (crm == 13)) : Bool) then
      (if ((op2 == 2) : Bool) then (pure true : SailME Unit Bool)
       else if ((op2 == 1) : Bool) then
         (do
           let w__54 ← (( do readReg Register.PMSELR_EL0 ) : SailME Unit (BitVec 64) )
           (pure ((((_get_PMSELR_EL0_Type_SEL w__54) != 0b11111#5) : Bool))))
       else (pure false))
    else (pure false)) = pure false := by
    split
    · rename_i h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      have ho2 : (op2 == 2) = false := bool_eq_false_of_not_true fun h => by
        simp only [beq_iff_eq] at h
        exact hNotPmu.1 ⟨h1.1.1.1, h1.1.1.2, Or.inl ⟨h1.1.2, Or.inr (Or.inr ⟨h1.2, Or.inr h⟩)⟩⟩
      have ho1 : (op2 == 1) = false := bool_eq_false_of_not_true fun h => by
        simp only [beq_iff_eq] at h
        exact hNotPmu.1 ⟨h1.1.1.1, h1.1.1.2, Or.inl ⟨h1.1.2, Or.inr (Or.inr ⟨h1.2, Or.inl h⟩)⟩⟩
      simp only [ho2, ho1, Bool.false_eq_true, ↓reduceIte]
    · rfl
  have hf12 : (((((op0 == 2) && (op1 == 0)) && (crn == 7)) && (op2 == 6)) && (crm == 8)) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact hNotDbg ⟨h.1.1.1.1, h.1.1.1.2, Or.inr ⟨h.1.1.2, h.1.2, Or.inl h.2⟩⟩
  have hf13 : (((((op0 == 2) && (op1 == 0)) && (crn == 7)) && (op2 == 6)) && (crm == 9)) = false :=
    bool_eq_false_of_not_true fun h => by
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact hNotDbg ⟨h.1.1.1.1, h.1.1.1.2, Or.inr ⟨h.1.1.2, h.1.2, Or.inr h.2⟩⟩
  have hf12_dbg (tempxt : BitVec 64) :
      (if (((((op0 == 2) && (op1 == 0)) && (crn == 7)) && (op2 == 6)) : Bool) then
        (do
          let tempxt ← (( do
            if ((crm == 8) : Bool) then
              (do
                let w__75 ← (( do readReg Register.DBGCLAIMCLR_EL1 ) : SailME Unit (BitVec 64) )
                let tempxt :=
                  ((Sail.BitVec.updateSubrange tempxt 7 0
                    ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb w__75 7 0)) |||
                     (Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb tempxt 7 0)))) : BitVec
                    64)
                (pure (tempxt)))
            else (pure (tempxt)) ) : SailME Unit (BitVec 64) )
          if ((crm == 9) : Bool) then
            (do
              let w__76 ← (( do readReg Register.DBGCLAIMCLR_EL1 ) : SailME Unit (BitVec 64) )
              let tempxt :=
                ((Sail.BitVec.updateSubrange tempxt 7 0
                  ((Sail.BitVec.castWidth (m := 8) (Sail.BitVec.extractLsb w__76 7 0)) &&&
                   (Sail.BitVec.castWidth (m := 8) (Complement.complement
                      (Sail.BitVec.extractLsb tempxt 7 0))))) : BitVec 64)
              (pure (tempxt)))
          else (pure (tempxt)))
      else (pure (tempxt))) = pure tempxt := by
    split
    · rename_i h1
      simp only [Bool.and_eq_true, beq_iff_eq] at h1
      have hc8 : (crm == 8) = false := bool_eq_false_of_not_true fun h => by
        simp only [beq_iff_eq] at h
        exact hNotDbg ⟨h1.1.1.1, h1.1.1.2, Or.inr ⟨h1.1.2, h1.2, Or.inl h⟩⟩
      have hc9 : (crm == 9) = false := bool_eq_false_of_not_true fun h => by
        simp only [beq_iff_eq] at h
        exact hNotDbg ⟨h1.1.1.1, h1.1.1.2, Or.inr ⟨h1.1.2, h1.2, Or.inr h⟩⟩
      simp only [hc8, hc9, Bool.false_eq_true, ↓reduceIte, pure_bind]
    · rfl
  have hNotImpBV := notImpDef_bv op0 crn hRange.1 hRange.2.2.1 hNotImp
  have hel2 : (EL0 == EL2) = false := by decide
  have hel3 : (EL0 == EL3) = false := by decide
  intro s hs
  obtain ⟨vx, _, hvx_all⟩ := xRead64_det t ht s
  refine (?_ : GTMEAt W sX E s.regs _) s hs rfl
  simp only [hf1, hf2, hf3, hf4, hf5, hf6, hf7, hf8, hf9, hf10, hf10b, hf10c, hf11, hf11_w57, hf12,
    hf13, hf12_dbg,
    Bool.false_eq_true, ↓reduceIte]
  all_goals (repeat (first
    | (with_reducible apply gtmeAt_bind_assoc)
    | (with_reducible apply gtmeAt_bind_pure)
    | (with_reducible apply gtmeAt_ite_false)
    | (with_reducible apply gtmeAt_bind_throw_undef)
    | (proj_guard_bind_have; with_reducible apply gtmeAt_bind_have)
    | (with_reducible apply gtmeAt_bind_xRead64 hvx_all; try simp only [bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte])
    | ((with_reducible apply gtmeAt_bind_readPSTATE); intro _ hEL;
        try simp only [hEL, hel2, hel3, Bool.false_eq_true, ↓reduceIte])
    | (with_reducible refine gtmeAt_bind_ps (ps_occLabel _) fun _ => ?_)
    | (with_reducible refine gtmeAt_bind_ps (ps_undef_int _) fun _ => ?_)
    | (with_reducible refine gtmeAt_bind_ps (ps_undef_bv _ _) fun _ => ?_)
    | (with_reducible refine gtmeAt_bind_ps (ps_undef_bool _) fun _ => ?_)
    | (with_reducible refine gtmeAt_bind_ps (ps_readReg _) fun _ => ?_)
    | (with_reducible refine gtmeAt_bind_ps hPmuMask fun _ => ?_)
    | (with_reducible refine gtmeAt_ite_bind_same (psOrGTME_amcgcr_then crm op2) ?_)
    | (with_reducible apply gtmeAt_bind_ite <;>
        (intro hc;
         try (simp only [Bool.false_eq_true, Bool.false_and, Bool.and_false,
           hf11, hf12, hf13] at hc; done);
         try simp only [Bool.false_eq_true, ↓reduceIte, hf11, hf12, hf13]))))
  all_goals (repeat (first
    | (with_reducible apply gtmeAt_bind_assoc)
    | (with_reducible apply gtmeAt_bind_pure)
    | (with_reducible apply gtmeAt_ite_false)
    | (with_reducible apply gtmeAt_bind_throw_undef)
    | (proj_guard_bind_have; with_reducible apply gtmeAt_bind_have)
    | (with_reducible apply gtmeAt_bind_xRead64 hvx_all; try simp only [bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte])
    | ((with_reducible apply gtmeAt_bind_readPSTATE); intro _ hEL;
        try simp only [hEL, hel2, hel3, Bool.false_eq_true, ↓reduceIte])
    | (with_reducible refine gtmeAt_bind_ps (ps_occLabel _) fun _ => ?_)
    | (with_reducible refine gtmeAt_bind_ps (ps_undef_int _) fun _ => ?_)
    | (with_reducible refine gtmeAt_bind_ps (ps_undef_bv _ _) fun _ => ?_)
    | (with_reducible refine gtmeAt_bind_ps (ps_undef_bool _) fun _ => ?_)
    | (with_reducible refine gtmeAt_bind_ps (ps_readReg _) fun _ => ?_)
    | (with_reducible refine gtmeAt_bind_ps hPmuMask fun _ => ?_)
    | (with_reducible refine gtmeAt_ite_bind_same (psOrGTME_amcgcr_then crm op2) ?_)
    | (with_reducible apply gtmeAt_bind_ite <;>
        (intro hc;
         try (simp only [Bool.false_eq_true, Bool.false_and, Bool.and_false,
           hf11, hf12, hf13] at hc; done);
         try simp only [Bool.false_eq_true, ↓reduceIte, hf11, hf12, hf13]))))
  all_goals (
    by_cases hpost : WritePostEnc op0 op1 crn crm op2
    · exact gtmeAt_bind_restoringXt_noOk (autoGenWrite_noOk_of_postEnc hTrap ex op0 op1 crn crm op2
      t hpost) _
    · have hp1 : (((((crm == 0) && (crn == 1)) && (op0 == 2)) && (op1 == 0)) && (op2 == 4)) = false
      :=
        bool_eq_false_of_not_true fun h => by
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact hpost (Or.inl ⟨h.1.1.2, h.1.2, h.1.1.1.2, h.1.1.1.1, h.2⟩)
      have hp3 : (((((op0 == 3) && (crn == (BitVec.toNat 0xC#4))) &&
          (((op1 == 6) || (op1 == 4)) || (op1 == 0))) && (crm == 11)) &&
          (((op2 == 5) || (op2 == 6)) || (op2 == 7))) = false :=
        bool_eq_false_of_not_true fun h => by
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          have hc12 : (BitVec.toNat 0xC#4 : Int) = 12 := by decide
          exact hpost (Or.inr (Or.inr (Or.inl ⟨h.1.1.1.1, by omega, by omega, h.1.2, by omega⟩)))
      have hp4 : (((((op0 == 3) && (crn == 9)) && (op1 == 3)) && (op2 == 4)) && (crm == 12)) = false
        :=
        bool_eq_false_of_not_true fun h => by
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact hpost (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1.1, h.1.1.2, h.1.1.1.2, h.2,
            h.1.2⟩))))
      have hp5 : (((((op0 == 2) && (crn == 0)) && (op1 == 3)) && (op2 == 0)) && (crm == 5)) = false
        :=
        bool_eq_false_of_not_true fun h => by
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact hpost (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1.1, h.1.1.2, h.1.1.1.2, Or.inr
            h.2, h.1.2⟩)))))
      have hp6 : (((((op0 == 2) && (crn == 0)) && (op1 == 3)) && (op2 == 0)) && (crm == 4)) = false
        :=
        bool_eq_false_of_not_true fun h => by
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact hpost (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1.1, h.1.1.2, h.1.1.1.2, Or.inl
            h.2, h.1.2⟩)))))
      have hp7 : (((((op0 == 3) && (crn == 12)) && (op1 == 4)) && (op2 == 7)) && (crm == 11)) =
        false :=
        bool_eq_false_of_not_true fun h => by
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact hpost (Or.inr (Or.inr (Or.inl ⟨h.1.1.1.1, h.1.1.1.2, Or.inr (Or.inl h.1.1.2), h.2,
            Or.inr (Or.inr h.1.2)⟩)))
      have hp8 : (((((op0 == 3) && (crn == 4)) && (op1 == 0)) && (op2 == 0)) && (crm == 6)) = false
        :=
        bool_eq_false_of_not_true fun h => by
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact hpost (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1.1, h.1.1.2,
            h.1.1.1.2, h.2, h.1.2⟩))))))
      have hp9 : (((((op0 == 3) && (crn == 12)) && (op1 == 0)) && (op2 == 6)) && (crm == 12)) =
        false :=
        bool_eq_false_of_not_true fun h => by
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact hpost (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1.1, h.1.1.2,
            h.1.1.1.2, h.2, Or.inl h.1.2⟩)))))))
      have hp10 : (((((op0 == 3) && (crn == 12)) && (op1 == 0)) && (op2 == 7)) && (crm == 12)) =
        false :=
        bool_eq_false_of_not_true fun h => by
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          exact hpost (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1.1.1.1, h.1.1.2,
            h.1.1.1.2, h.2, Or.inr h.1.2⟩)))))))
      have hp11 : (((((op0 == 3) && (crn == (BitVec.toNat 0xC#4))) &&
          (((op1 == 6) || (op1 == 4)) || (op1 == 0))) && (op2 == 2)) && (crm == 0)) = false :=
        bool_eq_false_of_not_true fun h => by
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          have hc12 : (BitVec.toNat 0xC#4 : Int) = 12 := by decide
          exact hpost (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1.1.1.1, by omega,
            by omega, h.2, h.1.2⟩)))))))
      by_cases htrc : (((((op0 == 2) && (op1 == 1)) && (crn == 7)) && (op2 == 6)) = true)
      · have htrc' := htrc
        simp only [Bool.and_eq_true, beq_iff_eq] at htrc'
        have hc8 : (crm == 8) = false := bool_eq_false_of_not_true fun h => by
          simp only [beq_iff_eq] at h
          exact hpost (Or.inr (Or.inl ⟨htrc'.1.1.1, htrc'.1.1.2, htrc'.1.2, Or.inl h, htrc'.2⟩))
        have hc9 : (crm == 9) = false := bool_eq_false_of_not_true fun h => by
          simp only [beq_iff_eq] at h
          exact hpost (Or.inr (Or.inl ⟨htrc'.1.1.1, htrc'.1.1.2, htrc'.1.2, Or.inr h, htrc'.2⟩))
        simp only [hp1, htrc, hc8, hc9, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11,
          Bool.false_eq_true, Bool.false_and, ↓reduceIte, bind_pure, pure_bind]
        exact gtmeAt_bind_restoringXt_pure (AutoGenWrite.autoGen_sysRegWrite_gt ctx ex EL0 _ _ _ _ _
          t ht
          (unalloc_sysReg_gt hTrap _ _ _ _ _ false t hNotImpBV))
      · have htrcf : ((((op0 == 2) && (op1 == 1)) && (crn == 7)) && (op2 == 6)) = false :=
          bool_eq_false_of_not_true htrc
        simp only [hp1, htrcf, hp3, hp4, hp5, hp6, hp7, hp8, hp9, hp10, hp11,
          Bool.false_eq_true, Bool.false_and, ↓reduceIte, bind_pure, pure_bind]
        exact gtmeAt_bind_restoringXt_pure (AutoGenWrite.autoGen_sysRegWrite_gt ctx ex EL0 _ _ _ _ _
          t ht
          (unalloc_sysReg_gt hTrap _ _ _ _ _ false t hNotImpBV))
  )

end IsaWitness.ModelIface.Step.SysReg.Projected.WrapWrite
