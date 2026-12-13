/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Tail
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 (PC): the PC an exception BranchTo writes is AArch64_BranchAddr of the target at the current
EL, evaluated
after Hint_Branch (which writes only Branchtypetaken) and the AArch32 check. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

omit hMF in
def regsP (s : State) := s.regs
source_projection_frame ua32_regs : UsingAArch32 () using regsP

theorem extract64 (x : BitVec 64) : Sail.BitVec.extractLsb x 63 0 = x := by
  apply BitVec.eq_of_toNat_eq
  simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.extractLsb', Nat.mod_eq_of_lt x.isLt]

theorem branchTo_pc (target : BitVec 64) (u u' : State)
    (h : BranchTo target BranchType.BranchType_EXCEPTION false u = .ok () u') :
    ∃ (u1 ua : State) (v : BitVec 64) (ub : State), Hint_Branch BranchType.BranchType_EXCEPTION u =
        .ok () u1 ∧
      ua.regs = u1.regs ∧
      AArch64_BranchAddr target u.regs.PSTATE.EL ua = .ok v ub ∧ u'.regs._PC = v := by
  have l32 : (BitVec.length target == 32) = false := rfl
  have l64 : (BitVec.length target == 64) = true := rfl
  have hb : (BranchType.BranchType_EXCEPTION == BranchType.BranchType_DIR ||
      (BranchType.BranchType_EXCEPTION == BranchType.BranchType_INDIR ||
        (BranchType.BranchType_EXCEPTION == BranchType.BranchType_DIRCALL ||
          (BranchType.BranchType_EXCEPTION == BranchType.BranchType_INDCALL ||
            BranchType.BranchType_EXCEPTION == BranchType.BranchType_RET)))) = false := by decide
  simp only [BranchTo, Sail.BitVec.length, l32, l64, hb, Bool.and_false, Bool.false_eq_true,
      if_false, if_true,
    bind_assoc, pure_bind] at h
  obtain ⟨_, u1, h1, h⟩ := bind_ok h
  obtain ⟨w1, u2, h2, h⟩ := bind_ok h
  obtain ⟨_, u3, h3, h⟩ := bind_ok h
  obtain ⟨p, u4, h4, h⟩ := bind_ok h
  obtain ⟨v, u5, h5, h⟩ := bind_ok h
  have r2 : u2.regs = u1.regs := by have := ua32_regs u1; rw [h2] at this; exact this
  have r3 : u3 = u2 := by
    cases hw : (!w1) <;>
      simp [hw, ArmFull.assert, PreSail.assert, pure, EStateM.pure, throw, throwThe,
          MonadExceptOf.throw,
        EStateM.throw, bind, EStateM.bind, PreSail.sailThrow, sailThrow] at h3
    all_goals (try exact h3.symm)
  have r4 : p = u3.regs.PSTATE ∧ u4 = u3 := by
    simp [readReg, PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
        bind,
      EStateM.bind] at h4
    exact ⟨h4.1.symm, h4.2.symm⟩
  obtain ⟨rp, r4'⟩ := r4
  have hu1 : Hint_Branch BranchType.BranchType_EXCEPTION u = .ok () u1 := h1
  have hEL : u1.regs.PSTATE.EL = u.regs.PSTATE.EL := by
    simp [Hint_Branch, writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
      EStateM.modifyGet] at h1
    subst h1; rfl
  refine ⟨u1, u4, v, u5, hu1, by rw [r4', r3]; exact r2, ?_, ?_⟩
  · rw [rp, r3, r2, hEL, extract64] at h5; exact h5
  · obtain ⟨b1, u6, -, h⟩ := bind_ok h
    obtain ⟨w6, u7, -, h⟩ := bind_ok h
    obtain ⟨b8, u8, h8, h⟩ := bind_ok h
    have hpc : u8.regs._PC = v := by
      cases w6
      · rw [if_neg (by decide)] at h8
        simp [writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
            EStateM.modifyGet] at h8
        subst h8; rfl
      · rw [if_pos rfl] at h8
        obtain ⟨_, u9, -, h8⟩ := bind_ok h8
        simp [writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet,
            EStateM.modifyGet] at h8
        subst h8; rfl
    simp [writeReg, PreSail.writeReg, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet]
        at h
    subst h; exact hpc


/-- The PC written by `vecTail`: `AArch64_BranchAddr` of `VBAR[63:11] ++ vo[10:0]`, with VBAR read
  by `VBAR_read__1`. -/
theorem vecTail_pc (vo : Int) (u u' : State) (h : vecTail vo u = .ok () u') :
    ∃ (w : BitVec 64) (ua u1 ub : State) (v : BitVec 64) (uc : State),
      VBAR_read__1 () u = .ok w ua ∧ Hint_Branch BranchType.BranchType_EXCEPTION ua = .ok () u1 ∧
      ub.regs = u1.regs ∧
      AArch64_BranchAddr (Sail.BitVec.extractLsb w 63 11 +++ integer_subrange vo 10 0)
          ua.regs.PSTATE.EL ub
        = .ok v uc ∧ u'.regs._PC = v := by
  simp only [vecTail] at h
  obtain ⟨w, ua, hw, h⟩ := bind_ok h
  obtain ⟨u1, ub, v, uc, h1, hr, hb, hpc⟩ := branchTo_pc _ ua u' h
  exact ⟨w, ua, u1, ub, v, uc, hw, h1, hr, hb, hpc⟩


/-- The model's vector word `VBAR[63:11] ++ vo[10:0]` is the statement's `vectorAddr` shape. -/
theorem vecWord_eq (w : BitVec 64) (x : Int) :
    (Sail.BitVec.extractLsb w 63 11 +++ integer_subrange x 10 0) =
      BitVec.setWidth 64 (w.extractLsb' 11 53 ++ BitVec.ofInt 11 x) := by
  have hs : integer_subrange x 10 0 = BitVec.ofInt 11 x := by
    apply BitVec.eq_of_toNat_eq
    simp [integer_subrange, get_slice_int, Sail.BitVec.castWidth, BitVec.toNat_ofInt,
        Int.toNatChecked]
    omega
  have he : Sail.BitVec.extractLsb w 63 11 = w.extractLsb' 11 53 := by
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
  rw [hs, he]
  simp [BitVec.setWidth_eq]
  rfl
end IsaWitness.Std.Exception
