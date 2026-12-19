/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroOperandPrefix

/-! # D378/A26/D1046: `ZeroOperandImage` — DC ZVA block base is `Align(X[Rt], zvaSize)` -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.ModelIface.Step.S3Zva
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]
variable [hDc : IsaWitness.ModelIface.Arch.S3DcTranslate.Facts]

private theorem bind_ok_elim_oi {α β : Type} {x : SailM α} {k : α → SailM β}
    {s t : State} {b : β} (h : (x >>= k) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.bind, ox] at h
  | ok a u => simp [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩

private theorem bind_okS_oi {α β : Type} {x : SailM α} {k : α → SailM β}
    {s s' : State} {a : α} (hx : x s = .ok a s') : (x >>= k) s = k a s' := by
  change EStateM.bind x k s = k a s'
  unfold EStateM.bind; rw [hx]

private theorem assert_okZ {s t : State} {u : Unit} (c : Bool) (msg : String)
    (h : ArmFull.assert c msg s = .ok u t) : t = s := by
  unfold ArmFull.assert at h
  cases c with
  | false => cases h
  | true => cases h; rfl

/-- Returning `AArch64_MemZero v .CacheType_Data` produces `ZeroBlockImage` of `v`. -/
theorem memZero_block_of_scope {sX u t : State} (v : BitVec 64)
    (mte : featureAt u.regs .FEAT_MTE2 = false)
    (tme : featureAt u.regs .FEAT_TME = false)
    (hCreate : ∃ acc u1, CreateAccDescDCZero false true u = .ok acc u1 ∧
      u1.regs = u.regs ∧ u1.mem = u.mem ∧ u1.tags = u.tags)
    (hScope : ∀ u1 acc, u1.regs = u.regs → u1.mem = u.mem → u1.tags = u.tags →
      CreateAccDescDCZero false true u = .ok acc u1 →
      ∃ c, DcScope u1 (Align_bits v (zvaSizeS u1.regs)) acc c ∧
        DcScope (bumpState 1677 u1) (Align_bits v (zvaSizeS u1.regs)) acc c)
    (hAbortNoOk : ∀ va f u1 u2, AArch64_Abort va f u1 ≠ .ok () u2)
    (hBytes : ∀ u1 acc (ad : AddressDescriptor) (u2 : State),
      u1.regs = u.regs → u1.mem = u.mem → u1.tags = u.tags →
      CreateAccDescDCZero false true u = .ok acc u1 →
      AArch64_TranslateAddress (Align_bits v (zvaSizeS u1.regs)) acc true
        (zvaSizeS u1.regs) (bumpState 1677 u1) = .ok ad u2 →
      IsFault ad = false →
      ∀ i < zvaSizeS u1.regs, ZvaByteOKS sX (ad.paddress.address + BitVec.ofNat 56 i))
    (h : AArch64_MemZero v .CacheType_Data u = .ok () t) :
    ∃ u1 acc, u1.regs = u.regs ∧ u1.mem = u.mem ∧ u1.tags = u.tags ∧
      CreateAccDescDCZero false true u = .ok acc u1 ∧ ZeroBlockImage u1 t v acc := by
  obtain ⟨acc, u1, hacc, r1, m1, g1⟩ := hCreate
  have hm : HaveMTE2Ext () u = .ok false u := by rw [HaveMTE2Ext, feature_run, mte]
  have hr : (ArmFull.readReg Register.DCZID_EL0 : SailM (BitVec 64)) u =
      .ok (Register.DCZID_EL0.get u.regs) u := rfl
  have e1 : ((CacheType.CacheType_Data == CacheType.CacheType_Tag) ||
      (CacheType.CacheType_Data == CacheType.CacheType_Data_Tag)) = false := by decide
  have e3 : (CacheType.CacheType_Data == CacheType.CacheType_Data) = true := by decide
  unfold AArch64_MemZero at h
  rw [bind_okS_oi hr] at h
  obtain ⟨_, u0, ha, h⟩ := bind_ok_elim_oi h
  cases assert_okZ _ _ ha
  rw [bind_okS_oi hm] at h
  simp only [e1, e3, Bool.false_eq_true, ↓reduceIte] at h
  rw [bind_okS_oi hacc] at h
  obtain ⟨c, hsc, hscZ⟩ := hScope u1 acc r1 m1 g1 hacc
  have hzdi := zeroData_image_of_scope (sX := sX) (r1 ▸ mte) (r1 ▸ tme) hsc hscZ hAbortNoOk
    (fun ad u2 => hBytes u1 acc ad u2 r1 m1 g1 hacc) (by rw [r1]; exact h)
  exact ⟨u1, acc, r1, m1, g1, hacc, hzdi⟩

/-- **ZeroOperandImage**: returning EL0 `DC ZVA, Xt` zeroes the block of `rd64 x s.regs`. -/
theorem dcZva_block_of_scope {sX s t : State} (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (x : BitVec 5)
    (hel0 : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (mte : featureAt s.regs .FEAT_MTE2 = false)
    (tme : featureAt s.regs .FEAT_TME = false)
    (hCreate : ∀ u, u.regs = s.regs → u.mem = s.mem → u.tags = s.tags →
      ∃ acc u1, CreateAccDescDCZero false true u = .ok acc u1 ∧
        u1.regs = u.regs ∧ u1.mem = u.mem ∧ u1.tags = u.tags)
    (hScope : ∀ u u1 acc, u.regs = s.regs → u.mem = s.mem → u.tags = s.tags →
      u1.regs = u.regs → u1.mem = u.mem → u1.tags = u.tags →
      CreateAccDescDCZero false true u = .ok acc u1 →
      ∃ c, DcScope u1 (Align_bits (rd64 x s.regs) (zvaSizeS u1.regs)) acc c ∧
        DcScope (bumpState 1677 u1) (Align_bits (rd64 x s.regs) (zvaSizeS u1.regs)) acc c)
    (hAbortNoOk : ∀ va f u1 u2, AArch64_Abort va f u1 ≠ .ok () u2)
    (hBytes : ∀ u u1 acc (ad : AddressDescriptor) (u2 : State),
      u.regs = s.regs → u.mem = s.mem → u.tags = s.tags →
      u1.regs = u.regs → u1.mem = u.mem → u1.tags = u.tags →
      CreateAccDescDCZero false true u = .ok acc u1 →
      AArch64_TranslateAddress (Align_bits (rd64 x s.regs) (zvaSizeS u1.regs)) acc true
        (zvaSizeS u1.regs) (bumpState 1677 u1) = .ok ad u2 →
      IsFault ad = false →
      ∀ i < zvaSizeS u1.regs, ZvaByteOKS sX (ad.paddress.address + BitVec.ofNat 56 i))
    (h : DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm x.toNat s = .ok () t) :
    ∃ u1 acc, u1.regs = s.regs ∧ u1.mem = s.mem ∧ u1.tags = s.tags ∧
      ZeroBlockImage u1 t (rd64 x s.regs) acc := by
  obtain ⟨u, r, m, -, g, hz⟩ :=
    zeroOpsPrefix_operand el op0 op1 crn op2 crm x s t hel0 h32 h64 h
  obtain ⟨u1, acc, r1, m1, g1, -, img⟩ :=
    memZero_block_of_scope (sX := sX) (rd64 x s.regs) (r ▸ mte) (r ▸ tme)
      (hCreate u r m g) (fun u1 acc r1 m1 g1 hacc => hScope u u1 acc r m g r1 m1 g1 hacc)
      hAbortNoOk (fun u1 acc ad u2 r1 m1 g1 hacc => hBytes u u1 acc ad u2 r m g r1 m1 g1 hacc) hz
  exact ⟨u1, acc, r1.trans r, m1.trans m, g1.trans g, img⟩

end IsaWitness.Std.Leak
