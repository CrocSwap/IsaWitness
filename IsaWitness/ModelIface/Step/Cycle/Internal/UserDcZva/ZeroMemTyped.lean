/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroLoopV3T
public import IsaWitness.ModelIface.Step.Cycle.Internal.UserDcZva.ZeroOperandPrefix

/-! # D369/A26/D1046: `ZeroMemTyped` + `ZeroCallTyped` (V3 quietness of MemZero & DC ZVA) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.ModelIface.Step.S3Zva

namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem bind_ok_elim_m {α β : Type} {x : SailM α} {k : α → SailM β}
    {s t : State} {b : β} (h : (x >>= k) s = .ok b t) :
    ∃ a u, x s = .ok a u ∧ k a u = .ok b t := by
  change EStateM.bind x k s = .ok b t at h
  cases ox : x s with
  | error e u => simp [EStateM.bind, ox] at h
  | ok a u => simp [EStateM.bind, ox] at h; exact ⟨a, u, rfl, h⟩

private theorem bind_okS_m {α β : Type} {x : SailM α} {k : α → SailM β}
    {s s' : State} {a : α} (hx : x s = .ok a s') : (x >>= k) s = k a s' := by
  change EStateM.bind x k s = k a s'
  unfold EStateM.bind; rw [hx]

private theorem assert_ok_m {s t : State} {u : Unit} (c : Bool) (msg : String)
    (h : ArmFull.assert c msg s = .ok u t) : t = s := by
  unfold ArmFull.assert at h
  cases c with
  | false => cases h
  | true => cases h; rfl

/-- **ZeroMemTyped**: returning `AArch64_MemZero v .CacheType_Data` is V3-empty & SVE-free. -/
theorem memZero_noDataV3 {u t : State} (v : BitVec 64)
    (mte : featureAt u.regs .FEAT_MTE2 = false)
    (tme : featureAt u.regs .FEAT_TME = false)
    (hCreate : ∃ acc u1, CreateAccDescDCZero false true u = .ok acc u1 ∧
      acc.acctype = .AccessType_DCZero ∧
      u1.regs = u.regs ∧ u1.mem = u.mem ∧ u1.events = u.events ∧ u1.tags = u.tags)
    (hAbortNoOk : ∀ va f u1 u2, AArch64_Abort va f u1 ≠ .ok () u2)
    (hWalk : ∀ u1 acc (ad : AddressDescriptor) (u2 : State),
      u1.regs = u.regs → u1.mem = u.mem → u1.events = u.events → u1.tags = u.tags →
      CreateAccDescDCZero false true u = .ok acc u1 →
      AArch64_TranslateAddress (Align_bits v (zvaSizeS u1.regs)) acc true
        (zvaSizeS u1.regs) (bumpState 1677 u1) = .ok ad u2 →
      u2.regs = u1.regs ∧ EventsPrefixZva (bumpState 1677 u1) u2 ∧
        dataVATraceV3 (eventDelta (bumpState 1677 u1) u2) = [] ∧
        NoSveDataZva (bumpState 1677 u1) u2)
    (h : AArch64_MemZero v .CacheType_Data u = .ok () t) :
    EventsPrefixZva u t ∧ dataVATraceV3 (eventDelta u t) = [] ∧ NoSveDataZva u t := by
  obtain ⟨acc, u1, hacc, hk, r1, m1, e1, g1⟩ := hCreate
  have hm : HaveMTE2Ext () u = .ok false u := by rw [HaveMTE2Ext, feature_run, mte]
  have hr : (ArmFull.readReg Register.DCZID_EL0 : SailM (BitVec 64)) u =
      .ok (Register.DCZID_EL0.get u.regs) u := rfl
  have e_tag : ((CacheType.CacheType_Data == CacheType.CacheType_Tag) ||
      (CacheType.CacheType_Data == CacheType.CacheType_Data_Tag)) = false := by decide
  have e_data : (CacheType.CacheType_Data == CacheType.CacheType_Data) = true := by decide
  unfold AArch64_MemZero at h
  rw [bind_okS_m hr] at h
  obtain ⟨_, u0, ha, h⟩ := bind_ok_elim_m h
  cases assert_ok_m _ _ ha
  rw [bind_okS_m hm] at h
  simp only [e_tag, e_data, Bool.false_eq_true, ↓reduceIte] at h
  rw [bind_okS_m hacc] at h
  obtain ⟨hp, hd, hns⟩ := dataMemZero_V3T v (Align_bits v (zvaSizeS u1.regs)) acc
    (zvaSizeS u1.regs) hk u1 t (r1 ▸ mte) (r1 ▸ tme) hAbortNoOk
    (fun ad u2 htr => hWalk u1 acc ad u2 r1 m1 e1 g1 hacc htr) (by rw [r1]; exact h)
  have hdel : eventDelta u t = eventDelta u1 t := by simp [eventDelta, e1]
  refine ⟨(EventsPrefixZva.of_eq e1).trans hp, ?_, ?_⟩
  · rw [hdel]; exact hd
  · intro e he; rw [hdel] at he; exact hns e he

/-- **ZeroCallTyped**: returning EL0 `DC_ZVA_SysOpsWrite` is V3-empty & SVE-free. -/
theorem dcZva_noDataV3 {s t : State} (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (x : BitVec 5)
    (hel0 : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (mte : featureAt s.regs .FEAT_MTE2 = false)
    (tme : featureAt s.regs .FEAT_TME = false)
    (hCreate : ∀ u, u.regs = s.regs → u.mem = s.mem → u.events = s.events → u.tags = s.tags →
      ∃ acc u1, CreateAccDescDCZero false true u = .ok acc u1 ∧
        acc.acctype = .AccessType_DCZero ∧
        u1.regs = u.regs ∧ u1.mem = u.mem ∧ u1.events = u.events ∧ u1.tags = u.tags)
    (hAbortNoOk : ∀ va f u1 u2, AArch64_Abort va f u1 ≠ .ok () u2)
    (hWalk : ∀ u u1 acc (ad : AddressDescriptor) (u2 : State),
      u.regs = s.regs → u.mem = s.mem → u.events = s.events → u.tags = s.tags →
      u1.regs = u.regs → u1.mem = u.mem → u1.events = u.events → u1.tags = u.tags →
      CreateAccDescDCZero false true u = .ok acc u1 →
      AArch64_TranslateAddress
        (Align_bits (IsaWitness.Std.Forms.AddSubShift.rd64 x s.regs) (zvaSizeS u1.regs))
        acc true (zvaSizeS u1.regs) (bumpState 1677 u1) = .ok ad u2 →
      u2.regs = u1.regs ∧ EventsPrefixZva (bumpState 1677 u1) u2 ∧
        dataVATraceV3 (eventDelta (bumpState 1677 u1) u2) = [] ∧
        NoSveDataZva (bumpState 1677 u1) u2)
    (h : DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm x.toNat s = .ok () t) :
    EventsPrefixZva s t ∧ dataVATraceV3 (eventDelta s t) = [] ∧ NoSveDataZva s t := by
  obtain ⟨u, r, m, e, g, hz⟩ :=
    zeroOpsPrefix_operand el op0 op1 crn op2 crm x s t hel0 h32 h64 h
  obtain ⟨hp, hd, hns⟩ := memZero_noDataV3 (IsaWitness.Std.Forms.AddSubShift.rd64 x s.regs)
    (r ▸ mte) (r ▸ tme) (hCreate u r m e g) hAbortNoOk
    (fun u1 acc ad u2 r1 m1 e1 g1 hacc htr => hWalk u u1 acc ad u2 r m e g r1 m1 e1 g1 hacc htr) hz
  have hdel : eventDelta s t = eventDelta u t := by simp [eventDelta, e]
  refine ⟨(EventsPrefixZva.of_eq e).trans hp, ?_, ?_⟩
  · rw [hdel]; exact hd
  · intro ev hev; rw [hdel] at hev; exact hns ev hev

end IsaWitness.Std.Leak
