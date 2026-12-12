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
public import IsaWitness.Std.Cycle.Proof.ZeroOperandPrefix
public import IsaWitness.Std.Cycle.Proof.ZeroDataImage
public import IsaWitness.Std.Cycle.Proof.ZeroControls
import IsaWitness.Std.Cycle.Proof.S3SysOpsWCall
import all IsaWitness.Std.Cycle.Proof.DcVa.Zva
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

/-! # D378/A26 ZeroOperandImage: the DC ZVA block base is `Align(X[Rt], zvaSize)`

`memZero_block`: at a strong state, a returning `AArch64_MemZero v .CacheType_Data` is a `ZeroBlockImage` of `v` with
the model-built DC ZVA descriptor. `dcZva_block`: a returning EL0 `DC_ZVA_SysOpsWrite` with operand register `x` is a
`ZeroBlockImage` of `rd64 x s.regs`, the actual `X[Rt]` at the call state. So the zeroed block's base is
`Align_bits (X[Rt]) (zvaSize s.regs)`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof.DcVa
open IsaWitness.Std.Forms.AddSubShift (rd64)
namespace IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem assert_okZ {s t : State} {u : Unit} (c : Bool) (msg : String)
    (h : ArmFull.assert c msg s = .ok u t) : t = s := by
  unfold ArmFull.assert at h
  cases c with
  | false => cases h
  | true => cases h; rfl

/-- **A returning data `AArch64_MemZero v` at a strong state is the `ZeroBlockImage` of `v`.** -/
public theorem memZero_block {W : Footprint} {sX u t : State} (gap : GapCtx W sX) (inv : ExecInvW W sX u)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20) (v : BitVec 64)
    (h : AArch64_MemZero v .CacheType_Data u = .ok () t) :
    ∃ u1 acc, u1.regs = u.regs ∧ u1.mem = u.mem ∧ u1.tags = u.tags ∧ DcZeroDesc u.regs acc ∧
      ZeroBlockImage u1 t v acc := by
  obtain ⟨_, _, _, _, _, mte, tme⟩ := zero_controls gap inv host
  have uc := SysOpsW.userCtx_of_strong inv.1.1
  obtain ⟨acc, u1, hacc, r1, m1, g1⟩ := Mem.createAccDescDCZero_same false true u uc.el0 uc.noAArch32Above
    uc.aa64el0 uc.securityEncoding uc.aarch64 tme
  have hd : DcZeroDesc u.regs acc := ⟨u, u1, rfl, hacc⟩
  have hm : HaveMTE2Ext () u = .ok false u := by rw [HaveMTE2Ext, feature_run, mte]
  have hr : (ArmFull.readReg Register.DCZID_EL0 : SailM (BitVec 64)) u =
      .ok (Register.DCZID_EL0.get u.regs) u := by
    first | rfl | simp only [ArmFull.readReg, PreSail.readReg_apply]
  have e1 : ((CacheType.CacheType_Data == CacheType.CacheType_Tag) ||
      (CacheType.CacheType_Data == CacheType.CacheType_Data_Tag)) = false := by decide
  have e2 : ((CacheType.CacheType_Data == CacheType.CacheType_Data) ||
      (CacheType.CacheType_Data == CacheType.CacheType_Data_Tag)) = true := by decide
  have e3 : (CacheType.CacheType_Data == CacheType.CacheType_Data) = true := by decide
  unfold AArch64_MemZero at h
  rw [Regime.bind_okS hr] at h
  obtain ⟨_, u0, ha, h⟩ := bind_ok_elim h
  cases assert_okZ _ _ ha
  rw [Regime.bind_okS hm] at h
  simp only [e1, e2, e3, Bool.false_eq_true, ↓reduceIte, pure_bind] at h
  rw [Regime.bind_okS hacc] at h
  have i1 : ExecInvW W sX u1 := execInvW_same r1 m1 g1 inv
  exact ⟨u1, acc, r1, m1, g1, hd, zeroData_image gap i1 host (r1 ▸ hd) (by rw [r1]; exact h)⟩

/-- **ZeroOperandImage.** A returning EL0 `DC ZVA, Xt` at a strong state zeroes the block of the actual operand
`rd64 x s.regs`: a `ZeroBlockImage` from a state `u` with the call state's registers, memory and tags. -/
public theorem dcZva_block {W : Footprint} {sX s t : State} (gap : GapCtx W sX) (inv : ExecInvW W sX s)
    (host : Translate.runVal (TranslationRegime EL0) sX = some .Regime_EL20) (el op0 : BitVec 2) (op1 : BitVec 3)
    (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4) (x : BitVec 5)
    (h : DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm x.toNat s = .ok () t) :
    ∃ u acc, u.regs = s.regs ∧ u.mem = s.mem ∧ u.tags = s.tags ∧ DcZeroDesc s.regs acc ∧
      ZeroBlockImage u t (rd64 x s.regs) acc := by
  have uc := SysOpsW.userCtx_of_strong inv.1.1
  obtain ⟨u, r, m, -, g, hz⟩ := zeroOpsPrefix_operand el op0 op1 crn op2 crm x s t uc.el0 h
  obtain ⟨u1, acc, r1, m1, g1, hd, img⟩ := memZero_block gap (execInvW_same r m g inv) host _ hz
  exact ⟨u1, acc, r1.trans r, m1.trans m, g1.trans g, r ▸ hd, img⟩

end IsaWitness.Std.Leak
