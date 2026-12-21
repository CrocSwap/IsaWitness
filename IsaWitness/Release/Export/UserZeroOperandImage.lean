/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroOperandImage
public import IsaWitness.ModelIface.Step.Export.UserDcZvaB
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.DcTranslate

/-! # DC ZVA operand (#207): tie `X[Rt]` operand to `ZeroBlockImage` for DC ZVA -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.ModelIface.Step.S3Zva IsaWitness.Std.Leak
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Release.Export.UserZeroOperandImage
set_option autoImplicit false

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier

/-- **D1210 `ZeroOperandImage` (Row 207)**: returning EL0 `DC ZVA, Xt` zeroes the aligned block
of `rd64 x s.regs` (`ZeroBlockImage u1 t (rd64 x s.regs) acc`), completely closed down to Sail. -/
theorem dcZva_block_of_scope_closed {sX s t : State} (el op0 : BitVec 2) (op1 : BitVec 3)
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
      ZeroBlockImage u1 t (rd64 x s.regs) acc :=
  IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.UserDcZva.ZeroOperandImage.dcZva_block_of_scope el op0 op1 crn op2 crm x
    hel0 h32 h64 mte tme hCreate hScope hAbortNoOk hBytes h

end IsaWitness.Release.Export.UserZeroOperandImage
end
