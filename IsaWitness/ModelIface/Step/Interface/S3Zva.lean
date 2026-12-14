/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3DcVa
public import IsaWitness.Cycle.Interface.L2

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.ModelIface.Step.S3DcVa

namespace IsaWitness.ModelIface.Step.S3Zva
set_option autoImplicit false

/-- DC ZVA block size in bytes, matching `Cycle.Proof.DcVa.zvaSize`. -/
def zvaSizeS (r : Regs) : Nat :=
  Sail.Int.toNatChecked
    (4 *i (2 ^i (BitVec.toNat (_get_DCZID_EL0_Type_BS (Register.DCZID_EL0.get r)))))

/-- DC ZVA descriptor built from `r`, matching `Cycle.Proof.DcVa.DcZeroDesc`. -/
def DcZeroDescS (r : Regs) (acc : AccessDescriptor) : Prop :=
  ∃ s0 t0 : State, s0.regs = r ∧ CreateAccDescDCZero false true s0 = .ok acc t0

/-- Generic DCZero translation contract matching `DcZeroTranslateContract`. -/
def DcZeroTrContract (W : Footprint) (sX : State) (Iw E : State → Prop) : Prop :=
  ∀ (acc : AccessDescriptor) (va : BitVec 64) (size : Int) (u : State),
    ExecInvW W sX u → DcZeroDescS u.regs acc →
    DcTrOutcome W sX u Iw E (AArch64_TranslateAddress va acc true size u)

/-- Byte-level ZVA store safety, matching `Cycle.Proof.DcVa.ZvaByteOK`. -/
def ZvaByteOKS (sX : State) (a : BitVec 56) : Prop :=
  (Sail.BitVec.castWidth (m := 40) (Sail.BitVec.extractLsb a 55 16) ==
    Sail.BitVec.castWidth (m := 40) (ZeroExtend1 (m := 40) UART_BASE)) = false ∧
  ∃ (va : BitVec 64) (c : Translate.Cfg) (acc : Translate.Access),
    Translate.cfgAt sX va = some c ∧ acc.fetch = false ∧ acc.write = true ∧
    ∃ alt ∈ (Translate.translate c (Translate.memOf sX) acc va).alts,
      ∃ pa attrs nG gp, alt.outcome = .ok pa attrs nG gp ∧ a.toNat / 4096 = pa / 4096

/-- Generic ZVA store frame, matching `Cycle.Proof.DcVa.ZvaStoreFrame`. -/
def ZvaStoreFrameS (W : Footprint) (sX : State) : Prop :=
  ∀ (acc : AccessDescriptor) (regval : BitVec 64) (u : State) (md : AddressDescriptor) (u' : State),
    ExecInvW W sX u → DcZeroDescS u.regs acc →
    AArch64_TranslateAddress (Align_bits regval (zvaSizeS u.regs)) acc true
      (zvaSizeS u.regs : Int) u = .ok md u' →
    IsFault md = false →
    ∀ i < zvaSizeS u.regs, ZvaByteOKS sX (md.paddress.address + BitVec.ofNat 56 i)

/-- [F] (D899): Step-layer EL0 `DC ZVA` leaf (`zva_sysLeafOK`). -/
class Facts : Prop where
  zva_leaf :
    ∀ {W : Footprint} {sX : State} {Iw E : State → Prop}
      (_ : Cycle.DataMemoryBacked sX)
      (_ : featureAt sX.regs .FEAT_MTE2 = false)
      (_ : ∀ u, ExecInvW W sX u → ZeroBlockWellFormed u.regs)
      (_ : ∀ u va fault before, ExecInvW W sX u →
        Exception.TranslationFaultShape fault →
        (fault.access.acctype == .AccessType_IFETCH) = false →
        before.regs = u.regs → before.tags = u.tags → Cycle.TakenInv sX before →
        ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
          E final)
      (_ : ∀ u target, ExecInvW W sX u →
        (target = 1#2 ∨ (target = 2#2 ∧ SimdAccess.el2At sX.regs = true)) →
        ∃ final,
          AArch64_SystemAccessTrap target 24 u = .error (.User (.Error_ExceptionTaken ())) final ∧
          E final)
      (_ : DcZeroTrContract W sX Iw E)
      (_ : ZvaStoreFrameS W sX)
      (el op0 : BitVec 2) (op1 : BitVec 3) (crn : BitVec 4) (op2 : BitVec 3) (crm : BitVec 4)
      (t : Int) (_ : 0 ≤ t ∧ t ≤ 31) (u : State) (_ : ExecInvW W sX u),
      StepOK (ExecInvW W sX) Iw E (DC_ZVA_SysOpsWrite_4df78ae16ed9b1bc el op0 op1 crn op2 crm t u)

end IsaWitness.ModelIface.Step.S3Zva
