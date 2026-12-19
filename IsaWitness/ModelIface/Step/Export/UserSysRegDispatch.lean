/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3SysRegDispatch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Arch.Interface.Open.FetchCongr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps
public import IsaWitness.ModelIface.Arch.Interface.S3TakeExcSveSme
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3SysRegW03A
public import IsaWitness.ModelIface.Step.Interface.S3SysRegW03B
import IsaWitness.ModelIface.Step.Cycle.Internal.SysReg.TrapReceipt

import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.WrapWrite
import IsaWitness.ModelIface.Step.Cycle.Internal.UserSysReg.WrapRead

public section
/-! Terminal system register dispatch with projected non-taken failures at empty footprint. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace IsaWitness.Export.UserSysRegDispatch
open ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.SysReg.Projected
open IsaWitness.ModelIface.Step.SysReg.Projected.WrapRead
open IsaWitness.ModelIface.Step.SysReg.Projected.WrapWrite
open IsaWitness.ModelIface.Step.SysReg.TrapReceipt
open IsaWitness.ModelIface.Step.S3SysRegDispatch
open IsaWitness.ModelIface.Step.S3DcVa

private theorem tdcc_of_extract (v : BitVec 64) (h : BitVec.extractLsb' 12 1 v = 1#1) :
    _get_MDSCR_EL1_Type_TDCC v = 1#1 := by
  unfold _get_MDSCR_EL1_Type_TDCC Sail.BitVec.extractLsb
  simpa [BitVec.extractLsb] using h

private theorem bit_zero_of_mask (v : BitVec 64) (h : v &&& 61#64 = 0#64) (k : Nat)
    (hk : (61#64 : BitVec 64).getLsbD k = true) : BitVec.extractLsb' k 1 v = 0#1 := by
  ext i hi
  have hi0 : i = 0 := by omega
  subst hi0
  have hb := congrArg (fun x : BitVec 64 => x.getLsbD k) h
  simpa [BitVec.getLsbD_extractLsb', hk] using hb

private theorem pmu_bits_of_mask (v : BitVec 64) (h : v &&& 61#64 = 0#64) :
    _get_PMUSERENR_EL0_Type_EN v = 0#1 ∧
    _get_PMUSERENR_EL0_Type_CR v = 0#1 ∧
    _get_PMUSERENR_EL0_Type_ER v = 0#1 ∧
    _get_PMUSERENR_EL0_Type_UEN v = 0#1 ∧
    _get_PMUSERENR_EL0_Type_IR v = 0#1 := by
  unfold _get_PMUSERENR_EL0_Type_EN _get_PMUSERENR_EL0_Type_CR
    _get_PMUSERENR_EL0_Type_ER _get_PMUSERENR_EL0_Type_UEN
    _get_PMUSERENR_EL0_Type_IR Sail.BitVec.extractLsb
  simp only [BitVec.extractLsb]
  exact ⟨bit_zero_of_mask v h 0 (by decide), bit_zero_of_mask v h 2 (by decide),
    bit_zero_of_mask v h 3 (by decide), bit_zero_of_mask v h 4 (by decide),
    bit_zero_of_mask v h 5 (by decide)⟩

section
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
  [IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3SysRegW.Facts03A]
  [IsaWitness.ModelIface.Step.S3SysRegW.Facts03B]

private theorem mkCtx {W : Footprint} {sX : State} {E : State → Prop}
    (hTrap : TrapAllOK W sX E) (hInv : DispatchInvs W sX) : SysRegCtx W sX E :=
  ⟨sysTrapOk_of_exc hTrap, hInv.spmOff, hInv.pmuSwOff,
    fun u hu =>
      let b := pmu_bits_of_mask _ (hInv.pmuUserOff u hu)
      ⟨b.1, b.2.2.1, b.2.1, b.2.2.2.1⟩,
    hInv.noPie, hInv.noPoe, tdcc_of_extract _ hInv.tdccSX⟩

private theorem mkEx {W : Footprint} {sX : State} (hInv : DispatchInvs W sX) :
    SysRegWriteExtra W sX :=
  ⟨hInv.hd, fun u hu =>
      let b := pmu_bits_of_mask _ (hInv.pmuUserOff u hu)
      let hCER := hu.1.1.1
      let hEF := hu.1.1.2.1
      { el0 := hCER.1.user.el0
        aarch64 := hCER.1.user.aarch64
        aa64el0 := hCER.1.user.aa64el0
        noA32 := hCER.1.user.noAArch32Above
        haltedFalse := hInv.haltedFalse u hu
        noSme := hEF.1.1.2.2.2.1
        noTme := hEF.1.2.1
        noRme := hEF.1.1.2.2.2.2.1
        noGcs := hEF.1.1.2.2.2.2.2.2.2.1
        noPie := hInv.hnoPieU u hu
        noPoe := hInv.hnoPoeU u hu
        spmOff := hInv.spmOff u hu
        pmuEn := b.1
        pmuCr := b.2.1
        pmuEr := b.2.2.1
        pmuUen := b.2.2.2.1
        pmuIr := b.2.2.2.2
        pmuSw := hInv.pmuSwOff u hu
        tdcc := tdcc_of_extract _ (hInv.htdcc u hu)
        cptrEl3Esm := hInv.hcptrEsm u hu
        scrEl3Pien := hInv.hscrPien u hu },
    hInv.hel3, fun u hu => tdcc_of_extract _ (hInv.htdcc u hu), hInv.hpien⟩

theorem sysRegRead_step :
    ∀ {W : Footprint} {sX : State} {E : State → Prop},
      TrapAllOK W sX E → DispatchInvs W sX →
      ∀ (op0 op1 crn crm op2 t : Int), (0 ≤ t ∧ t ≤ 31) →
        ((0 ≤ op0 ∧ op0 ≤ 3) ∧ (0 ≤ op1 ∧ op1 ≤ 7) ∧
          (0 ≤ crn ∧ crn ≤ 15) ∧ (0 ≤ crm ∧ crm ≤ 15) ∧ (0 ≤ op2 ∧ op2 ≤ 7)) →
        ¬ ((op0 = 1 ∨ op0 = 3) ∧ (crn = 11 ∨ crn = 15)) →
        ¬ (op0 = 3 ∧ op1 = 3 ∧ crn = 9 ∧ crm = 13 ∧ op2 = 2) →
        ∀ s, ExecInvW W sX s →
          StepOK (ExecW sX) (fun t => W = [] → projRegs t = projRegs sX) E (AArch64_SysRegRead op0
            op1 crn crm op2 t s) := by
  intro W sX E hTrap hInv op0 op1 crn crm op2 t ht hRange hNotImp hNotPmxev
  exact sysRegRead_gt (mkCtx hTrap hInv) hTrap (mkEx hInv)
    hInv.hd pmuMask_pwW pmuAcc_pwW op0 op1 crn crm op2 t ht hRange hNotImp hNotPmxev

theorem sysRegWrite_step :
    ∀ {W : Footprint} {sX : State} {E : State → Prop},
      TrapAllOK W sX E → DispatchInvs W sX →
      ∀ (op0 op1 crn crm op2 t : Int), (0 ≤ t ∧ t ≤ 31) →
        ((0 ≤ op0 ∧ op0 ≤ 3) ∧ (0 ≤ op1 ∧ op1 ≤ 7) ∧
          (0 ≤ crn ∧ crn ≤ 15) ∧ (0 ≤ crm ∧ crm ≤ 15) ∧ (0 ≤ op2 ∧ op2 ≤ 7)) →
        ¬ ((op0 = 1 ∨ op0 = 3) ∧ (crn = 11 ∨ crn = 15)) →
        (¬ (op0 = 3 ∧ op1 = 3 ∧ ((crn = 9 ∧ ((crm = 12 ∧ 0 ≤ op2 ∧ op2 ≤ 3) ∨
              (crm = 14 ∧ op2 = 3) ∨ (crm = 13 ∧ (op2 = 1 ∨ op2 = 2)))) ∨
            (crn = 14 ∧ 8 ≤ crm ∧ crm ≤ 15))) ∧
          ¬ (op0 = 3 ∧ op1 = 0 ∧ crn = 9 ∧ crm = 14 ∧ (op2 = 1 ∨ op2 = 2))) →
        ¬ (op0 = 2 ∧ op1 = 0 ∧ (crn = 0 ∧ op2 = 5 ∨ crn = 7 ∧ op2 = 6 ∧ (crm = 8 ∨ crm = 9))) →
        ¬ (op0 = 3 ∧ crn = 12 ∧ ((op1 = 0 ∧ crm = 8 ∧ op2 = 3) ∨
          (op1 = 0 ∧ crm = 12 ∧ (op2 = 3 ∨ op2 = 4)) ∨ (op1 = 6 ∧ crm = 12 ∧ op2 = 4))) →
        ∀ s, ExecInvW W sX s →
          StepOK (ExecW sX) (fun t => W = [] → projRegs t = projRegs sX) E (AArch64_SysRegWrite op0
            op1 crn crm op2 t s) := by
  intro W sX E hTrap hInv op0 op1 crn crm op2 t ht hRange hNotImp hNotPmu hNotDbg hNotGic
  exact sysRegWrite_gt (mkCtx hTrap hInv) hTrap (mkEx hInv)
    pmuMask_ps op0 op1 crn crm op2 t ht hRange hNotImp hNotPmu hNotDbg hNotGic

end
end IsaWitness.Export.UserSysRegDispatch
