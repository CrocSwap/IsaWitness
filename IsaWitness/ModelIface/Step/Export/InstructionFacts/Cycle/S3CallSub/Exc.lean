/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0024
public import ArmFull.Fn.M0246
public import ArmFull.Fn.M0250
public import ArmFull.Fn.M0251
public import ArmFull.Fn.M0252
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Arch.Interface.S3TakeExcSveSme
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Cycle.Internal.S3CallSub.Exc

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3CallSub.Exc
set_option autoImplicit false

theorem el2Enabled_eq_el2At' :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [hSve : IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts] (s : IsaWitness.Std.State),
      IsaWitness.Std.Regime.noAArch32Above s.regs →
        Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_AA64EL0) Bool.true →
          Eq.{1} (Prod.fst.{0, 0} (IsaWitness.Std.Regime.el2Enabled s))
            (IsaWitness.Std.SimdAccess.el2At s.regs) :=
  @_root_.IsaWitness.ModelIface.Step.S3CallSub.el2Enabled_eq_el2At'

theorem fpTrap_handoff :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [hSve : IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts] (target : BitVec (2 : Nat))
      (s : IsaWitness.Std.State),
      IsaWitness.Std.Regime.noAArch32Above s.regs →
        Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_AA64EL0) Bool.true →
          Eq.{1} s.regs.PSTATE.nRW (BitVec.ofNat (1 : Nat) (0 : Nat)) →
            IsaWitness.ModelIface.Lead (ArmFull.Functions.AArch64_AdvSIMDFPAccessTrap target) s
              fun (next : ArmFull.SailM Unit) =>
              Exists.{1} fun (record : ArmFull.ExceptionRecord) =>
                Exists.{1} fun (el : BitVec (2 : Nat)) =>
                  And
                    (Or
                      (And (Eq.{1} el ArmFull.Functions.EL2)
                        (And (Eq.{1} (IsaWitness.Std.SimdAccess.el2At s.regs) Bool.true)
                          (Eq.{1} record.exceptype ArmFull.Exception.Exception_Uncategorized)))
                      (And (Eq.{1} el target)
                        (Eq.{1} record.exceptype ArmFull.Exception.Exception_AdvSIMDFPAccessTrap)))
                    (And (Eq.{1} record.pavalid Bool.false)
                      (Eq.{1} next
                        (ArmFull.Functions.AArch64_TakeException el record s.regs._PC (0 : Int)))) :=
  @_root_.IsaWitness.ModelIface.Step.S3CallSub.fpTrap_handoff

theorem spAlign_handoff :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [hSve : IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts] (s : IsaWitness.Std.State),
      Eq.{1} s.regs.PSTATE.EL ArmFull.Functions.EL0 →
        IsaWitness.Std.Regime.noAArch32Above s.regs →
          Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_AA64EL0) Bool.true →
            have tg :=
              ite.{1}
                (Eq.{1}
                  ((IsaWitness.Std.SimdAccess.el2At s.regs).and
                    (IsaWitness.Std.SimdAccess.hcrTge s.regs))
                  Bool.true)
                ArmFull.Functions.EL2 ArmFull.Functions.EL1;
            IsaWitness.ModelIface.Lead (ArmFull.Functions.AArch64_SPAlignmentFault Unit.unit) s
              fun (next : ArmFull.SailM Unit) =>
              Exists.{1} fun (record : ArmFull.ExceptionRecord) =>
                And (Eq.{1} record.exceptype ArmFull.Exception.Exception_SPAlignment)
                  (And (Eq.{1} record.pavalid Bool.false)
                    (Eq.{1} next
                      (ArmFull.Functions.AArch64_TakeException tg record s.regs._PC (0 : Int)))) :=
  @_root_.IsaWitness.ModelIface.Step.S3CallSub.spAlign_handoff

theorem swBrk_handoff :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [hSve : IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts] (imm : BitVec (16 : Nat))
      (s : IsaWitness.Std.State),
      Eq.{1} s.regs.PSTATE.EL ArmFull.Functions.EL0 →
        IsaWitness.Std.Regime.noAArch32Above s.regs →
          Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_AA64EL0) Bool.true →
            have tg :=
              ite.{1}
                (Eq.{1}
                  ((IsaWitness.Std.SimdAccess.el2At s.regs).and
                    ((IsaWitness.Std.SimdAccess.hcrTge s.regs).or
                      (BEq.beq.{0}
                        (ArmFull.Functions._get_MDCR_EL2_Type_TDE
                          (ArmFull.Register.MDCR_EL2.get s.regs))
                        (BitVec.ofNat (1 : Nat) (1 : Nat)))))
                  Bool.true)
                ArmFull.Functions.EL2 ArmFull.Functions.EL1;
            IsaWitness.ModelIface.Lead (ArmFull.Functions.AArch64_SoftwareBreakpoint imm) s
              fun (next : ArmFull.SailM Unit) =>
              Exists.{1} fun (record : ArmFull.ExceptionRecord) =>
                And (Eq.{1} record.exceptype ArmFull.Exception.Exception_SoftwareBreakpoint)
                  (And (Eq.{1} record.pavalid Bool.false)
                    (Eq.{1} next
                      (ArmFull.Functions.AArch64_TakeException tg record s.regs._PC (0 : Int)))) :=
  @_root_.IsaWitness.ModelIface.Step.S3CallSub.swBrk_handoff

theorem sysTrap0724_handoff :
    ∀ [IsaWitness.ModelIface.Step.StepFacts]
      [hSve : IsaWitness.ModelIface.Arch.S3TakeExcSveSme.Facts] (target : BitVec (2 : Nat))
      (ec : Int) (s : IsaWitness.Std.State),
      Eq.{1} s.regs.PSTATE.EL ArmFull.Functions.EL0 →
        Ne.{1} target ArmFull.Functions.EL0 →
          Eq.{1} (IsaWitness.Std.Regime.haveEL s.regs target) Bool.true →
            Eq.{1} s.regs.PSTATE.nRW (BitVec.ofNat (1 : Nat) (0 : Nat)) →
              Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_AA64EL0) Bool.true →
                Or (Eq.{1} ec (0 : Int)) (Or (Eq.{1} ec (7 : Int)) (Eq.{1} ec (24 : Int))) →
                  IsaWitness.ModelIface.Lead (ArmFull.Functions.AArch64_SystemAccessTrap target ec)
                    s fun (next : ArmFull.SailM Unit) =>
                    Exists.{1} fun (record : ArmFull.ExceptionRecord) =>
                      And
                        (Or (Eq.{1} record.exceptype ArmFull.Exception.Exception_Uncategorized)
                          (Or
                            (Eq.{1} record.exceptype
                              ArmFull.Exception.Exception_AdvSIMDFPAccessTrap)
                            (Eq.{1} record.exceptype
                              ArmFull.Exception.Exception_SystemRegisterTrap)))
                        (And (Eq.{1} record.pavalid Bool.false)
                          (Eq.{1} next
                            (ArmFull.Functions.AArch64_TakeException target record s.regs._PC
                              (0 : Int)))) :=
  @_root_.IsaWitness.ModelIface.Step.S3CallSub.sysTrap0724_handoff

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.S3CallSub.Exc
