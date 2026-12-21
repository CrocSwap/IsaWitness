/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0036
public import ArmFull.Fn.M0246
public import ArmFull.Fn.M0251
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Svc
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.UndefEntry
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Cycle.ThisInstrA64Defs
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.SvcCallEntry

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.SvcCallEntry
set_option autoImplicit false

theorem svc_handoff_with_record :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (imm : BitVec (16 : Nat)) (s : IsaWitness.Std.State),
      IsaWitness.Std.Debug.UserCtx s →
        IsaWitness.Std.UserView.StepInt.ThisInstrA64 s.regs →
          IsaWitness.Std.UserView.NonSecureCycle s.regs →
            Eq.{1}
                (ArmFull.Functions._get_MDSCR_EL1_Type_SS (ArmFull.Register.MDSCR_EL1.get s.regs))
                (BitVec.ofNat (1 : Nat) (0 : Nat)) →
              IsaWitness.Std.Exception.Lead (ArmFull.Functions.AArch64_CallSupervisor imm) s
                fun (next : ArmFull.SailM Unit) =>
                Exists.{1} fun (record : ArmFull.ExceptionRecord) =>
                  And (Eq.{1} record.exceptype ArmFull.Exception.Exception_SupervisorCall)
                    (And (Eq.{1} record.pavalid Bool.false)
                      (Eq.{1} next
                        (ArmFull.Functions.AArch64_TakeException
                          (IsaWitness.Std.Exception.undefTarget
                            (Prod.fst.{0, 0} (IsaWitness.Std.Regime.el2Enabled s))
                            ((ArmFull.Register.HCR_EL2.get s.regs).getLsbD (27 : Nat)))
                          record (HAdd.hAdd.{0, 0, 0} s.regs._PC (4 : BitVec (64 : Nat)))
                          (0 : Int)))) :=
  @_root_.IsaWitness.Std.UserView.Decode.svc_handoff_with_record

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.SvcCallEntry
