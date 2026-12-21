/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0246
public import ArmFull.Fn.M0252
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Svc
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Decode.Handoff.SvcTrapEntryDefs
public import IsaWitness.ModelIface.Step.Shims
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.SvcTrapEntry

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.SvcTrapEntry
set_option autoImplicit false

theorem svcTrap_handoff :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (imm : BitVec (16 : Nat)) (s : IsaWitness.Std.State),
      IsaWitness.Std.Debug.UserCtx s →
        IsaWitness.Std.Exception.Lead (ArmFull.Functions.AArch64_CheckForSVCTrap imm) s
          (IsaWitness.Std.UserView.Decode.TrapOutcome s) :=
  @_root_.IsaWitness.Std.UserView.Decode.svcTrap_handoff

theorem trapOutcome_iff :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s : IsaWitness.Std.State)
      (next : ArmFull.SailM Unit),
      Iff (IsaWitness.Std.UserView.Decode.TrapOutcome s next)
        (Or (Eq.{1} next (Pure.pure.{0, 0} Unit.unit))
          (And (Eq.{1} (Prod.fst.{0, 0} (IsaWitness.Std.Regime.el2Enabled s)) Bool.true)
            (Exists.{1} fun (record : ArmFull.ExceptionRecord) =>
              And (Eq.{1} record.exceptype ArmFull.Exception.Exception_SupervisorCall)
                (And (Eq.{1} record.pavalid Bool.false)
                  (Eq.{1} next do
                    ArmFull.Functions.AArch64_TakeException ArmFull.Functions.EL2 record s.regs._PC
                        (0 : Int)
                    Pure.pure.{0, 0} Unit.unit))))) :=
  @_root_.IsaWitness.Std.UserView.Decode.trapOutcome_iff

end IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Handoff.SvcTrapEntry
