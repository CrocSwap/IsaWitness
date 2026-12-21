/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Step.Shims
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.EntryCtx

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.S4Proofs.EntryCtx
set_option autoImplicit false

theorem exceptionEntry_ctx_of_available :
    ∀ [IsaWitness.ModelIface.Step.StepFacts] (s before : IsaWitness.Std.State),
      IsaWitness.Std.Exception.Drive.Same s before →
        IsaWitness.Std.Debug.UserCtx s →
          Eq.{1} (IsaWitness.Std.haltedAt s.regs) Bool.false →
            Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_RME) Bool.false →
              Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_TME) Bool.false →
                ∀ (target : BitVec (2 : Nat)),
                  Ne.{1} target ArmFull.Functions.EL0 →
                    Eq.{1} (IsaWitness.Std.Regime.haveEL s.regs target) Bool.true →
                      (Eq.{1} target ArmFull.Functions.EL2 →
                          Eq.{1} (Prod.fst.{0, 0} (IsaWitness.Std.Regime.el2Enabled s))
                            Bool.true) →
                        IsaWitness.Std.Exception.Iesb.EntryCtx target before :=
  @_root_.IsaWitness.Std.UserView.Decode.exceptionEntry_ctx_of_available

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.S4Proofs.EntryCtx
