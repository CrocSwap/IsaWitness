/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.G_1
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0024
public import ArmFull.Fn.M0042
public import ArmFull.Fn.M0196
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Cycle.Interface.Kit
public import IsaWitness.Cycle.Interface.Vocab
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadControls

public noncomputable section
namespace IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.ReadControls
set_option autoImplicit false

theorem readControls :
    ∀ [inst : IsaWitness.ModelIface.ModelFacts.ForArch]
      [tf : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
      [db : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
      [ed : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
      {W : IsaWitness.Std.Footprint} {sX s : IsaWitness.Std.State},
      IsaWitness.Std.Cycle.DataMemoryBacked sX →
        IsaWitness.Std.Cycle.Proof.ExecInvW W sX s →
          Eq.{1}
              (IsaWitness.Std.Translate.runVal
                (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) sX)
              (Option.some.{0} ArmFull.Regime.Regime_EL20) →
            And
              (And (Eq.{1} (ArmFull.Register.__tlb_enabled.get s.regs) Bool.false)
                (Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_RME) Bool.false))
              (And
                (Eq.{1}
                  (IsaWitness.Std.Translate.runVal
                    (ArmFull.Functions.TranslationRegime ArmFull.Functions.EL0) s)
                  (Option.some.{0} ArmFull.Regime.Regime_EL20))
                (And
                  (Eq.{1}
                    (ArmFull.Functions._get_MDSCR_EL1_Type_MDE
                      (ArmFull.Register.MDSCR_EL1.get s.regs))
                    (BitVec.ofNat (1 : Nat) (0 : Nat)))
                  (Eq.{1}
                    (ArmFull.Functions._get_EDSCR_Type_HDE (ArmFull.Register._EDSCR.get s.regs))
                    (BitVec.ofNat (1 : Nat) (0 : Nat))))) :=
  @_root_.IsaWitness.Std.Leak.TypedMem.readControls

end IsaWitness.ModelIface.Step.Export.InstructionFacts.TwoRun.Trace.DataTrace.ReadControls
