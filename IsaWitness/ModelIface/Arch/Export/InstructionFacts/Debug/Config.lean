/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Debug.ConfigAnswers
public import ArmFull.Defs
public import ArmFull.DefsP.G_2
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0009
public import ArmFull.Fn.M0016
public import ArmFull.Fn.M0024
public import ArmFull.Fn.M0035
public import ArmFull.Fn.M0044
public import ArmFull.Fn.M0194
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Debug.Internal.Config

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Config
set_option autoImplicit false

theorem edscr_answers :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (s : IsaWitness.Std.State),
      IsaWitness.Std.Debug.Answers (ArmFull.Functions.EDSCR_read Unit.unit) s
        (IsaWitness.Std.Exception.edscrB s.regs) :=
  fun [_] => @_root_.IsaWitness.Std.Debug.edscr_answers

theorem edeccr_answers :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (s : IsaWitness.Std.State),
      IsaWitness.Std.Debug.Answers (ArmFull.Functions.EDECCR_read Unit.unit) s
        (Sail.BitVec.slice (ArmFull.Register.OSECCR_EL1.get s.regs) (0 : Nat) (32 : Nat)) :=
  fun [_] => @_root_.IsaWitness.Std.Debug.edeccr_answers

theorem branchRecordAllowed_el0 :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (s : IsaWitness.Std.State),
      Eq.{1} s.regs.PSTATE.EL ArmFull.Functions.EL0 →
        Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_AA32EL0) Bool.false →
          Eq.{1} (IsaWitness.Std.Regime.haveEL s.regs ArmFull.Functions.EL3) Bool.true →
            Eq.{1}
                (ArmFull.Functions._get_MDCR_EL3_Type_SBRBE (ArmFull.Register.MDCR_EL3.get s.regs))
                (BitVec.ofNat (2 : Nat) (0 : Nat)) →
              IsaWitness.Std.Debug.Answers (ArmFull.Functions.BranchRecordAllowed s.regs.PSTATE.EL)
                s Bool.false :=
  @_root_.IsaWitness.Std.Debug.branchRecordAllowed_el0

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Debug.Config
