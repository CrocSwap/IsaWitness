/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import IsaWitness.Base.Interface.Features
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Exception.Internal.AbortHandoff

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.AbortHandoff
set_option autoImplicit false

theorem el2Enabled_congr :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] (s t : IsaWitness.Std.State),
      Eq.{1} t.regs s.regs →
        Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_AA32EL3) Bool.false →
          Eq.{1} (Prod.fst.{0, 0} (IsaWitness.Std.Regime.el2Enabled t))
            (Prod.fst.{0, 0} (IsaWitness.Std.Regime.el2Enabled s)) :=
  @_root_.IsaWitness.Std.Exception.el2Enabled_congr

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.AbortHandoff
