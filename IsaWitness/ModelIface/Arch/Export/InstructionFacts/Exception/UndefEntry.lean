/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Fn.M0009
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.UndefEntry
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Exception.Internal.UndefEntry

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.UndefEntry
set_option autoImplicit false

theorem undefTarget_eq :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (el2En tge : Bool),
      Eq.{1} (IsaWitness.Std.Exception.undefTarget el2En tge)
        (ite.{1} (Eq.{1} (el2En.and tge) Bool.true) ArmFull.Functions.EL2 ArmFull.Functions.EL1) :=
  @_root_.IsaWitness.Std.Exception.undefTarget_eq

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.UndefEntry
