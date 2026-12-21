/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.HaltedOff

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.S4Proofs.HaltedOff
set_option autoImplicit false

theorem haltedAt_of_off :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {s : IsaWitness.Std.State},
      IsaWitness.Std.Debug.Off s → Eq.{1} (IsaWitness.Std.haltedAt s.regs) Bool.false :=
  @_root_.IsaWitness.Std.UserView.S4Proofs.HaltedOff.haltedAt_of_off

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.S4Proofs.HaltedOff
