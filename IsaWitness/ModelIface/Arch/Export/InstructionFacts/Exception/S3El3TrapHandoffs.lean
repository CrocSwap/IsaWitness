/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Debug
public import IsaWitness.Arch.Interface.Exception.Entry
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.Vocab
import IsaWitness.ModelIface.Arch.Exception.Internal.S3El3TrapHandoffs

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.S3El3TrapHandoffs
set_option autoImplicit false

theorem catchQuiet_of_off :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
      (s before : IsaWitness.Std.State),
      IsaWitness.Std.Debug.Off s →
        IsaWitness.ModelIface.Same s before → IsaWitness.Std.Exception.CatchQuiet before :=
  @_root_.IsaWitness.ModelIface.Arch.S3El3Traps.catchQuiet_of_off

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Exception.S3El3TrapHandoffs
