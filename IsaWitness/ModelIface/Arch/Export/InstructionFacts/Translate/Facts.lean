/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Facts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.Vocab
import IsaWitness.ModelIface.Arch.Translate.Internal.Facts

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Facts
set_option autoImplicit false

theorem cfgAt_facts :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] {s : IsaWitness.Std.State}
      {va : BitVec (64 : Nat)} {c : IsaWitness.Std.Translate.Cfg},
      Eq.{1} (IsaWitness.Std.Translate.cfgAt s va) (Option.some.{0} c) →
        Exists.{1} fun (wp : ArmFull.S1TTWParams) =>
          IsaWitness.Std.Translate.Proof.CfgFacts s va c wp :=
  @_root_.IsaWitness.Std.Translate.Proof.cfgAt_facts

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Facts
