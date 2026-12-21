/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Core.Interface.Roots
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.Open.DcTranslate
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.DcScopeRegs

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.UserDcScope
set_option autoImplicit false

theorem dcScope_of_regs_mem :
    ∀ [IsaWitness.ModelIface.ModelFacts.ForArch]
      [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {s t : IsaWitness.Std.State}
      {va : BitVec (64 : Nat)} {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.Proof.DcScope s va acc c →
        Eq.{1} t.regs s.regs →
          Eq.{1} t.mem s.mem → IsaWitness.Std.Translate.Proof.DcScope t va acc c :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.dcScope_of_regs_mem

end IsaWitness.ModelIface.Arch.Export.UserDcScope
