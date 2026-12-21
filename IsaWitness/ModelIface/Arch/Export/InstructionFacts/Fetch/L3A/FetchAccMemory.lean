/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MpamIFetch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.FetchAccMemory

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory
set_option autoImplicit false

theorem ifetchAcc_of_same_draw :
    ∀ [inst : IsaWitness.ModelIface.ModelFacts.ForArch]
      [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
      {s t : IsaWitness.Std.State} {va : BitVec (64 : Nat)} {acc : ArmFull.AccessDescriptor}
      {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        Eq.{1} t.regs s.regs →
          Eq.{1} t.choiceState s.choiceState →
            Eq.{1} (Std.ExtHashMap.getD.{0, 0} t.choiceOcc (769 : Nat) (0 : Nat))
                (Std.ExtHashMap.getD.{0, 0} s.choiceOcc (769 : Nat) (0 : Nat)) →
              Eq.{1} (IsaWitness.Std.UserView.ifetchAcc t) (IsaWitness.Std.UserView.ifetchAcc s) :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.ifetchAcc_of_same_draw

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccMemory
