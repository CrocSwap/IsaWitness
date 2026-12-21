/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import IsaWitness.Arch.Interface.Fetch
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.MpamIFetch
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.V22
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.FetchAccRegs

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs
set_option autoImplicit false

theorem fetchAcc_of_scope :
    ∀ [inst : IsaWitness.ModelIface.ModelFacts.ForArch]
      [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
      {s t : IsaWitness.Std.State} {va : BitVec (64 : Nat)} {acc : ArmFull.AccessDescriptor}
      {c : IsaWitness.Std.Translate.Cfg},
      Eq.{1} (IsaWitness.Std.UserView.ifetchAcc s) (Option.some.{0} acc) →
        IsaWitness.Std.Translate.InScope t va acc c →
          Exists.{1} fun (a : ArmFull.AccessDescriptor) =>
            And (Eq.{1} (IsaWitness.Std.UserView.ifetchAcc t) (Option.some.{0} a))
              (And
                (Eq.{1} (IsaWitness.Std.Translate.accessOf a Bool.true)
                  (IsaWitness.Std.Translate.accessOf acc Bool.true))
                (IsaWitness.Std.Translate.InScope t va a c)) :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.fetchAcc_of_scope

theorem ifetch_access_of_regs :
    ∀ [inst : IsaWitness.ModelIface.ModelFacts.ForArch]
      [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
      [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
      {s t : IsaWitness.Std.State} {va : BitVec (64 : Nat)} {acc : ArmFull.AccessDescriptor}
      {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        Eq.{1} t.regs s.regs →
          And
            (Eq.{1}
              (Option.map.{0, 0}
                (fun (a : ArmFull.AccessDescriptor) =>
                  IsaWitness.Std.Translate.accessOf a Bool.true)
                (IsaWitness.Std.UserView.ifetchAcc t))
              (Option.map.{0, 0}
                (fun (a : ArmFull.AccessDescriptor) =>
                  IsaWitness.Std.Translate.accessOf a Bool.true)
                (IsaWitness.Std.UserView.ifetchAcc s)))
            (Eq.{1}
              (Option.map.{0, 0}
                (fun (a : ArmFull.AccessDescriptor) =>
                  IsaWitness.Std.Translate.accessOf a Bool.true)
                (IsaWitness.Std.UserView.ifetchAcc t))
              (Option.some.{0} IsaWitness.Std.UserView.fetchAccess)) :=
  @_root_.IsaWitness.ModelIface.Arch.L3A.ifetch_access_of_regs

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.FetchAccRegs
