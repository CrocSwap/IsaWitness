/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0882
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopAddr

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.L2.TopAddr
set_option autoImplicit false

theorem translateAddress :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
      [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {s : IsaWitness.Std.State}
      {va : BitVec (64 : Nat)} {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        Or (Eq.{1} acc.acctype ArmFull.AccessType.AccessType_GPR)
            (Or (Eq.{1} acc.acctype ArmFull.AccessType.AccessType_IFETCH)
              (Eq.{1} acc.acctype ArmFull.AccessType.AccessType_ASIMD)) →
          ∀ (aligned : Bool) (size : Int),
            IsaWitness.Std.Translate.Proof.Runs
              (ArmFull.Functions.AArch64_TranslateAddress va acc aligned size) s
              fun (ad : ArmFull.AddressDescriptor) (u : IsaWitness.Std.State) =>
              have R :=
                IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf s)
                  (IsaWitness.Std.Translate.accessOf acc aligned) va;
              Exists.{1} fun (alt : IsaWitness.Std.Translate.Alt) =>
                And (Membership.mem.{0, 0} R.alts alt)
                  (Exists.{1} fun (evs : List.{0} Sail.ConcurrencyInterfaceV1.Event) =>
                    And (IsaWitness.Std.Translate.Agrees s va acc c alt.outcome ad)
                      (And
                        (IsaWitness.Std.Translate.Proof.FrameUpd c.ee
                          (IsaWitness.Std.Translate.Proof.leafBase acc R s) u evs alt.update)
                        (Eq.{1} (IsaWitness.Std.Translate.memAccesses evs)
                          (IsaWitness.Std.Translate.accessesOf R alt.update)))) :=
  @_root_.IsaWitness.Std.Translate.Proof.translateAddress

theorem translateEquiv :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
      [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts],
      IsaWitness.Std.Translate.TranslateEquiv :=
  @_root_.IsaWitness.Std.Translate.Proof.translateEquiv

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.L2.TopAddr
