/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M1094
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StorePair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Memory.Internal.StoreVec

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StoreVec
set_option autoImplicit false

theorem storeSingleData_run :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
      [hTranslateInternalL2TopAddr :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
      [hTranslateInternalL2TopFull :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
      [hTranslateInternalL2TopFrame :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
      [hTranslateInternalWpDet :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
      [hTranslateInternalL2Loop :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
      [hTranslateInternalL2Pre :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
      [hTranslateInternalL2AFDB :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
      [hTranslateInternalL2Igp :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
      [hTranslateInternalL2S1Top :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
      [hTranslateInternalL2Tail :
        IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
      [hFetchFetchTransport : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
      [hFetchFetchControl : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
      [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
      {s : IsaWitness.Std.State} {va : BitVec (64 : Nat)} {acc : ArmFull.AccessDescriptor}
      {c : IsaWitness.Std.Translate.Cfg} {n : Nat} (aligned pair : Bool)
      (v : BitVec (HMul.hMul.{0, 0, 0} n (8 : Nat))),
      IsaWitness.Std.Translate.InScope s va acc c →
        IsaWitness.Std.Mem.Store.DataStoreAcc acc →
          Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_LSE2) Bool.true →
            Eq.{1} (IsaWitness.Std.featureAt s.regs ArmFull.Feature.FEAT_MTE2) Bool.false →
              Or (Eq.{1} n (1 : Nat))
                  (Or (Eq.{1} n (2 : Nat))
                    (Or (Eq.{1} n (4 : Nat)) (Or (Eq.{1} n (8 : Nat)) (Eq.{1} n (16 : Nat))))) →
                (Eq.{1} pair Bool.true → Or (Eq.{1} n (8 : Nat)) (Eq.{1} n (16 : Nat))) →
                  IsaWitness.Std.Mem.Store.inQuantity16 va n →
                    (Eq.{1} ((acc.acqsc.or acc.acqpc).or acc.relsc) Bool.true →
                        Eq.{1} aligned Bool.true) →
                      (∀ (alt : IsaWitness.Std.Translate.Alt),
                          Membership.mem.{0, 0}
                              (IsaWitness.Std.Translate.translate c
                                  (IsaWitness.Std.Translate.memOf s)
                                  (IsaWitness.Std.Translate.accessOf acc aligned) va).alts
                              alt →
                            Exists.{1} fun (pa : Nat) =>
                              Exists.{1} fun (a : IsaWitness.Std.Translate.Attrs) =>
                                Exists.{1} fun (g : Bool) =>
                                  Exists.{1} fun (p : Bool) =>
                                    And
                                      (Eq.{1} alt.outcome
                                        (IsaWitness.Std.Translate.Outcome.ok pa a g p))
                                      (And
                                        (∀ (i : Nat),
                                          LT.lt.{0} i n →
                                            Eq.{1}
                                              (IsaWitness.Std.Translate.isMMIO
                                                (HAdd.hAdd.{0, 0, 0} pa i))
                                              Bool.false)
                                        (LE.le.{0} (HAdd.hAdd.{0, 0, 0} pa n)
                                          (HPow.hPow.{0, 0, 0} (2 : Nat) (56 : Nat))))) →
                        IsaWitness.Std.Translate.Proof.Runs
                          (ArmFull.Functions.AArch64_MemSingle_set__1 va n acc aligned pair v) s
                          fun (x : Unit) (t : IsaWitness.Std.State) =>
                          IsaWitness.Std.Mem.Store.PairPost s
                            (IsaWitness.Std.Translate.translate c
                              (IsaWitness.Std.Translate.memOf s)
                              (IsaWitness.Std.Translate.accessOf acc aligned) va)
                            c.ee n (Sail.BitVec.castWidth v) t :=
  @_root_.IsaWitness.Std.Mem.Store.storeSingleData_run

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StoreVec
