/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T0_3
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0152
public import ArmFull.Fn.M0215
public import ArmFull.Fn.M1197
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.View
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreProof
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Memory.Internal.StoreProof

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StoreProof
set_option autoImplicit false

theorem ReadPost_before :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {s t s' : IsaWitness.Std.State}
      {r : IsaWitness.Std.Translate.Result} {ee : Bool} {n : Nat}
      {v : BitVec (HMul.hMul.{0, 0, 0} n (8 : Nat))},
      IsaWitness.Std.Translate.Proof.Frame s t →
        IsaWitness.Std.Mem.Store.ReadPost t r ee n v s' →
          IsaWitness.Std.Mem.Store.ReadPost s r ee n v s' :=
  @_root_.IsaWitness.Std.Mem.Store.ReadPost.before

theorem ofOk :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {α : Type} {m : ArmFull.SailM α}
      {s : IsaWitness.Std.State} {v : α} {P : α → IsaWitness.Std.State → Prop},
      Eq.{1} (m s) (EStateM.Result.ok.{0} v s) → P v s → IsaWitness.Std.Translate.Proof.Runs m s P :=
  @_root_.IsaWitness.Std.Mem.Store.Runs.ofOk

theorem be :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
      {acc : ArmFull.AccessDescriptor},
      IsaWitness.Std.Mem.Store.StoreAcc acc →
        Eq.{1} (ArmFull.Functions.BigEndian acc.acctype)
          (ArmFull.Functions.BigEndian ArmFull.AccessType.AccessType_GPR) :=
  @_root_.IsaWitness.Std.Mem.Store.StoreAcc.be

theorem StorePost_before :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {s t s' : IsaWitness.Std.State}
      {r : IsaWitness.Std.Translate.Result} {ee : Bool} {n : Nat}
      {v : BitVec (HMul.hMul.{0, 0, 0} (8 : Nat) n)},
      IsaWitness.Std.Translate.Proof.Frame s t →
        IsaWitness.Std.Mem.Store.StorePost t r ee n v s' →
          IsaWitness.Std.Mem.Store.StorePost s r ee n v s' :=
  @_root_.IsaWitness.Std.Mem.Store.StorePost.before

theorem extractLsb'_castWidth :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {a b : Nat},
      Eq.{1} a b →
        ∀ (x : BitVec a) (st : Nat),
          Eq.{1} (BitVec.extractLsb' st (8 : Nat) (Sail.BitVec.castWidth (m := b) x))
            (BitVec.extractLsb' st (8 : Nat) x) :=
  @_root_.IsaWitness.Std.Mem.Store.extractLsb'_castWidth

theorem isAligned1_of :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] (va : BitVec (64 : Nat))
      (n : Nat),
      LT.lt.{0} (0 : Nat) n →
        Eq.{1} (HMod.hMod.{0, 0, 0} va.toNat n) (0 : Nat) →
          Eq.{1} (ArmFull.Functions.IsAligned__1 va (Nat.cast.{0} n)) Bool.true :=
  @_root_.IsaWitness.Std.Mem.Store.isAligned1_of

theorem lane_toNat :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {n : Nat},
      Or (Eq.{1} n (1 : Nat))
          (Or (Eq.{1} n (2 : Nat))
            (Or (Eq.{1} n (4 : Nat)) (Or (Eq.{1} n (8 : Nat)) (Eq.{1} n (16 : Nat))))) →
        ∀ (va : BitVec (64 : Nat)),
          Eq.{1} (HMod.hMod.{0, 0, 0} va.toNat n) (0 : Nat) →
            ∀ (i : Nat),
              LT.lt.{0} i n →
                Eq.{1} (HAdd.hAdd.{0, 0, 0} va (BitVec.ofNat (64 : Nat) i)).toNat
                  (HAdd.hAdd.{0, 0, 0} va.toNat i) :=
  @_root_.IsaWitness.Std.Mem.Store.lane_toNat

theorem memRead_run :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {s : IsaWitness.Std.State}
      {va : BitVec (64 : Nat)} {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg}
      {n : Nat},
      IsaWitness.Std.Translate.InScope s va acc c →
        Eq.{1} acc.acctype ArmFull.AccessType.AccessType_GPR →
          IsaWitness.Std.Mem.Store.MemPremises s →
            Or (Eq.{1} n (1 : Nat))
                (Or (Eq.{1} n (2 : Nat))
                  (Or (Eq.{1} n (4 : Nat)) (Or (Eq.{1} n (8 : Nat)) (Eq.{1} n (16 : Nat))))) →
              IsaWitness.Std.Mem.Store.inQuantity16 va n →
                Eq.{1} (IsaWitness.Std.Mem.Store.isAligned va n) Bool.true →
                  Eq.{1}
                      (IsaWitness.Std.Translate.runVal (ArmFull.Functions.BigEndian acc.acctype) s)
                      (Option.some.{0} Bool.false) →
                    (∀ (alt : IsaWitness.Std.Translate.Alt),
                        Membership.mem.{0, 0}
                            (IsaWitness.Std.Translate.translate c
                                (IsaWitness.Std.Translate.memOf s)
                                (IsaWitness.Std.Translate.accessOf acc Bool.true) va).alts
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
                                      (∀ (i : Nat),
                                        LT.lt.{0} i n →
                                          Exists.{1} fun (b : BitVec (8 : Nat)) =>
                                            Eq.{1}
                                              (Std.ExtHashMap.get?.{0, 0}
                                                (IsaWitness.Std.Translate.applyUpdate c.ee s.mem
                                                  alt.update)
                                                (HAdd.hAdd.{0, 0, 0} pa i))
                                              (Option.some.{0} b)))) →
                      IsaWitness.Std.Translate.Proof.Runs (ArmFull.Functions.Mem_read va n acc) s
                        fun (v : BitVec (HMul.hMul.{0, 0, 0} n (8 : Nat)))
                          (s' : IsaWitness.Std.State) =>
                        IsaWitness.Std.Mem.Store.ReadPost s
                          (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf s)
                            (IsaWitness.Std.Translate.accessOf acc Bool.true) va)
                          c.ee n v s' :=
  @_root_.IsaWitness.Std.Mem.Store.memRead_run

theorem translateLane :
    ∀ [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {n : Nat},
      Or (Eq.{1} n (1 : Nat))
          (Or (Eq.{1} n (2 : Nat))
            (Or (Eq.{1} n (4 : Nat)) (Or (Eq.{1} n (8 : Nat)) (Eq.{1} n (16 : Nat))))) →
        ∀ (s : IsaWitness.Std.State) (va : BitVec (64 : Nat)) (c : IsaWitness.Std.Translate.Cfg)
          (ac : IsaWitness.Std.Translate.Access),
          Eq.{1} (IsaWitness.Std.Translate.cfgAt s va) (Option.some.{0} c) →
            Eq.{1} (HMod.hMod.{0, 0, 0} va.toNat n) (0 : Nat) →
              ∀ (pa : Nat) (u : Option.{0} IsaWitness.Std.Translate.LeafUpdate),
                Eq.{1}
                    (IsaWitness.Std.Translate.okResult
                      (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf s) ac
                        va))
                    (Option.some.{0} (Prod.mk.{0, 0} pa u)) →
                  ∀ (i : Nat),
                    LT.lt.{0} i n →
                      And
                        (Eq.{1}
                          (IsaWitness.Std.Translate.cfgAt s
                            (HAdd.hAdd.{0, 0, 0} va (BitVec.ofNat (64 : Nat) i)))
                          (Option.some.{0} c))
                        (Eq.{1}
                          (IsaWitness.Std.Translate.okResult
                            (IsaWitness.Std.Translate.translate c
                              (IsaWitness.Std.Translate.memOf s) ac
                              (HAdd.hAdd.{0, 0, 0} va (BitVec.ofNat (64 : Nat) i))))
                          (Option.some.{0} (Prod.mk.{0, 0} (HAdd.hAdd.{0, 0, 0} pa i) u))) :=
  @_root_.IsaWitness.Std.Mem.Store.translateLane

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StoreProof
