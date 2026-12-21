/- SPDX-License-Identifier: Apache-2.0 -/
module
public import ArmFull.Defs
public import ArmFull.DefsP.T1
public import ArmFull.Fn.M0144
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StorePair
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Det
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import Sail.Common
public import Sail.ConcurrencyInterfaceV1
import IsaWitness.ModelIface.Arch.Memory.Internal.StorePair

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StorePair
set_option autoImplicit false

theorem before :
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
        IsaWitness.Std.Mem.Store.PairPost t r ee n v s' →
          IsaWitness.Std.Mem.Store.PairPost s r ee n v s' :=
  @_root_.IsaWitness.Std.Mem.Store.PairPost.before

theorem addInt_natCast :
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
      (k : Nat),
      Eq.{1} (Sail.BitVec.addInt va (Nat.cast.{0} k))
        (HAdd.hAdd.{0, 0, 0} va (BitVec.ofNat (64 : Nat) k)) :=
  @_root_.IsaWitness.Std.Mem.Store.addInt_natCast

theorem alignBits16_toNat :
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] (x : BitVec (64 : Nat)),
      Eq.{1} (ArmFull.Functions.Align_bits x (16 : Int)).toNat
        (HMul.hMul.{0, 0, 0} (HDiv.hDiv.{0, 0, 0} x.toNat (16 : Nat)) (16 : Nat)) :=
  @_root_.IsaWitness.Std.Mem.Store.alignBits16_toNat

theorem applyUpdate_isSome :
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] (ee : Bool)
      (M : Std.ExtHashMap.{0, 0} Nat (BitVec (8 : Nat)))
      (u : Option.{0} IsaWitness.Std.Translate.LeafUpdate) (x : Nat),
      Eq.{1} (Option.isSome.{0} (Std.ExtHashMap.get?.{0, 0} M x)) Bool.true →
        Eq.{1}
          (Option.isSome.{0}
            (Std.ExtHashMap.get?.{0, 0} (IsaWitness.Std.Translate.applyUpdate ee M u) x))
          Bool.true :=
  @_root_.IsaWitness.Std.Mem.Store.applyUpdate_isSome

theorem inQuantity16_of :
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {va : BitVec (64 : Nat)}
      {n : Nat},
      LE.le.{0} (HAdd.hAdd.{0, 0, 0} (HMod.hMod.{0, 0, 0} va.toNat (16 : Nat)) n) (16 : Nat) →
        LE.le.{0} (1 : Nat) n → IsaWitness.Std.Mem.Store.inQuantity16 va n :=
  @_root_.IsaWitness.Std.Mem.Store.inQuantity16_of

theorem inQuantity16_of_aligned :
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {va : BitVec (64 : Nat)}
      {n : Nat},
      Or (Eq.{1} n (1 : Nat))
          (Or (Eq.{1} n (2 : Nat))
            (Or (Eq.{1} n (4 : Nat)) (Or (Eq.{1} n (8 : Nat)) (Eq.{1} n (16 : Nat))))) →
        Eq.{1} (IsaWitness.Std.Mem.Store.isAligned va n) Bool.true →
          IsaWitness.Std.Mem.Store.inQuantity16 va n :=
  @_root_.IsaWitness.Std.Mem.Store.inQuantity16_of_aligned

theorem inQuantity16_toNat :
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {va : BitVec (64 : Nat)}
      {n : Nat},
      IsaWitness.Std.Mem.Store.inQuantity16 va n →
        LE.le.{0} (1 : Nat) n →
          LE.le.{0} n (16 : Nat) →
            LE.le.{0} (HAdd.hAdd.{0, 0, 0} (HMod.hMod.{0, 0, 0} va.toNat (16 : Nat)) n) (16 : Nat) :=
  @_root_.IsaWitness.Std.Mem.Store.inQuantity16_toNat

theorem inScope_transport :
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {s t : IsaWitness.Std.State}
      {va : BitVec (64 : Nat)} {acc : ArmFull.AccessDescriptor} {c : IsaWitness.Std.Translate.Cfg},
      IsaWitness.Std.Translate.InScope s va acc c →
        Eq.{1} t.regs s.regs →
          Eq.{1}
              (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf t)
                  (IsaWitness.Std.Translate.accessOf acc Bool.true) va).reads
              (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf s)
                  (IsaWitness.Std.Translate.accessOf acc Bool.true) va).reads →
            (∀ (x : Nat),
                Eq.{1} (Option.isSome.{0} (Std.ExtHashMap.get?.{0, 0} s.mem x)) Bool.true →
                  Eq.{1} (Option.isSome.{0} (Std.ExtHashMap.get?.{0, 0} t.mem x)) Bool.true) →
              IsaWitness.Std.Translate.InScope t va acc c :=
  @_root_.IsaWitness.Std.Mem.Store.inScope_transport

theorem laneQ_toNat :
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
      (i : Nat),
      LT.lt.{0} (HAdd.hAdd.{0, 0, 0} (HMod.hMod.{0, 0, 0} va.toNat (16 : Nat)) i) (16 : Nat) →
        Eq.{1} (HAdd.hAdd.{0, 0, 0} va (BitVec.ofNat (64 : Nat) i)).toNat
          (HAdd.hAdd.{0, 0, 0} va.toNat i) :=
  @_root_.IsaWitness.Std.Mem.Store.laneQ_toNat

theorem memOf_applyUpdate :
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] (ee : Bool)
      (M : Std.ExtHashMap.{0, 0} Nat (BitVec (8 : Nat))) (U : IsaWitness.Std.Translate.LeafUpdate),
      Eq.{1}
        (fun (x : Nat) =>
          Std.ExtHashMap.getD.{0, 0}
            (IsaWitness.Std.Translate.applyUpdate ee M (Option.some.{0} U)) x
            (0 : BitVec (8 : Nat)))
        (IsaWitness.Std.Translate.writeDesc
          (fun (x : Nat) => Std.ExtHashMap.getD.{0, 0} M x (0 : BitVec (8 : Nat))) ee U.addr U.new) :=
  @_root_.IsaWitness.Std.Mem.Store.memOf_applyUpdate

theorem okResult_none_of :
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
      {r : IsaWitness.Std.Translate.Result},
      (∀ (a : IsaWitness.Std.Translate.Alt),
          Membership.mem.{0, 0} r.alts a →
            ∀ (pa : Nat) (x : IsaWitness.Std.Translate.Attrs) (y z : Bool),
              Ne.{1} a.outcome (IsaWitness.Std.Translate.Outcome.ok pa x y z)) →
        Eq.{1} (IsaWitness.Std.Translate.okResult r) Option.none.{0} :=
  @_root_.IsaWitness.Std.Mem.Store.okResult_none_of

theorem runVal_regs :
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] {α : Type} {q : ArmFull.SailM α}
      {s t : IsaWitness.Std.State},
      IsaWitness.Std.Translate.Proof.DetH q q s Eq.{1} →
        Eq.{1} t.regs s.regs →
          Eq.{1} (IsaWitness.Std.Translate.runVal q t) (IsaWitness.Std.Translate.runVal q s) :=
  @_root_.IsaWitness.Std.Mem.Store.runVal_regs

theorem translateLaneQ :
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
      [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] (s : IsaWitness.Std.State)
      (va : BitVec (64 : Nat)) (c : IsaWitness.Std.Translate.Cfg)
      (ac : IsaWitness.Std.Translate.Access),
      Eq.{1} (IsaWitness.Std.Translate.cfgAt s va) (Option.some.{0} c) →
        ∀ (pa : Nat) (u : Option.{0} IsaWitness.Std.Translate.LeafUpdate),
          Eq.{1}
              (IsaWitness.Std.Translate.okResult
                (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf s) ac va))
              (Option.some.{0} (Prod.mk.{0, 0} pa u)) →
            ∀ (i : Nat),
              LT.lt.{0} (HAdd.hAdd.{0, 0, 0} (HMod.hMod.{0, 0, 0} va.toNat (16 : Nat)) i)
                  (16 : Nat) →
                And
                  (Eq.{1}
                    (IsaWitness.Std.Translate.cfgAt s
                      (HAdd.hAdd.{0, 0, 0} va (BitVec.ofNat (64 : Nat) i)))
                    (Option.some.{0} c))
                  (Eq.{1}
                    (IsaWitness.Std.Translate.okResult
                      (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Translate.memOf s) ac
                        (HAdd.hAdd.{0, 0, 0} va (BitVec.ofNat (64 : Nat) i))))
                    (Option.some.{0} (Prod.mk.{0, 0} (HAdd.hAdd.{0, 0, 0} pa i) u))) :=
  @_root_.IsaWitness.Std.Mem.Store.translateLaneQ

theorem translate_after_update :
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
      (c : IsaWitness.Std.Translate.Cfg) (m : IsaWitness.Std.Translate.PhysMem)
      (acc : IsaWitness.Std.Translate.Access) (va va2 : BitVec (64 : Nat))
      {alt : IsaWitness.Std.Translate.Alt} {U : IsaWitness.Std.Translate.LeafUpdate} {pa : Nat}
      {a' : IsaWitness.Std.Translate.Attrs} {nG gp : Bool},
      Membership.mem.{0, 0} (IsaWitness.Std.Translate.translate c m acc va).alts alt →
        Eq.{1} alt.outcome (IsaWitness.Std.Translate.Outcome.ok pa a' nG gp) →
          Eq.{1} alt.update (Option.some.{0} U) →
            ∀ {pa2 : Nat} {u2 : Option.{0} IsaWitness.Std.Translate.LeafUpdate},
              Eq.{1}
                  (IsaWitness.Std.Translate.okResult
                    (IsaWitness.Std.Translate.translate c m acc va2))
                  (Option.some.{0} (Prod.mk.{0, 0} pa2 u2)) →
                And
                  (Eq.{1}
                    (IsaWitness.Std.Translate.translate c
                        (IsaWitness.Std.Translate.writeDesc m c.ee U.addr U.new) acc va2).reads
                    (IsaWitness.Std.Translate.translate c m acc va2).reads)
                  (Or
                    (Eq.{1}
                      (IsaWitness.Std.Translate.okResult
                        (IsaWitness.Std.Translate.translate c
                          (IsaWitness.Std.Translate.writeDesc m c.ee U.addr U.new) acc va2))
                      (Option.some.{0} (Prod.mk.{0, 0} pa2 u2)))
                    (And (Eq.{1} u2 (Option.some.{0} U))
                      (Eq.{1}
                        (IsaWitness.Std.Translate.okResult
                          (IsaWitness.Std.Translate.translate c
                            (IsaWitness.Std.Translate.writeDesc m c.ee U.addr U.new) acc va2))
                        (Option.some.{0} (Prod.mk.{0, 0} pa2 Option.none.{0}))))) :=
  @_root_.IsaWitness.Std.Mem.Store.translate_after_update

theorem _sparseCasesOn_1_else_eq.{u_1, u} :
    ∀ {α : Type u} {motive : List.{u} α → Sort u_1} (t : List.{u} α)
      (cons : (head : α) → (tail : List.{u} α) → motive (List.cons.{u} head tail))
      («else» : Nat.hasNotBit (nat_lit 2) (List.ctorIdx.{u} t) → motive t)
      (h : Nat.hasNotBit (nat_lit 2) (List.ctorIdx.{u} t)),
      Eq.{u_1} (IsaWitness.Std.Translate.okResult._sparseCasesOn_1.{u_1, u} t cons «else»)
        («else» h) :=
  @_root_.IsaWitness.Std.Translate.okResult._sparseCasesOn_1.else_eq.{u_1, u}

theorem _sparseCasesOn_2_else_eq.{u} :
    ∀ {motive : IsaWitness.Std.Translate.Outcome → Sort u} (t : IsaWitness.Std.Translate.Outcome)
      (ok :
        (pa : Nat) →
          (attrs : IsaWitness.Std.Translate.Attrs) →
            (nG gp : Bool) → motive (IsaWitness.Std.Translate.Outcome.ok pa attrs nG gp))
      («else» : Nat.hasNotBit (nat_lit 1) t.ctorIdx → motive t)
      (h : Nat.hasNotBit (nat_lit 1) t.ctorIdx),
      Eq.{u} (IsaWitness.Std.Translate.okResult._sparseCasesOn_2.{u} t ok «else») («else» h) :=
  @_root_.IsaWitness.Std.Translate.okResult._sparseCasesOn_2.else_eq.{u}

theorem _sparseCasesOn_3_else_eq.{u_1, u} :
    ∀ {α : Type u} {motive : List.{u} α → Sort u_1} (t : List.{u} α) (nil : motive List.nil.{u})
      («else» : Nat.hasNotBit (nat_lit 1) (List.ctorIdx.{u} t) → motive t)
      (h : Nat.hasNotBit (nat_lit 1) (List.ctorIdx.{u} t)),
      Eq.{u_1} (IsaWitness.Std.Translate.okResult._sparseCasesOn_3.{u_1, u} t nil «else»)
        («else» h) :=
  @_root_.IsaWitness.Std.Translate.okResult._sparseCasesOn_3.else_eq.{u_1, u}

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StorePair
