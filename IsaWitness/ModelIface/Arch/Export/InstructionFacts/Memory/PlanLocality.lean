/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.Arch.Interface.Translate.Spec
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Arch.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.Vocab
import IsaWitness.ModelIface.Arch.Memory.Internal.PlanLocality

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.PlanLocality
set_option autoImplicit false

theorem storeFold_outside_data :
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
      [hFetchFetchWord : IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts] (ee : Bool)
      (values : Nat → BitVec (8 : Nat))
      (plan : List.{0} (Prod.{0, 0} Nat (Option.{0} IsaWitness.Std.Translate.LeafUpdate)))
      (key : Nat) (mem : Std.ExtHashMap.{0, 0} Nat (BitVec (8 : Nat))),
      (∀ (p : Prod.{0, 0} Nat (Option.{0} IsaWitness.Std.Translate.LeafUpdate)),
          Membership.mem.{0, 0} plan p → Ne.{1} (Prod.fst.{0, 0} p) key) →
        Eq.{1}
          (Std.ExtHashMap.get?.{0, 0}
            (List.foldl.{0, 0}
              (fun (base : Std.ExtHashMap.{0, 0} Nat (BitVec (8 : Nat)))
                  (entry :
                    Prod.{0, 0} (Prod.{0, 0} Nat (Option.{0} IsaWitness.Std.Translate.LeafUpdate))
                      Nat) =>
                Std.ExtHashMap.insert.{0, 0}
                  (IsaWitness.Std.Translate.applyUpdate ee base
                    (Prod.snd.{0, 0} (Prod.fst.{0, 0} entry)))
                  (Prod.fst.{0, 0} (Prod.fst.{0, 0} entry)) (values (Prod.snd.{0, 0} entry)))
              mem (List.zipIdx.{0} plan))
            key)
          (Std.ExtHashMap.get?.{0, 0}
            (List.foldl.{0, 0}
              (fun (base : Std.ExtHashMap.{0, 0} Nat (BitVec (8 : Nat)))
                  (u : IsaWitness.Std.Translate.LeafUpdate) =>
                IsaWitness.Std.Translate.applyUpdate ee base (Option.some.{0} u))
              mem (List.filterMap.{0, 0} Prod.snd.{0, 0} plan))
            key) :=
  @_root_.IsaWitness.Std.Mem.Store.storeFold_outside_data

theorem writePlan_validUpdates :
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
      {s : IsaWitness.Std.State} {va : BitVec (64 : Nat)} {n : Nat}
      {c : IsaWitness.Std.Translate.Cfg}
      {plan : List.{0} (Prod.{0, 0} Nat (Option.{0} IsaWitness.Std.Translate.LeafUpdate))},
      Eq.{1} (IsaWitness.Std.Mem.Store.writePlan s va n) (Option.some.{0} plan) →
        (∀ (i : Nat),
            LT.lt.{0} i n →
              Eq.{1}
                (IsaWitness.Std.Translate.cfgAt s
                  (HAdd.hAdd.{0, 0, 0} va (BitVec.ofNat (64 : Nat) i)))
                (Option.some.{0} c)) →
          IsaWitness.Std.Mem.Store.ValidUpdates (IsaWitness.Std.Translate.memOf s) c
            (List.filterMap.{0, 0} Prod.snd.{0, 0} plan) :=
  @_root_.IsaWitness.Std.Mem.Store.writePlan_validUpdates

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.PlanLocality
