/- SPDX-License-Identifier: Apache-2.0 -/
module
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
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreLocal
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
import IsaWitness.ModelIface.Arch.Memory.Internal.StoreLocal

public noncomputable section
namespace IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StoreLocal
set_option autoImplicit false

theorem memOf_fold :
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
      (us : List.{0} IsaWitness.Std.Translate.LeafUpdate)
      (M0 : Std.ExtHashMap.{0, 0} Nat (BitVec (8 : Nat))),
      Eq.{1}
        (fun (a : Nat) =>
          Std.ExtHashMap.getD.{0, 0}
            (List.foldl.{0, 0}
              (fun (M : Std.ExtHashMap.{0, 0} Nat (BitVec (8 : Nat)))
                  (u : IsaWitness.Std.Translate.LeafUpdate) =>
                IsaWitness.Std.Translate.applyUpdate ee M (Option.some.{0} u))
              M0 us)
            a (0 : BitVec (8 : Nat)))
        (IsaWitness.Std.Mem.Store.applyUs ee
          (fun (a : Nat) => Std.ExtHashMap.getD.{0, 0} M0 a (0 : BitVec (8 : Nat))) us) :=
  @_root_.IsaWitness.Std.Mem.Store.memOf_fold

theorem translate_after_updates :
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
      (us : List.{0} IsaWitness.Std.Translate.LeafUpdate),
      IsaWitness.Std.Mem.Store.ValidUpdates m c us →
        ∀ (acc : IsaWitness.Std.Translate.Access) (va : BitVec (64 : Nat)),
          And
            (Eq.{1}
              (IsaWitness.Std.Translate.translate c (IsaWitness.Std.Mem.Store.applyUs c.ee m us)
                  acc va).reads
              (IsaWitness.Std.Translate.translate c m acc va).reads)
            (Eq.{1}
              (Option.map.{0, 0} Prod.fst.{0, 0}
                (IsaWitness.Std.Translate.okResult
                  (IsaWitness.Std.Translate.translate c
                    (IsaWitness.Std.Mem.Store.applyUs c.ee m us) acc va)))
              (Option.map.{0, 0} Prod.fst.{0, 0}
                (IsaWitness.Std.Translate.okResult
                  (IsaWitness.Std.Translate.translate c m acc va)))) :=
  @_root_.IsaWitness.Std.Mem.Store.translate_after_updates

end IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.StoreLocal
