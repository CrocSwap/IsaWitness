/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.ModelIface.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Fetch.FetchLocal
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchControl
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchTransport
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.WpDet
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFull
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Tail
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.S1Top
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Pre
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Loop
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.Igp
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.AFDB
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Memory.Internal.UserReadCallPlan

/-!
# `ModelIface.Arch.Export.UserReadPlanView`: leaf updates of a read plan (B1b-2 P3)

Two facts that `Release.Export.ReadReadyView` needs about a planned read's leaf updates:
a successful translation's leaf update writes a descriptor the walk read (`readUpdate_in_reads`),
and the plan's memory keeps every byte no leaf update writes (`planUpd_get?_outside`).
-/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [hTranslateInternalL2TopAddr :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts]
variable [hTranslateInternalL2TopFull :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts]
variable [hTranslateInternalL2TopFrame :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [hTranslateInternalWpDet :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts]
variable [hTranslateInternalL2Loop :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts]
variable [hTranslateInternalL2Pre :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts]
variable [hTranslateInternalL2AFDB :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts]
variable [hTranslateInternalL2Igp :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts]
variable [hTranslateInternalL2S1Top :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts]
variable [hTranslateInternalL2Tail :
    IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts]
variable [hFetchFetchTransport :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts]
variable [hFetchFetchControl :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts]
variable [hFetchFetchWord :
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]



namespace IsaWitness.Std.Mem.Store
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopAddr.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFull.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.WpDet.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Loop.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Pre.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.AFDB.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Igp.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.S1Top.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.Tail.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchControl.Facts
open IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
    IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof

set_option maxHeartbeats 800000

/-- A successful translation's leaf update writes a descriptor the walk read (exported). -/
theorem readUpdate_in_reads (c : Cfg) (m : PhysMem) (a : Access) (x : BitVec 64) {pa : Nat}
    {U : LeafUpdate} (h : okResult (translate c m a x) = some (pa, some U)) :
    U.addr ∈ (translate c m a x).reads :=
  upd_in_reads c m a x h

omit hPR hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
    hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
    hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
    hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord in
/-- The plan's memory keeps every byte that no entry's leaf update writes. -/
theorem planUpd_get?_outside (ee : Bool) (plan : List (Nat × Option LeafUpdate))
    (m : Std.ExtHashMap Nat (BitVec 8)) (k p : Nat)
    (hout : ∀ q ∈ plan, UserView.OutsideLeafWrite q.2 p) :
    (planUpd ee plan m k)[p]? = m[p]? := by
  unfold planUpd
  have go (l : List (Nat × Option LeafUpdate)) (hl : ∀ q ∈ l, UserView.OutsideLeafWrite q.2 p)
      (m : Std.ExtHashMap Nat (BitVec 8)) :
      (l.foldl (fun m q => applyUpdate ee m q.2) m)[p]? = m[p]? := by
    induction l generalizing m with
    | nil => rfl
    | cons q l ih =>
      rw [List.foldl_cons, ih (fun r hr => hl r (List.mem_cons_of_mem _ hr)),
        UserView.applyUpdate_get?_outside ee m q.2 p (hl q List.mem_cons_self)]
  exact go _ (fun q hq => hout q (List.mem_of_mem_take hq)) m

omit hPR hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
    hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
    hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
    hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord in
/-- A leaf update keeps every byte it does not write (exported). -/
theorem applyUpdate_get?_keep (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (u : Option LeafUpdate) (p : Nat) (h : UserView.OutsideLeafWrite u p) :
    (applyUpdate ee m u)[p]? = m[p]? :=
  UserView.applyUpdate_get?_outside ee m u p h

/-- `translate_aligned_irrel`, exported: when the unaligned translation succeeds, the alignment
flag does not change the translation. -/
theorem readTranslate_aligned_irrel (c : Cfg) (m : PhysMem) (f r w : Bool) (va : BitVec 64)
    (x : Nat × Option LeafUpdate) (b : Bool)
    (h : okResult (translate c m { fetch := f, read := r, write := w, aligned := false } va) =
      some x) :
    translate c m { fetch := f, read := r, write := w, aligned := b } va =
      translate c m { fetch := f, read := r, write := w, aligned := false } va :=
  translate_aligned_irrel c m f r w va x b h

end IsaWitness.Std.Mem.Store
