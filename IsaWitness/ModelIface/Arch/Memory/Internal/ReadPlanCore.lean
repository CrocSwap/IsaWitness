/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Internal.LoadSingle
public import IsaWitness.ModelIface.Arch.Memory.Internal.StorePair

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
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

set_option autoImplicit false

namespace IsaWitness.Std.Mem.Store

theorem readPlan_length {s : State} {va : BitVec 64} {n : Nat}
    {plan : List (Nat × Option LeafUpdate)} (h : readPlan s va n = some plan) :
    plan.length = n := by
  simpa only [List.length_range] using (mapM_length _ _ _ h)

/-- Per-byte position in the original read plan, with its successful translation. -/
theorem readPlan_entry {s : State} {va : BitVec 64} {n : Nat}
    {plan : List (Nat × Option LeafUpdate)} (h : readPlan s va n = some plan) {i : Nat} (hi : i < n)
        :
    readAt? s (va + BitVec.ofNat 64 i) (isAligned va n) = some (plan.getD i (0, none)) := by
  have byte := mapM_some_getD
    (fun j => readAt? s (va + BitVec.ofNat 64 j) (isAligned va n))
    (List.range n) plan (0, none) h i (by simpa only [List.length_range] using hi)
  simpa only [List.getElem_range] using byte

theorem readPlan_entry_mem {plan : List (Nat × Option LeafUpdate)} {i : Nat} (h : i < plan.length) :
    plan.getD i (0, none) ∈ plan := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
  exact List.getElem_mem h

private theorem foldSameLeaf (ee : Bool) (base : Std.ExtHashMap Nat (BitVec 8))
    (entries : List (Nat × Option LeafUpdate)) (update : Option LeafUpdate)
    (all : ∀ entry ∈ entries, entry.2 = update) :
    entries.foldl (fun memory entry => applyUpdate ee memory entry.2) (applyUpdate ee base update) =
      applyUpdate ee base update := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    rw [List.foldl_cons, all entry (List.mem_cons_self), applyUpdate_idem]
    exact ih fun item member => all item (List.mem_cons_of_mem entry member)

-- CORE: the memory prefix applies one translation update for any nonempty chunk
-- whose entries share a leaf update. The update is idempotent.
theorem planUpd_uniformChunk (ee : Bool) (base : Std.ExtHashMap Nat (BitVec 8))
    (plan : List (Nat × Option LeafUpdate)) (start count : Nat) (update : Option LeafUpdate)
    (positive : 0 < count) (fits : start + count ≤ plan.length)
    (all : ∀ i < count, (plan.getD (start + i) (0, none)).2 = update) :
    planUpd ee plan base (start + count) = applyUpdate ee (planUpd ee plan base start) update := by
  unfold planUpd
  rw [List.take_add, List.foldl_append]
  let entries := (plan.drop start).take count
  have len : entries.length = count := by
    change ((plan.drop start).take count).length = count
    rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  have each : ∀ entry ∈ entries, entry.2 = update := by
    intro entry member
    obtain ⟨i, hi, picked⟩ := List.mem_iff_getElem.mp member
    have hp : start + i < plan.length := by omega
    have entryAt : entries[i] = plan.getD (start + i) (0, none) := by
      dsimp [entries]
      rw [List.getElem_take, List.getElem_drop, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem
          hp,
        Option.getD_some]
    rw [← picked, entryAt]
    exact all i (by omega)
  change entries.foldl _ _ = _
  cases h : entries with
  | nil => exact False.elim (by simp only [h, List.length_nil] at len; omega)
  | cons first rest =>
    have ea := each first (by rw [h]; exact List.mem_cons_self)
    rw [List.foldl_cons, ea]
    exact foldSameLeaf ee _ rest update (fun entry mem =>
        each entry (by rw [h]; exact List.mem_cons_of_mem _ mem))

/-- Same-page byte translations give one contiguous chunk starting at the plan entry. -/
theorem readPlan_chunkEntries {s : State} {va : BitVec 64} {n start count : Nat}
    {plan : List (Nat × Option LeafUpdate)} {c : Cfg}
    (hplan : readPlan s va n = some plan) (fits : start + count ≤ n)
    (config : cfgAt s (va + BitVec.ofNat 64 start) = some c)
    (hq : inQuantity16 (va + BitVec.ofNat 64 start) count)
    (positive : 1 ≤ count) (bounded : count ≤ 16)
    {pa : Nat} {update : Option LeafUpdate}
    (base : plan.getD start (0, none) = (pa, update)) :
    ∀ i < count, plan.getD (start + i) (0, none) = (pa + i, update) := by
  have first := readPlan_entry hplan (show start < n by omega)
  simp only [readAt?, config, base] at first
  have quantity := inQuantity16_toNat hq positive bounded
  intro i hi
  have ⟨nextCfg, next⟩ := translateLaneQ s (va + BitVec.ofNat 64 start) c _ config pa update
    first i (by omega)
  rw [← lane_add va start i] at nextCfg next
  have got := readPlan_entry hplan (show start + i < n by omega)
  have justified : readAt? s (va + BitVec.ofNat 64 (start + i)) (isAligned va n) =
      some (pa + i, update) := by
    unfold readAt?
    rw [nextCfg]
    exact next
  exact Option.some.inj (got.symm.trans justified)


end IsaWitness.Std.Mem.Store
