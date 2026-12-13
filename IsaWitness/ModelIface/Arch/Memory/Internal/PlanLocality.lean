/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Memory.Defs.PlanLocality
public import IsaWitness.ModelIface.Arch.Memory.Internal.MemSet2D
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreCross

public noncomputable section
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

private theorem applyUpdate_get?_congr' (ee : Bool) (a b : Std.ExtHashMap Nat (BitVec 8))
    (update : Option LeafUpdate) (pa : Nat) (agree : a[pa]? = b[pa]?) :
    (applyUpdate ee a update)[pa]? = (applyUpdate ee b update)[pa]? := by
  cases update with
  | none => exact agree
  | some u =>
    unfold applyUpdate
    generalize List.range 8 = l
    induction l generalizing a b with
    | nil => exact agree
    | cons i l ih =>
      simp only [List.foldl_cons]
      apply ih
      simp only [Std.ExtHashMap.getElem?_insert]
      split
      · rfl
      · exact agree

private theorem applyPlanLeaves_eq_fold (ee : Bool) (plan : List (Nat × Option LeafUpdate))
    (mem : Std.ExtHashMap Nat (BitVec 8)) :
    (plan.filterMap Prod.snd).foldl (fun m u => applyUpdate ee m (some u)) mem =
      plan.foldl (fun m p => applyUpdate ee m p.2) mem := by
  induction plan generalizing mem with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨_, update⟩
    cases update with
    | none => exact ih mem
    | some u => exact ih (applyUpdate ee mem (some u))

private theorem storeFold_getElem?_outside (ee : Bool) (values : Nat → BitVec 8)
    (plan : List (Nat × Option LeafUpdate)) (start key : Nat) (m t : Std.ExtHashMap Nat (BitVec 8))
    (outside : ∀ p ∈ plan, p.1 ≠ key) (agree : m[key]? = t[key]?) :
    ((plan.zipIdx start).foldl (fun base entry =>
        (applyUpdate ee base entry.1.2).insert entry.1.1 (values entry.2)) m)[key]? =
      (plan.foldl (fun base p => applyUpdate ee base p.2) t)[key]? := by
  induction plan generalizing start m t with
  | nil => exact agree
  | cons p ps ih =>
    simp only [List.zipIdx_cons, List.foldl_cons]
    apply ih _ _ _ (fun q hq => outside q (List.mem_cons_of_mem _ hq))
    rw [Std.ExtHashMap.getElem?_insert, ite_eq_right (by simpa using outside p List.mem_cons_self)]
    exact applyUpdate_get?_congr' ee _ _ p.2 key agree

theorem storeFold_outside_data (ee : Bool) (values : Nat → BitVec 8)
    (plan : List (Nat × Option LeafUpdate)) (key : Nat) (mem : Std.ExtHashMap Nat (BitVec 8))
    (outside : ∀ p ∈ plan, p.1 ≠ key) :
    (plan.zipIdx.foldl (fun base entry =>
        (applyUpdate ee base entry.1.2).insert entry.1.1 (values entry.2)) mem).get? key =
      ((plan.filterMap Prod.snd).foldl (fun base u => applyUpdate ee base (some u)) mem).get? key :=
          by
  simp only [Std.ExtHashMap.get?_eq_getElem?, applyPlanLeaves_eq_fold]
  exact storeFold_getElem?_outside ee values plan 0 key mem mem outside rfl

theorem planUpd_outside_leaves (ee : Bool) (plan : List (Nat × Option LeafUpdate)) (n key : Nat)
    (mem : Std.ExtHashMap Nat (BitVec 8))
    (outside : ∀ u ∈ plan.filterMap Prod.snd, ∀ i < 8, key ≠ u.addr + i) :
    (planUpd ee plan mem n).get? key = mem.get? key := by
  unfold planUpd
  rw [← applyPlanLeaves_eq_fold]
  simp only [Std.ExtHashMap.get?_eq_getElem?]
  apply fold_get?_out
  intro u hu
  apply outside u
  obtain ⟨p, hp, he⟩ := List.mem_filterMap.mp hu
  exact List.mem_filterMap.mpr ⟨p, List.mem_of_mem_take hp, he⟩

theorem writePlan_validUpdates {s : State} {va : BitVec 64} {n : Nat} {c : Cfg}
    {plan : List (Nat × Option LeafUpdate)}
    (hplan : writePlan s va n = some plan)
    (hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some c) :
    ValidUpdates (memOf s) c (plan.filterMap Prod.snd) := by
  let entry := fun i => plan.getD i (0, none)
  unfold writePlan at hplan
  have size : plan.length = n := by rw [mapM_length _ _ _ hplan, List.length_range]
  have enumerated : (List.range n).map entry = plan := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, size]
    · intro i hi hi'
      simp only [List.getElem_map, List.getElem_range, entry, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi', Option.getD_some]
  have updates : pus entry n = plan.filterMap Prod.snd := by
    rw [← enumerated]
    simp only [pus, List.filterMap_map, Function.comp_def]
  rw [← updates]
  apply valid_pus c (memOf s)
      { fetch := false, read := false, write := true, aligned := isAligned va n }
    va n entry ?_ n (Nat.le_refl _)
  intro i hi
  have h := mapM_some_getD _ (List.range n) plan (0, none) hplan i (by simpa using hi)
  simp only [List.getElem_range, writeAt?, hcfg i hi, Option.bind_eq_bind, Option.bind_some] at h
  exact h

theorem storeFold_locality {s t : State} {va x : BitVec 64} {n : Nat} {c : Cfg}
    {plan : List (Nat × Option LeafUpdate)} (values : Nat → BitVec 8)
    (hplan : writePlan s va n = some plan)
    (hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some c)
    (config : cfgAt t x = cfgAt s x) (atX : cfgAt s x = some c)
    (mem : t.mem = plan.zipIdx.foldl (fun base entry =>
      (applyUpdate c.ee base entry.1.2).insert entry.1.1 (values entry.2)) s.mem)
    (walkOutside : ∀ a ∈ (translate c (memOf s) readAccess x).reads, ∀ i < 8, ∀ p ∈ plan, p.1 ≠ a +
        i)
    (dataOutside : ∀ pa, el0ReadPA? s x = some pa →
      (∀ p ∈ plan, p.1 ≠ pa) ∧ ∀ u ∈ plan.filterMap Prod.snd, ∀ i < 8, pa ≠ u.addr + i) :
    el0ReadByte? t x = el0ReadByte? s x ∧ el0ReadPA? t x = el0ReadPA? s x ∧
      (el0Write? t x).map Prod.fst = (el0Write? s x).map Prod.fst := by
  let W := fun key => ∃ p ∈ plan, p.1 = key
  refine storeLocality'_holds s t W (plan.filterMap Prod.snd) x c config
    (writePlan_validUpdates hplan hcfg) ?_ atX ?_ ?_
  · intro key outside
    rw [mem]
    exact storeFold_outside_data c.ee values plan key s.mem (fun p hp he => outside ⟨p, hp, he⟩)
  · intro a ha i hi ⟨p, hp, he⟩
    exact walkOutside a ha i hi p hp he
  · intro pa hpa
    obtain ⟨data, leaves⟩ := dataOutside pa hpa
    exact ⟨fun ⟨p, hp, he⟩ => data p hp he, leaves⟩

theorem storePlanLocality_holds : StorePlanLocality := by
  intro s va acc n pair hi v c plan I A M size pairSize scope planEq planOk little ordered
  obtain ⟨t, hrun, -, -, config, mem, -⟩ := memSet2_plan_holds s va acc n pair hi v c plan I A M
      size
    pairSize scope planEq planOk little ordered
  refine ⟨t, hrun, fun x atX walkOutside dataOutside => ?_⟩
  exact storeFold_locality (fun i => (v.cast (Nat.mul_comm n 8)).extractLsb' (8 * i) 8)
    planEq (fun i hi => (scope i hi).cfg) (config x) atX mem walkOutside dataOutside


end IsaWitness.Std.Mem.Store
