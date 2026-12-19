/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.UserReadCallPlan
public import IsaWitness.ModelIface.Arch.Memory.Internal.StoreLocal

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

omit hMF hPR hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
    hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
    hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
    hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord in
private theorem planFold_eq (ee : Bool) (plan : List (Nat × Option
    LeafUpdate)) (mem : Std.ExtHashMap Nat (BitVec 8)) :
    (plan.filterMap Prod.snd).foldl (fun m u => applyUpdate ee m (some u)) mem =
      plan.foldl (fun m p => applyUpdate ee m p.2) mem := by
  induction plan generalizing mem with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨_, update⟩
    cases update with
    | none => exact ih mem
    | some u => exact ih (applyUpdate ee mem (some u))

private theorem readPlan_validUpdates {s : State} {va : BitVec 64} {n : Nat} {c : Cfg}
    {plan : List (Nat × Option LeafUpdate)} (hplan : Mem.Store.readPlan s va n = some plan)
    (hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some c) :
    Mem.Store.ValidUpdates (memOf s) c (plan.filterMap Prod.snd) := by
  let entry := fun i => plan.getD i (0, none)
  unfold Mem.Store.readPlan at hplan
  have size : plan.length = n := by rw [Mem.Store.mapM_length _ _ _ hplan, List.length_range]
  have enumerated : (List.range n).map entry = plan := by
    apply List.ext_getElem
    · simp only [List.length_map, List.length_range, size]
    · intro i hi hi'
      simp only [List.getElem_map, List.getElem_range, entry, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi', Option.getD_some]
  have updates : Mem.Store.pus entry n = plan.filterMap Prod.snd := by
    rw [← enumerated]
    simp only [Mem.Store.pus, List.filterMap_map, Function.comp_def]
  rw [← updates]
  apply Mem.Store.valid_pus c (memOf
      s) { fetch := false, read := true, write := false, aligned := Mem.Store.isAligned va n }
    va n entry ?_ n (Nat.le_refl _)
  intro i hi
  have h := Mem.Store.mapM_some_getD _ (List.range n) plan (0, none) hplan i (by simpa using hi)
  simp only [List.getElem_range, Mem.Store.readAt?, hcfg i hi, Option.bind_eq_bind,
      Option.bind_some] at h
  exact h


theorem readPlanFrame {s t : State} {va x : BitVec 64} {n : Nat} {C : Cfg}
    {plan : List (Nat × Option LeafUpdate)}
    (planEq : readPlan s va n = some plan)
    (hcfg : ∀ i < n, cfgAt s (va + BitVec.ofNat 64 i) = some C)
    (config : cfgAt t x = cfgAt s x) (hxC : cfgAt s x = some C)
    (mem : t.mem = planUpd C.ee plan s.mem n)
    (hdis : ∀ (q y : BitVec 64) (c : Cfg) (pa : Nat), cfgAt s y = some c →
      el0ReadPA? s q = some pa →
      ∀ a ∈ (translate c (memOf s) readAccess y).reads, ∀ i < 8, pa ≠ a + i) :
    el0ReadByte? t x = el0ReadByte? s x := by
  have hlen := Mem.Store.readPlan_length planEq
  refine (Mem.Store.storeLocality'_holds s t (fun _ => False) (plan.filterMap Prod.snd) x C config
    (readPlan_validUpdates planEq hcfg) ?_ hxC (fun _ _ _ _ h => h) ?_).1
  · intro a _
    rw [mem]
    unfold Mem.Store.planUpd
    rw [List.take_of_length_le (by omega), ← planFold_eq]
  · intro pa hpa
    refine ⟨id, fun U hU k hk => ?_⟩
    obtain ⟨p, hp, hpU⟩ := List.mem_filterMap.mp hU
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have hj' : j < n := by omega
    have e := Mem.Store.readPlan_entry planEq hj'
    unfold Mem.Store.readAt? at e
    rw [hcfg j hj'] at e
    simp only [Option.bind_eq_bind, Option.bind_some, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj,
      Option.getD_some] at e
    have e' : okResult (translate C (memOf s)
        { fetch := false, read := true, write := false, aligned := Mem.Store.isAligned va n }
        (va + BitVec.ofNat 64 j)) = some (plan[j].1, some U) := by rw [e, ← hpU]
    have hr := Mem.Store.upd_in_reads _ _ _ _ e'
    rw [Mem.Store.reads_acc_irrel C (memOf s)
      { fetch := false, read := true, write := false, aligned := Mem.Store.isAligned va n }
          Mem.Store.readAccess
      (va + BitVec.ofNat 64 j) rfl] at hr
    exact hdis x (va + BitVec.ofNat 64 j) C pa (hcfg j hj') hpa U.addr hr k hk
end IsaWitness.Std.Mem.Store
