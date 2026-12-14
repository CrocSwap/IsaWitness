/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.MemRead2
public import IsaWitness.ModelIface.Arch.Memory.Internal.MemReadCross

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


private theorem readPlan_prefix_step (ee : Bool) (mem : Std.ExtHashMap Nat (BitVec 8))
    (plan : List (Nat × Option LeafUpdate)) (i : Nat) (hi : i < plan.length) :
    planUpd ee plan mem (i + 1) =
      applyUpdate ee (planUpd ee plan mem i) (plan.getD i (0, none)).2 := by
  refine planUpd_uniformChunk ee mem plan i 1 _ (by decide) (by omega) ?_
  intro j hj
  have hz : j = 0 := by omega
  simp only [hz, Nat.add_zero]

omit hMF hPR hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
    hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
    hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
    hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord in
private theorem memRead2_nonpair_hi (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (hi :
    Bool) :
    Mem_read__2 va n acc false hi = Mem_read__2 va n acc false false := by
  cases hi
  · rfl
  · unfold Mem_read__2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false, pure_bind]

private theorem memRead2_crossPlan_from_run {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {n : Nat} {pair : Bool} {c : Cfg} {plan : List (Nat × Option LeafUpdate)}
    (A : DataLoadAcc acc) (hsize : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (hnq : ¬ inQuantity16 va n) (scope : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hplan : readPlan s va n = some plan) (ok : PlanOk s va acc n plan)
    (present : ∀ i < n, ((planUpd c.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome)
    (raw : ∀ P : Nat → Nat × Option LeafUpdate,
      (∀ i < n, okResult (translate c (memOf s) (accessOf acc false) (va + BitVec.ofNat 64
          i)) = some (P i)) →
      (∀ k < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64
          k)).reads, ∀ j < 8,
        ∀ i < n, (P i).1 ≠ a + j) →
      (∀ i < n, isMMIO (P i).1 = false) → (∀ i < n, (P i).1 + 1 ≤ 2 ^ 56) →
      (∀ i < n, ∀ j < n, UserView.OutsideLeafWrite (P j).2 (P i).1) →
      (∀ i < n, (s.mem[(P i).1]?).isSome) →
      Runs (Mem_read__2 va n acc pair false) s
        (fun v u => (∀ j < n, (Sail.BitVec.castWidth (m := 8 *
            n) v).extractLsb' (8 * j) 8 = s.mem.getD (P j).1 0) ∧
          u.mem = pf c.ee P (fun j => s.mem.getD (P j).1 0) s.mem n ∧ u.regs = s.regs ∧
          u.choiceState = s.choiceState ∧ u.cycleCount = s.cycleCount ∧ u.sailOutput =
              s.sailOutput)) :
    Runs (Mem_read__2 va n acc pair false) s (ReadPlanPost s c plan) := by
  let P : Nat → Nat × Option LeafUpdate := fun i => plan.getD i (0, none)
  have len := readPlan_length hplan
  have hal : isAligned va n = false := by
    cases h : isAligned va n
    · rfl
    · exact False.elim (hnq (inQuantity16_of_aligned hsize h))
  have entry (i : Nat) (hi : i < n) :
      okResult (translate c (memOf s) (accessOf acc false) (va + BitVec.ofNat 64
          i)) = some (P i) := by
    have e := readPlan_entry hplan hi
    unfold readAt? at e
    simpa only [(scope i hi).cfg, Option.bind_eq_bind, Option.bind_some, hal, A.access] using e
  have linked (i : Nat) (hi : i < n) : P i ∈ plan := readPlan_entry_mem (by omega)
  have disjoint (k : Nat) (hk : k < n) (a : Nat)
      (ha : a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 k)).reads)
      (j : Nat) (hj : j < 8) (i : Nat) (hi : i < n) : (P i).1 ≠ a + j :=
    ok.2.2 k hk c (scope k hk).cfg a ha j hj (P i) (linked i hi)
  have outside (i : Nat) (hi : i < n) (j : Nat) (hj : j < n) :
      UserView.OutsideLeafWrite (P j).2 (P i).1 := by
    intro u hu bit hb eq
    have e := entry j hj
    rw [A.access false] at e
    have e' : okResult (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)) =
        some ((P j).1, some u) := by
      rw [A.access true, translate_aligned_irrel c (memOf s) false true false _ _ true e]
      have pair_eq : P j = ((P j).1, some u) := by rw [← hu]
      exact e.trans (congrArg some pair_eq)
    exact disjoint j hj u.addr (upd_in_reads _ _ _ _ e') bit hb i hi eq.symm
  have unchanged (i : Nat) (hi : i < n) : ∀ k ≤ n,
      (planUpd c.ee plan s.mem k)[(P i).1]? = s.mem[(P i).1]? := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [readPlan_prefix_step c.ee s.mem plan k (by omega)]
      exact (UserView.applyUpdate_get?_outside _ _ _ _ (outside i hi k (by
          omega))).trans (ih (by omega))
  have originalPresent (i : Nat) (hi : i < n) : (s.mem[(P i).1]?).isSome := by
    have p := present i hi
    change (planUpd c.ee plan s.mem (i + 1))[(P i).1]?.isSome = true at p
    rwa [unchanged i hi (i + 1) (by omega)] at p
  have memory (k : Nat) : k ≤ n →
      pf c.ee P (fun j => s.mem.getD (P j).1 0) s.mem k = planUpd c.ee plan s.mem k := by
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [pf_succ_read c.ee P s.mem n outside originalPresent k (by omega),
        ih (by omega), readPlan_prefix_step c.ee s.mem plan k (by omega)]
  refine (raw P entry disjoint (fun i hi => ok.1 _ (linked i hi))
    (fun i hi => ok.2.1 _ (linked i hi)) outside originalPresent).mono fun v u result => ?_
  obtain ⟨bytes, mem, regs, choice, cycles, output⟩ := result
  refine ⟨regs, mem.trans (memory n (Nat.le_refl n)), ?_, choice, cycles, output⟩
  intro i hi
  have b := bytes i hi
  rw [extractLsb'_castWidth (by omega)] at b
  unfold planByte
  rw [Std.ExtHashMap.getD_eq_getD_getElem?] at b
  rw [Std.ExtHashMap.getD_eq_getD_getElem?]
  change _ = ((planUpd c.ee plan s.mem (i + 1))[(P i).1]?).getD 0
  rw [unchanged i hi (i + 1) (by omega)]
  exact b


theorem memRead2_plan : MemRead2Plan := by
  apply memRead2_plan_of_crossing
  intro s va acc n pair hi c plan I A M hn hp scope hplan ok present little noOrdered noHalves hal
      hnq
  have size : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
    rcases hn with rfl | hs
    · exact False.elim (hnq (inQuantity16_of_aligned (Or.inl rfl) (isAligned_one va)))
    · exact hs
  have eqHi : Mem_read__2 va n acc pair hi = Mem_read__2 va n acc pair false := by
    cases pair
    · exact memRead2_nonpair_hi va n acc hi
    · rw [(hp rfl).2]
  have align : IsAligned__1 va
      (if pair then ((Sail.Int.toNatChecked ((n :
          Int).ediv 2) : Nat) : Int) else (n : Int)) = false := by
    cases pair
    · exact isAligned1_false va n hn hal
    · obtain ⟨hs, _⟩ := hp rfl
      rcases hs with rfl | rfl
      · exact isAligned1_false va 4 (by decide) hal
      · exact isAligned1_false va 8 (by decide) hal
  rw [eqHi]
  refine memRead2_crossPlan_from_run A hn hnq scope hplan ok present fun P p disjoint regular wrap
      outside data => ?_
  exact memRead2_cross_run pair I A M noOrdered size align hnq little noHalves P
    scope p disjoint regular wrap outside data


end IsaWitness.Std.Mem.Store
