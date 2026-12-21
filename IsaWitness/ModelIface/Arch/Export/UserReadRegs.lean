/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.StoreStmt
public import IsaWitness.Arch.Interface.Memory.Store
public import IsaWitness.ModelIface.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.ModelIface.Arch.Interface.Defs.Memory.Defs.MemPlanStmt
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
# `ModelIface.Arch.Export.UserReadRegs`: a planned read keeps the registers (D B1b-2)

Under the `ReadCallPlan` premises, a successful read run ends with exactly the start registers.
The internal `ReadPlanPost.regs` already carries this; the published `ReadCallPlan` keeps only
the PSTATE and configuration projections. `readCallPlan_regs` exports the full register frame.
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

private theorem regsPlan_prefix_step (ee : Bool) (mem : Std.ExtHashMap Nat (BitVec 8))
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
private theorem regsRead2_nonpair_hi (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (hi :
    Bool) :
    Mem_read__2 va n acc false hi = Mem_read__2 va n acc false false := by
  cases hi
  · rfl
  · unfold Mem_read__2
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.and_false, pure_bind]

omit hMF hPR hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
    hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
    hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
    hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord in
theorem regsReadPair_model (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) (pair : Bool)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    Mem_read__1 va n acc pair = Mem_read__2 va n acc pair false := by
  have allowed : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
    rcases hn with rfl | rfl | rfl | rfl | rfl <;> rfl
  unfold Mem_read__1
  simp only [allowed, ArmFull.assert, PreSail.assert, ↓reduceIte, pure_bind]
  funext s
  simp only [Functor.map, EStateM.map]
  cases Mem_read__2 va n acc pair false s <;> simp only [Sail.BitVec.castWidth_eq]

private theorem regsRead2_cross {s : State} {va : BitVec 64} {acc : AccessDescriptor}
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
    Runs (Mem_read__2 va n acc pair false) s (fun _ u => u.regs = s.regs) := by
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
      rw [regsPlan_prefix_step c.ee s.mem plan k (by omega)]
      exact (UserView.applyUpdate_get?_outside _ _ _ _ (outside i hi k (by
          omega))).trans (ih (by omega))
  have originalPresent (i : Nat) (hi : i < n) : (s.mem[(P i).1]?).isSome := by
    have p := present i hi
    change (planUpd c.ee plan s.mem (i + 1))[(P i).1]?.isSome = true at p
    rwa [unchanged i hi (i + 1) (by omega)] at p
  exact (raw P entry disjoint (fun i hi => ok.1 _ (linked i hi))
    (fun i hi => ok.2.1 _ (linked i hi)) outside originalPresent).mono
      fun _ _ result => result.2.2.1

/-- The planned `Mem_read__2` run succeeds and keeps the registers (the `regs` field of the
internal branch posts, which `MemRead2Plan` drops). -/
theorem memRead2_regs (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat)
    (pair hi : Bool) (c : Cfg) (plan : List (Nat × Option LeafUpdate))
    (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s)
    (hn : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (hp : pair = true → (n = 8 ∨ n = 16) ∧ hi = false)
    (scope : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (hplan : readPlan s va n = some plan) (ok : PlanOk s va acc n plan)
    (present : ∀ i < n, ((planUpd c.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true) :
    ∃ v u, Mem_read__2 va n acc pair hi s = .ok v u ∧ u.regs = s.regs := by
  have finish (ran : Runs (Mem_read__2 va n acc pair hi) s (ReadPlanPost s c plan)) :
      ∃ v u, Mem_read__2 va n acc pair hi s = .ok v u ∧ u.regs = s.regs := by
    obtain ⟨v, u, execution, post⟩ := ran
    exact ⟨v, u, execution, post.regs⟩
  by_cases vector : acc.acctype = .AccessType_ASIMD ∧ n = 16 ∧ va.toNat % 8 = 0
  · obtain ⟨kind, rfl, aligned⟩ := vector
    exact finish (memRead2_vectorHalves_plan pair hi I (scope 8 (by decide)) A M kind aligned
      hplan ok present little ordered)
  have noHalves := read_noASIMDHalves A vector
  let actual := isAligned va (if pair then n / 2 else n)
  have compat : isAligned va n = true → actual = true := by
    intro h
    cases e : pair
    · simpa only [actual, e, Bool.false_eq_true, ↓reduceIte] using h
    · simpa only [actual, e, ↓reduceIte] using readPairAlignment (hp e).1 h
  by_cases quantity : inQuantity16 va n
  · obtain ⟨v, u, execution, regs, -⟩ := readQuantity_plan (hi := hi) (aligned := actual) I A M hn
      (fun h => (hp h).1) quantity rfl (fun h => by
        cases e : isAligned va n
        · rfl
        · have := compat e
          simp [h] at this) noHalves hplan ok present little (fun h => compat (ordered h))
    exact ⟨v, u, execution, regs⟩
  cases hal : actual
  · have noOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false := by
      cases h : (acc.acqsc || acc.acqpc || acc.relsc)
      · rfl
      · have := compat (ordered h)
        simp [hal] at this
    have hal' : isAligned va (if pair then n / 2 else n) = false := hal
    have size : n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := by
      rcases hn with rfl | hs
      · exact False.elim (quantity (inQuantity16_of_aligned (Or.inl rfl) (isAligned_one va)))
      · exact hs
    have eqHi : Mem_read__2 va n acc pair hi = Mem_read__2 va n acc pair false := by
      cases pair
      · exact regsRead2_nonpair_hi va n acc hi
      · rw [(hp rfl).2]
    have align : IsAligned__1 va
        (if pair then ((Sail.Int.toNatChecked ((n :
            Int).ediv 2) : Nat) : Int) else (n : Int)) = false := by
      cases pair
      · exact isAligned1_false va n hn hal'
      · obtain ⟨hs, _⟩ := hp rfl
        rcases hs with rfl | rfl
        · exact isAligned1_false va 4 (by decide) hal'
        · exact isAligned1_false va 8 (by decide) hal'
    rw [eqHi]
    exact regsRead2_cross A hn quantity scope hplan ok present fun P p disjoint regular wrap
      outside data => memRead2_cross_run pair I A M noOrdered size align quantity little noHalves
        P scope p disjoint regular wrap outside data
  · cases pair
    · have ha : isAligned va n = true := hal
      exact False.elim (quantity (inQuantity16_of_aligned hn ha))
    · obtain ⟨pairSize, rfl⟩ := hp rfl
      have ha : isAligned va (n / 2) = true := hal
      rcases pairSize with rfl | rfl
      · exact finish (readAlignedPairCross_plan (k := 4) (Or.inl rfl) I (scope 4 (by decide))
          A M ha quantity noHalves hplan ok present little)
      · exact finish (readAlignedPairCross_plan (k := 8) (Or.inr rfl) I (scope 8 (by decide))
          A M ha quantity noHalves hplan ok present little)

/-- **A planned read keeps the registers.** Under the `ReadCallPlan` premises, every successful
`readP` run ends with the start registers (`ReadPlanPost.regs`, exported).

Not for exclusive loads: `DataLoadAcc.plain` requires `acc.exclusive = false` (and `atomicop`,
`rcw` false), so `LDXR` / `LDAXR` (which set the exclusive monitor) are outside these premises. -/
theorem readCallPlan_regs {s t : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {pair : Bool} {c : Cfg} {plan : List (Nat × Option LeafUpdate)} {v : BitVec (n * 8)}
    (I : InScope s va acc c) (A : DataLoadAcc acc) (M : MemPremises s)
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (pairSize : pair = true → n = 8 ∨ n = 16)
    (scope : ∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c)
    (planEq : readPlan s va n = some plan) (planOk : PlanOk s va acc n plan)
    (backed : ∀ i < n, ((planUpd c.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true)
    (hrun : (IsaWitness.Std.Call.mem (Mem.Call.readP va n acc pair)).run s = .ok v t) :
    t.regs = s.regs := by
  obtain ⟨v', u, h, regs⟩ := memRead2_regs s va acc n pair false c plan I A M size
    (fun hp => ⟨pairSize hp, rfl⟩) scope planEq planOk backed little ordered
  have h' : (IsaWitness.Std.Call.mem (Mem.Call.readP va n acc pair)).run s = .ok v' u := by
    change Mem_read__1 va n acc pair s = .ok v' u
    rw [regsReadPair_model va n acc pair size]
    exact h
  have := hrun.symm.trans h'
  cases this
  exact regs

end IsaWitness.Std.Mem.Store
