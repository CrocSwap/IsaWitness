/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Memory.Internal.MemReadPair
public import IsaWitness.ModelIface.Arch.Memory.Internal.ReadPlanBranches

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


omit hPR hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
    hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
    hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
    hTranslateInternalL2Tail hFetchFetchControl hFetchFetchWord in
private theorem finishReadPlan {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
    {pair hi : Bool} {c : Cfg} {plan : List (Nat × Option LeafUpdate)}
    (ran : ∃ v u, Mem_read__2 va n acc pair hi s = .ok v u ∧
      u.regs = s.regs ∧ (∀ i < n, v.extractLsb' (8 * i) 8 = planByte c.ee plan s.mem i) ∧
      u.mem = planUpd c.ee plan s.mem n ∧
      u.choiceState = s.choiceState ∧ u.cycleCount = s.cycleCount ∧ u.sailOutput = s.sailOutput) :
    ∃ v u, Mem_read__2 va n acc pair hi s = .ok v u ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside u l = CallFootprintFrames.memOutside s l) ∧
      u.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt u x = cfgAt s x) ∧
      (∀ i < n, v.extractLsb' (8 * i) 8 = planByte c.ee plan s.mem i) ∧
      u.mem = planUpd c.ee plan s.mem n ∧
      u.choiceState = s.choiceState ∧ u.cycleCount = s.cycleCount ∧ u.sailOutput = s.sailOutput :=
          by
  obtain ⟨v, u, h, regs, bytes, mem, choice, cycles, output⟩ := ran
  refine ⟨v, u, h, ?_, congrArg Regs.PSTATE regs, fun x => cfgAt_regs_only s u x
      regs,
    bytes, mem, choice, cycles, output⟩
  intro l
  unfold CallFootprintFrames.memOutside CallFootprintCore.outside
  rw [regs]

theorem readAlignedPairCross_plan {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} {k : Nat} {plan : List (Nat × Option LeafUpdate)}
    (hk : k = 4 ∨ k = 8) (I : InScope s va acc c) (J : InScope s (va + BitVec.ofNat 64 k) acc c)
    (A : DataLoadAcc acc) (M : MemPremises s) (hal : isAligned va k = true)
    (hnq : ¬ inQuantity16 va (k + k))
    (noHalves : (acc.acctype == .AccessType_ASIMD && (k + k) == 16 && IsAligned__1 va 8) = false)
    (hplan : readPlan s va (k + k) = some plan) (ok : PlanOk s va acc (k + k) plan)
    (present : ∀ i < k + k, ((planUpd c.ee plan s.mem (i + 1)).get? (plan.getD i (0,
        none)).1).isSome)
    (little : runVal (BigEndian acc.acctype) s = some false) :
    Runs (Mem_read__2 va (k + k) acc true false) s (ReadPlanPost s c plan) := by
  have aligned : va.toNat % k = 0 := by unfold isAligned at hal; simpa using hal
  have qLow : inQuantity16 va k := inQuantity16_of (by rcases hk with rfl | rfl <;> omega) (by
      omega)
  have highNat : (va + BitVec.ofNat 64 k).toNat = (va.toNat + k) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]
  have qHigh : inQuantity16 (va + BitVec.ofNat 64 k) k :=
    inQuantity16_of (by rw [highNat]; rcases hk with rfl | rfl <;> omega) (by omega)
  refine readHalvesPlan true (by omega) (by omega) I J A qLow qHigh hplan ok present
    (fun _ => rfl) fun first second => ?_
  have addr : Sail.BitVec.addInt va (Int.toNatChecked (((k + k : Nat) : Int).ediv 2) : Int) =
      va + BitVec.ofNat 64 k := by
    rcases hk with rfl | rfl
    · exact addInt_natCast va 4
    · exact addInt_natCast va 8
  refine (memRead2_alignedPairCross_run I A M (n := k + k) (by omega)
    (by simpa only [show (k + k) / 2 = k from by omega])
    hnq noHalves little ?_ ?_).mono fun _ _ produced => ?_
  · rcases hk with rfl | rfl <;> exact first
  · intro low middle post
    rcases hk with rfl | rfl
    all_goals
      have ready := second low middle post
      rw [← addr] at ready
      exact ready
  · obtain ⟨low, high, mid, lo, hi, valueEq⟩ := produced
    rw [addr] at hi
    rcases hk with rfl | rfl <;> exact ⟨low, high, mid, valueEq, lo, hi⟩


/-- Combine the verified whole-quantity and half-aligned branches with the
per-byte branch for loads that cross a 16-byte quantity unaligned. -/
theorem memRead2_plan_of_crossing
    (cross : ∀ {s : State} {va : BitVec 64} {acc : AccessDescriptor} {n : Nat}
      {pair hi : Bool} {c : Cfg} {plan : List (Nat × Option LeafUpdate)},
      InScope s va acc c → DataLoadAcc acc → MemPremises s →
      (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) →
      (pair = true → (n = 8 ∨ n = 16) ∧ hi = false) →
      (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) →
      readPlan s va n = some plan → PlanOk s va acc n plan →
      (∀ i < n, ((planUpd c.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome) →
      runVal (BigEndian acc.acctype) s = some false →
      (acc.acqsc || acc.acqpc || acc.relsc) = false →
      (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false →
      isAligned va (if pair then n / 2 else n) = false → ¬ inQuantity16 va n →
      Runs (Mem_read__2 va n acc pair hi) s (ReadPlanPost s c plan)) : MemRead2Plan := by
  intro s va acc n pair hi c plan I A M hn hp scope hplan ok present little ordered
  have finish (ran : Runs (Mem_read__2 va n acc pair hi) s (ReadPlanPost s c plan)) :=
    finishReadPlan (s := s) (va := va) (acc := acc) (n := n) (pair := pair) (hi := hi) (c :=
        c) (plan := plan) (by
      obtain ⟨v, u, execution, post⟩ := ran
      exact ⟨v, u, execution, post.regs, post.bytes, post.mem, post.choice, post.cycles,
          post.output⟩)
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
  · exact finishReadPlan (readQuantity_plan (aligned := actual) I A M hn (fun h => (hp h).1)
      quantity rfl (fun h => by
        cases e : isAligned va n
        · rfl
        · have := compat e
          simp [h] at this) noHalves hplan ok present little (fun h => compat (ordered h)))
  cases hal : actual
  · have noOrdered : (acc.acqsc || acc.acqpc || acc.relsc) = false := by
      cases h : (acc.acqsc || acc.acqpc || acc.relsc)
      · rfl
      · have := compat (ordered h)
        simp [hal] at this
    exact finish (cross I A M hn hp scope hplan ok present little noOrdered noHalves hal quantity)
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


end IsaWitness.Std.Mem.Store
