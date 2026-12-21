/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Arch.Memory.Internal.LoadChunk
public import IsaWitness.ModelIface.Arch.Memory.Defs.UserReadPlan
public import IsaWitness.ModelIface.Arch.Memory.Internal.LoadRead2
public import IsaWitness.ModelIface.Arch.Memory.Internal.ReadPlanCore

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
theorem DataLoadAcc.access {acc : AccessDescriptor} (A : DataLoadAcc acc) (aligned : Bool) :
    accessOf acc aligned = { fetch := false, read := true, write := false, aligned := aligned } :=
        by
  unfold accessOf
  rw [A.read, A.write]
  rcases A.data with kind | kind <;> rw [kind] <;> rfl

theorem readAlignment_eq (va : BitVec 64) {n : Nat}
    (size : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    IsAligned__1 va (n : Int) = isAligned va n := by
  cases h : isAligned va n
  · exact isAligned1_false va n size h
  · exact isAligned1_of va n (by omega) (by unfold isAligned at h; simpa using h)

/-- A chunk obtained from the original logical read plan, expressed at the actual
alignment used by the instruction. The latter may be stronger than the plan's. -/
private theorem plannedReadChunk {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {total start count : Nat} {plan : List (Nat × Option LeafUpdate)} (aligned : Bool)
    (A : DataLoadAcc acc) (hplan : readPlan s va total = some plan) (fits : start + count ≤ total)
    (positive : 0 < count) (bound : count ≤ 16)
    (cfg : cfgAt s (va + BitVec.ofNat 64 start) = some c)
    (quantity : inQuantity16 (va + BitVec.ofNat 64 start) count)
    (compat : isAligned va total = true → aligned = true) :
    ∃ pa update attrs ng gp,
      (translate c (memOf s) (accessOf acc aligned) (va + BitVec.ofNat 64 start)).alts =
        [⟨.ok pa attrs ng gp, update⟩] ∧
      (∀ i < count, plan.getD (start + i) (0, none) = (pa + i, update)) := by
  let x := va + BitVec.ofNat 64 start
  let entry := plan.getD start (0, none)
  have lookup := readPlan_entry hplan (show start < total by omega)
  unfold readAt? at lookup
  rw [cfg] at lookup
  change okResult (translate c (memOf s)
    { fetch := false, read := true, write := false, aligned := isAligned va total } x) = some entry
        at lookup
  obtain ⟨pa, update, hentry⟩ : ∃ pa update, entry = (pa, update) := ⟨entry.1, entry.2, rfl⟩
  rw [hentry] at lookup
  have same : translate c (memOf s) (accessOf acc aligned) x =
      translate c (memOf
          s) { fetch := false, read := true, write := false, aligned := isAligned va total } x := by
    rw [A.access]
    cases h : isAligned va total
    · simp only [h] at lookup
      exact translate_aligned_irrel c (memOf s) false true false x (pa, update) aligned lookup
    · rw [compat h]
  have actual := lookup
  rw [← same] at actual
  obtain ⟨attrs, ng, gp, singleton⟩ := UserView.okResult_singleton _ pa update actual
  exact ⟨pa, update, attrs, ng, gp, singleton,
    readPlan_chunkEntries hplan fits cfg quantity positive bound hentry⟩

private theorem planChunk_conditions {s current : State} {c : Cfg}
    {total start count pa : Nat} {plan : List (Nat × Option LeafUpdate)}
        {expected actual : Option LeafUpdate}
    (positive : 0 < count) (fits : start + count ≤ total)
    (len : plan.length = total)
    (noDevice : ∀ p ∈ plan, isMMIO p.1 = false) (bounded : ∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56)
    (present : ∀ i < total, ((planUpd c.ee plan s.mem (i + 1)).get? (plan.getD i (0,
        none)).1).isSome)
    (lanes : ∀ i < count, plan.getD (start + i) (0, none) = (pa + i, expected))
    (result : ∀ i < count, planUpd c.ee plan s.mem (start + i +
        1) = applyUpdate c.ee current.mem actual) :
    (∀ i < count, isMMIO (pa + i) = false) ∧
      pa + count ≤ 2 ^ 56 ∧ ∀ i < count, ((applyUpdate c.ee current.mem actual).get? (pa +
          i)).isSome := by
  have member (i : Nat) (hi : i < count) : (pa + i, expected) ∈ plan := by
    rw [← lanes i hi]
    exact readPlan_entry_mem (by omega)
  refine ⟨fun i hi => noDevice (pa + i, expected) (member i hi), ?_, ?_⟩
  · have noWrap := bounded (pa + (count - 1), expected) (member (count - 1) (by omega))
    simpa only [Prod.fst, Nat.add_assoc, Nat.sub_add_cancel positive] using noWrap
  · intro i hi
    simpa only [result i hi, lanes i hi, Prod.fst] using present (start + i) (by omega)

omit hMF hPR hTranslateInternalL2TopAddr hTranslateInternalL2TopFull hTranslateInternalL2TopFrame
    hTranslateInternalWpDet hTranslateInternalL2Loop hTranslateInternalL2Pre
    hTranslateInternalL2AFDB hTranslateInternalL2Igp hTranslateInternalL2S1Top
    hTranslateInternalL2Tail hFetchFetchTransport hFetchFetchControl hFetchFetchWord in
private theorem planChunk_byte {s : State} {n start count pa : Nat} {v : BitVec (n * 8)}
    {ee : Bool} {plan : List (Nat × Option LeafUpdate)} {mem : Std.ExtHashMap Nat (BitVec 8)}
    {upd : Option LeafUpdate} (i : Nat) (hi : i < count)
    (lanes : ∀ j < count, plan.getD (start + j) (0, none) = (pa + j, upd))
    (memory : ∀ j < count, planUpd ee plan s.mem (start + j + 1) = mem)
    (bytes : ∀ j < count, mem.get? (pa + j) = some (v.extractLsb' (8 * j) 8)) :
    v.extractLsb' (8 * i) 8 = planByte ee plan s.mem (start + i) := by
  unfold planByte
  rw [memory i hi, lanes i hi, Std.ExtHashMap.getD_eq_getD_getElem?,
    show mem[pa + i]? = some (v.extractLsb' (8 * i) 8) from bytes i hi, Option.getD_some]

/-- A successful translation of the second chunk after the first leaf update.
If both chunks share a leaf, the second update is already applied. -/
private theorem nextReadChunk {s middle : State} {va next : BitVec 64} {c : Cfg} {ac : Access}
    {pa pNext : Nat} {u0 u1 : Option LeafUpdate} {a0 a1 : Attrs} {g0 p0 g1 p1 : Bool}
    (low : (translate c (memOf s) ac va).alts = [⟨.ok pa a0 g0 p0, u0⟩])
    (high : (translate c (memOf s) ac next).alts = [⟨.ok pNext a1 g1 p1, u1⟩])
    (memory : middle.mem = applyUpdate c.ee s.mem u0) :
    ∃ uApplied a g p,
      (translate c (memOf middle) ac next).reads = (translate c (memOf s) ac next).reads ∧
      (translate c (memOf middle) ac next).alts = [⟨.ok pNext a g p, uApplied⟩] ∧
      applyUpdate c.ee middle.mem uApplied = applyUpdate c.ee (applyUpdate c.ee s.mem u0) u1 := by
  have highOk : okResult (translate c (memOf s) ac next) = some (pNext, u1) := by
    rw [okResult, high]
  cases u0 with
  | none =>
    have same : memOf middle = memOf s := by unfold memOf; rw [memory]; rfl
    exact ⟨u1, a1, g1, p1, by rw [same], by rw [same]; exact high, by rw [memory]⟩
  | some upd =>
    have physical : memOf middle = writeDesc (memOf s) c.ee upd.addr upd.new := by
      unfold memOf
      rw [memory, memOf_applyUpdate]
    have member : (⟨.ok pa a0 g0 p0, some upd⟩ : Alt) ∈ (translate c (memOf s) ac va).alts := by
      rw [low]
      exact List.mem_singleton_self _
    obtain ⟨sameReads, nextResult⟩ := translate_after_update c (memOf s) ac va next
      member rfl rfl highOk
    rw [← physical] at sameReads nextResult
    rcases nextResult with yes | ⟨same, already⟩
    · obtain ⟨a, g, p, one⟩ := UserView.okResult_singleton _ pNext u1 yes
      exact ⟨u1, a, g, p, sameReads, one, by rw [memory]⟩
    · obtain ⟨a, g, p, one⟩ := UserView.okResult_singleton _ pNext none already
      refine ⟨none, a, g, p, sameReads, one, ?_⟩
      rw [memory, same, applyUpdate_idem]
      rfl


-- CORE: compose two virtual loads and their walk updates against one read plan.
theorem readHalvesPlan {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {k : Nat} {plan : List (Nat × Option LeafUpdate)} {body : SailM (BitVec ((k + k) * 8))}
    (aligned : Bool) (positive : 0 < k) (bound : k ≤ 16)
    (I : InScope s va acc c) (J : InScope s (va + BitVec.ofNat 64 k) acc c) (A : DataLoadAcc acc)
    (qLow : inQuantity16 va k) (qHigh : inQuantity16 (va + BitVec.ofNat 64 k) k)
    (hplan : readPlan s va (k + k) = some plan) (ok : PlanOk s va acc (k + k) plan)
    (present : ∀ i < k + k, ((planUpd c.ee plan s.mem (i + 1)).get? (plan.getD i (0,
        none)).1).isSome)
    (compat : isAligned va (k + k) = true → aligned = true)
    (bodyRun : ChunkReadReady s va acc c aligned k →
      (∀ (low : BitVec (k * 8)) (middle : State),
        ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee k low middle →
        InScope middle (va + BitVec.ofNat 64 k) acc c ∧
          ChunkReadReady middle (va + BitVec.ofNat 64 k) acc c aligned k) →
      Runs body s (HalvesReadPost s va acc c aligned k)) :
    Runs body s (ReadPlanPost s c plan) := by
  let vHigh := va + BitVec.ofNat 64 k
  have len := readPlan_length hplan
  have v0 : va + BitVec.ofNat 64 0 = va := BitVec.add_zero va
  have cfg0 : cfgAt s (va + BitVec.ofNat 64 0) = some c := by simpa only [v0] using I.cfg
  have q0 : inQuantity16 (va + BitVec.ofNat 64 0) k := by simpa only [v0] using qLow
  obtain ⟨pa0, u0, a0, g0, p0, lo, loLanes⟩ :=
    plannedReadChunk aligned A hplan (start := 0) (count := k) (by omega)
      positive bound cfg0 q0 compat
  rw [v0] at lo
  have loLane : ∀ i < k, plan.getD i (0, none) = (pa0 + i, u0) := by
    simpa only [Nat.zero_add] using loLanes
  obtain ⟨pa1, u1, a1, g1, p1, high, hiLane⟩ :=
    plannedReadChunk aligned A hplan (start := k) (count := k) (by
        omega) positive bound J.cfg qHigh compat
  have initialFold (i : Nat) (pos : 0 < i) (fit : i ≤ k) :
      planUpd c.ee plan s.mem i = applyUpdate c.ee s.mem u0 := by
    have same := planUpd_uniformChunk c.ee s.mem plan 0 i u0 pos (by omega)
      (fun j hj => congrArg Prod.snd (loLanes j (by omega)))
    simpa only [Nat.zero_add, planUpd, List.take_zero, List.foldl_nil] using same
  have finalFold (i : Nat) (pos : 0 < i) (fit : i ≤ k) :
      planUpd c.ee plan s.mem (k + i) = applyUpdate c.ee (applyUpdate c.ee s.mem u0) u1 := by
    rw [planUpd_uniformChunk c.ee s.mem plan k i u1 pos (by omega)
      (fun j hj => congrArg Prod.snd (hiLane j (by omega))), initialFold k positive (Nat.le_refl _)]
  have loFold : ∀ i < k, planUpd c.ee plan s.mem (0 + i + 1) = applyUpdate c.ee s.mem u0 :=
    fun i hi => by simpa only [Nat.zero_add] using initialFold (i + 1) (by omega) (by omega)
  have loConditions : (∀ i < k, isMMIO (pa0 + i) = false) ∧ pa0 + k ≤ 2 ^ 56 ∧
      (∀ i < k, ((applyUpdate c.ee s.mem u0).get? (pa0 + i)).isSome) :=
    planChunk_conditions (current := s) positive (show 0 + k ≤ k + k by
        omega) len ok.1 ok.2.1 present loLanes loFold
  have first : ChunkReadReady s va acc c aligned k := by
    intro alt member
    rw [lo, List.mem_singleton] at member
    subst alt
    exact ⟨pa0, a0, g0, p0, rfl, loConditions⟩
  have follow : ∀ (low : BitVec (k * 8)) (middle : State),
      ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee k low middle →
      middle.regs = s.regs ∧ middle.mem = applyUpdate c.ee s.mem u0 ∧
        (∀ i < k, (applyUpdate c.ee s.mem u0).get? (pa0 + i) = some (low.extractLsb' (8 *
            i) 8)) := by
    intro low middle read
    obtain ⟨alt, member, pa, a, g, p, result, regs, mem, bytes, _⟩ := read
    rw [lo, List.mem_singleton] at member
    subst alt
    cases result
    exact ⟨regs, mem, bytes⟩
  have second (low : BitVec (k * 8)) (middle : State)
      (read : ReadPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee k low middle) :
      InScope middle vHigh acc c ∧ ChunkReadReady middle vHigh acc c aligned k := by
    obtain ⟨regs, memory, _⟩ := follow low middle read
    obtain ⟨applied, a, g, p, reads, one, net⟩ := nextReadChunk lo high memory
    have readsTrue :
        (translate c (memOf middle) (accessOf acc true) vHigh).reads =
          (translate c (memOf s) (accessOf acc true) vHigh).reads := by
      rw [reads_acc_irrel c (memOf middle) (accessOf acc true) (accessOf acc aligned) vHigh rfl,
        reads, reads_acc_irrel c (memOf s) (accessOf acc aligned) (accessOf acc true) vHigh rfl]
    refine ⟨inScope_transport J regs readsTrue (fun x h => ?_), ?_⟩
    · rw [memory]
      exact applyUpdate_isSome _ _ _ _ h
    · have hiFold : ∀ i < k, planUpd c.ee plan s.mem (k + i + 1) =
          applyUpdate c.ee middle.mem applied := by
        intro i bi
        rw [Nat.add_assoc, finalFold (i + 1) (by omega) (by omega), net]
      have highConditions := planChunk_conditions positive (show k + k ≤ k + k by omega)
        len ok.1 ok.2.1 present hiLane hiFold
      intro alt member
      rw [one, List.mem_singleton] at member
      subst alt
      exact ⟨pa1, a, g, p, rfl, highConditions⟩
  refine (bodyRun first second).mono fun value t result => ?_
  obtain ⟨low, highWord, middle, valueEq, readLow, readHigh⟩ := result
  obtain ⟨r0, memory, bytes0⟩ := follow low middle readLow
  obtain ⟨applied, a, g, p, _, highAlt, net⟩ := nextReadChunk lo high memory
  obtain ⟨alt, member, pa, a', g', p', actual, r1, mem, bytes1, cc1, cyc1, out1, -⟩ := readHigh
  rw [highAlt, List.mem_singleton] at member
  subst alt
  cases actual
  obtain ⟨_, _, _, _, _, _, _, _, _, _, cc0, cyc0, out0, -⟩ := readLow
  refine ⟨r1.trans r0, ?_, ?_, cc1.trans cc0, cyc1.trans cyc0, out1.trans out0⟩
  · rw [mem, finalFold k positive (Nat.le_refl _)]
    exact net
  · intro i bi
    rw [valueEq, extractLsb'_castWidth (by omega)]
    by_cases inLow : i < k
    · calc
        _ = low.extractLsb' (8 * i) 8 := readAppendLow (k := k) highWord low i inLow
        _ = _ := by
          simpa only [Nat.zero_add] using planChunk_byte (n := k) (v :=
              low) i inLow loLanes loFold bytes0
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ i by omega)
      have hiFold : ∀ i < k, planUpd c.ee plan s.mem (k + i + 1) =
          applyUpdate c.ee middle.mem applied := by
        intro i bi
        rw [Nat.add_assoc, finalFold (i + 1) (by omega) (by omega), net]
      exact (readAppendHigh (k := k) highWord low j).trans
        (planChunk_byte (n := k) (v := highWord) j (by omega) hiLane hiFold bytes1)



/-- The 16-byte ASIMD branch reads two virtual 8-byte halves. This includes
both pair flags; the model selects this branch before inspecting the pair flag. -/
theorem memRead2_vectorHalves_plan {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    {plan : List (Nat × Option LeafUpdate)} (pair hi : Bool)
    (I : InScope s va acc c) (J : InScope s (va + BitVec.ofNat 64 8) acc c)
    (A : DataLoadAcc acc) (M : MemPremises s)
    (vector : acc.acctype = .AccessType_ASIMD) (eightAligned : va.toNat % 8 = 0)
    (hplan : readPlan s va 16 = some plan) (ok : PlanOk s va acc 16 plan)
    (present : ∀ i < 16, ((planUpd c.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (ordered : (acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va 16 = true) :
    Runs (Mem_read__2 va 16 acc pair hi) s (ReadPlanPost s c plan) := by
  let aligned := IsAligned__1 va (if pair then 8 else 16)
  have qLow : inQuantity16 va 8 := inQuantity16_of (by omega) (by decide)
  have addr : BitVec.addInt va 8 = va + BitVec.ofNat 64 8 := addInt_natCast va 8
  have highNat : (va + BitVec.ofNat 64 8).toNat = (va.toNat + 8) % 2 ^ 64 := by
    rw [BitVec.toNat_add]
    rfl
  have qHigh : inQuantity16 (va + BitVec.ofNat 64 8) 8 := inQuantity16_of
    (by rw [highNat]; omega) (by decide)
  have compat : isAligned va 16 = true → aligned = true := by
    intro yes
    cases pair
    · exact (readAlignment_eq va (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans yes
    · exact isAligned1_of va 8 (by decide) eightAligned
  refine readHalvesPlan aligned (by decide : 0 < 8) (by
      decide) I J A qLow qHigh hplan ok present compat
    fun first second => ?_
  refine (memRead2_vectorHalves_run pair hi I A M vector eightAligned little
    (fun h => compat (ordered h)) first ?_).mono fun value t event => ?_
  · intro lo mid read
    simpa only [addr, ChunkReadReady, aligned] using second lo mid read
  · obtain ⟨lo, high, mid, valueEq, doneLow, doneHigh⟩ := event
    exact ⟨lo, high, mid, by simpa only [Sail.BitVec.castWidth_eq] using valueEq, doneLow,
      by simpa only [addr] using doneHigh⟩


end IsaWitness.Std.Mem.Store
