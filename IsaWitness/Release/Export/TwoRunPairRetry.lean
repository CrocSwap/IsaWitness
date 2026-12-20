/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Export.PairRetrySupply
public import IsaWitness.Release.Export.TwoRunStpPre
public import IsaWitness.Release.Export.TwoRunStpOffset
public import IsaWitness.Release.Export.UserEntryMemQuiet

/-!
# D2711 E-IW Pair + Abort-Mem Supply (`Release.Export.TwoRunPairRetry`)

Public Release export of the D2711 pair fault/retry/commit supply for the generic
committed-instruction transfer (D2709/D2710/D2711):
* `DataAbortEntryMem`, `translateData_fault_taken_with_mem`, `storeHalf_with_mem`,
  `readHalf_with_mem` (exact pre-abort memory + walk descriptor updates);
* `set2_alignedPairCross_with_post`, `memSet2_pairAlignedCross_retry`,
  `memRead2_pairAlignedCross_retry` (3-way commit / low-fault / high-fault-with-low-prefix);
* `storePost_physFrame`, `readPost_physFrame`, `storePost_split_phys` (physical PA frame outside
  descriptors and written bytes, covering hidden/unmapped/TBI-aliased bytes);
* `splitStore_prefixAbsorb_va` (migration-safe VA-level repeated-prefix absorption);
* `stpPre_split_dichotomy` and `stpOffset_split_dichotomy` (one-cycle `__DecodeA64` dichotomy
  with certified no-writeback on fault and exact `StorePost`s on commit/high-fault);
* `entryMemQuiet` (exception-entry memory and tag quietness).
-/

public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store
open IsaWitness.ModelIface.Step.Export.PairRetrySupply
open IsaWitness.Release.TwoRun.Store

namespace IsaWitness.Release.Export.TwoRunPairRetry
set_option autoImplicit false

export IsaWitness.ModelIface.Step.Export.PairRetrySupply
  (DataAbortWitness DataAbortEntryMem dataAbortEntryMem_mono translateData_fault_taken_with_mem
   storeHalf_with_mem readHalf_with_mem
   set2_alignedPairCross_with_post read2_alignedPairCross_with_post memSet2_pairAlignedCross_retry
   memRead2_pairAlignedCross_retry
   storePost_physFrame readPost_physFrame storePost_split_phys splitStore_prefixAbsorb_va)

export IsaWitness.Release.Export.UserEntry (entryMemQuiet)

/-- One-cycle `__DecodeA64` dichotomy for `STP` pre-index on a split 8-byte-aligned pair store:
either commits both halves (with exact `low`/`high` `StorePost`s and writeback `preEnd`), or
takes a precise data abort with ZERO writeback (either low fault with 0 data writes, or high fault
with exact low-half `StorePost` carried into `DataAbortEntryMem`). -/
theorem stpPre_split_dichotomy [IsaWitness.ModelIface.Step.StepFacts]
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.Fields)
    (s : State) (D : AccessDescriptor) (va : BitVec 64) (acc : AccessDescriptor)
    (h : PreInput x s D va acc false) (real : Type) [SailReal real] (pc : Int)
    {terminalLow : State → Prop}
    {terminalHigh : ∀ {n : Nat}, BitVec (8 * readHalf n) → State → State → Prop}
    {c : Cfg} {n : Nat} (value : BitVec (n * 8))
    (hcall : preCall x va acc false s (preState x s) =
      Mem_set__2 va n acc true false value (preState x s))
    (scope : InScope (preState x s) va acc c) (store : StoreAcc acc)
    (memory : MemPremises (preState x s))
    (gpr : acc.acctype = .AccessType_GPR)
    (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true)
    (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) (preState x s) = some false)
    (firstRam : ∀ alt ∈ (translate c (memOf (preState x s)) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (secondRam : ∀ (low : BitVec (8 * readHalf n)) t,
      StorePost (preState x s) (translate c (memOf (preState x s)) (accessOf acc true) va)
        c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true)
            (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (entryLow : DataAbortEntryMem terminalLow (preState x s) c acc true va)
    (entryHigh : ∀ (low : BitVec (8 * readHalf n)) t,
      (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) →
      StorePost (preState x s) (translate c (memOf (preState x s)) (accessOf acc true) va)
        c.ee (readHalf n) low t →
      DataAbortEntryMem (terminalHigh (n := n) low t) t c acc true
        (BitVec.addInt va (readHalf n))) :
    (∃ final mid, ∃ (low high : BitVec (8 * readHalf n)),
      (__DecodeA64 (real := real) pc (IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.data.encode x) : SailM Unit) s =
        .ok () (preEnd x.Rn va final) ∧
      (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) ∧
      (∀ j < readHalf n, high.extractLsb' (8 * j) 8 = value.extractLsb' (8 * (readHalf n + j)) 8) ∧
      StorePost (preState x s) (translate c (memOf (preState x s)) (accessOf acc true) va)
        c.ee (readHalf n) low mid ∧
      StorePost mid (translate c (memOf mid) (accessOf acc true) (BitVec.addInt va (readHalf n)))
        c.ee (readHalf n) high final) ∨
    (∃ final,
      (__DecodeA64 (real := real) pc (IsaWitness.Forms.Impl.Forms.LoadStore.StpPre.data.encode x) : SailM Unit) s =
        .error (.User (.Error_ExceptionTaken ())) final ∧
      ((DataAbortWitness (preState x s) c acc true va final ∧ terminalLow final) ∨
        ∃ (low : BitVec (8 * readHalf n)) (mid : State),
          (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) ∧
          StorePost (preState x s) (translate c (memOf (preState x s)) (accessOf acc true) va)
            c.ee (readHalf n) low mid ∧
          DataAbortWitness mid c acc true (BitVec.addInt va (readHalf n)) final ∧
          terminalHigh (n := n) low mid final)) := by
  have hraw := memSet2_pairAlignedCross_retry (terminalLow := terminalLow)
    (terminalHigh := @terminalHigh) scope store memory gpr value
    width aligned crosses little firstRam secondRam entryLow entryHigh
  rcases hraw with ⟨final, mid, low, high, hok, hlo, hhi, hp1, hp2⟩ | ⟨final, herr, hterm⟩
  · left
    refine ⟨final, mid, low, high, ?_, hlo, hhi, hp1, hp2⟩
    rw [stpPreStep x s D va acc false h real pc, hcall, hok]
  · right
    refine ⟨final, ?_, hterm⟩
    rw [stpPreFault x s D va acc false h real pc, hcall]
    exact herr

/-- One-cycle `__DecodeA64` dichotomy for `STP` signed-offset on a split 8-byte-aligned pair store:
either commits both halves (with exact `low`/`high` `StorePost`s and SPE tail), or takes a
precise data abort (either low fault with 0 data writes, or high fault with exact low-half
`StorePost` carried into `DataAbortEntryMem`). -/
theorem stpOffset_split_dichotomy [IsaWitness.ModelIface.Step.StepFacts]
    (x : IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.Fields)
    (s : State) (D : AccessDescriptor) (va : BitVec 64) (acc : AccessDescriptor)
    (h : OffsetInput x s D va acc false) (real : Type) [SailReal real] (pc : Int)
    {terminalLow : State → Prop}
    {terminalHigh : ∀ {n : Nat}, BitVec (8 * readHalf n) → State → State → Prop}
    {c : Cfg} {n : Nat} (value : BitVec (n * 8))
    (hcall : offsetCall x va acc false s (offsetState x s) =
      Mem_set__2 va n acc true false value (offsetState x s))
    (scope : InScope (offsetState x s) va acc c) (store : StoreAcc acc)
    (memory : MemPremises (offsetState x s))
    (gpr : acc.acctype = .AccessType_GPR)
    (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true)
    (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) (offsetState x s) = some false)
    (firstRam : ∀ alt ∈ (translate c (memOf (offsetState x s)) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (secondRam : ∀ (low : BitVec (8 * readHalf n)) t,
      StorePost (offsetState x s) (translate c (memOf (offsetState x s)) (accessOf acc true) va)
        c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true)
            (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (entryLow : DataAbortEntryMem terminalLow (offsetState x s) c acc true va)
    (entryHigh : ∀ (low : BitVec (8 * readHalf n)) t,
      (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) →
      StorePost (offsetState x s) (translate c (memOf (offsetState x s)) (accessOf acc true) va)
        c.ee (readHalf n) low t →
      DataAbortEntryMem (terminalHigh (n := n) low t) t c acc true
        (BitVec.addInt va (readHalf n))) :
    (∃ final mid, ∃ (low high : BitVec (8 * readHalf n)),
      (__DecodeA64 (real := real) pc (IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.data.encode x) : SailM Unit) s =
        IsaWitness.Forms.Impl.LdstKit.speTail.run final ∧
      (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) ∧
      (∀ j < readHalf n, high.extractLsb' (8 * j) 8 = value.extractLsb' (8 * (readHalf n + j)) 8) ∧
      StorePost (offsetState x s) (translate c (memOf (offsetState x s)) (accessOf acc true) va)
        c.ee (readHalf n) low mid ∧
      StorePost mid (translate c (memOf mid) (accessOf acc true) (BitVec.addInt va (readHalf n)))
        c.ee (readHalf n) high final) ∨
    (∃ final,
      (__DecodeA64 (real := real) pc (IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset.data.encode x) : SailM Unit) s =
        .error (.User (.Error_ExceptionTaken ())) final ∧
      ((DataAbortWitness (offsetState x s) c acc true va final ∧ terminalLow final) ∨
        ∃ (low : BitVec (8 * readHalf n)) (mid : State),
          (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) ∧
          StorePost (offsetState x s) (translate c (memOf (offsetState x s)) (accessOf acc true) va)
            c.ee (readHalf n) low mid ∧
          DataAbortWitness mid c acc true (BitVec.addInt va (readHalf n)) final ∧
          terminalHigh (n := n) low mid final)) := by
  have hraw := memSet2_pairAlignedCross_retry (terminalLow := terminalLow)
    (terminalHigh := @terminalHigh) scope store memory gpr value
    width aligned crosses little firstRam secondRam entryLow entryHigh
  rcases hraw with ⟨final, mid, low, high, hok, hlo, hhi, hp1, hp2⟩ | ⟨final, herr, hterm⟩
  · left
    refine ⟨final, mid, low, high, ?_, hlo, hhi, hp1, hp2⟩
    rw [stpOffsetStep x s D va acc false h real pc]
    simp only [Bind.bind, EStateM.bind, hcall, hok]
  · right
    refine ⟨final, ?_, hterm⟩
    rw [stpOffsetFault x s D va acc false h real pc, hcall]
    exact herr

end IsaWitness.Release.Export.TwoRunPairRetry
