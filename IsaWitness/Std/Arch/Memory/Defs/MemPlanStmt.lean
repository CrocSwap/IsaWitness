/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Arch.Memory.Defs.StoreStmt

@[expose] public section

/-!
# Memory closure: the generic statements (L1 #4)

One chunk primitive per direction (`SingleStore`, `SingleLoad`: `AArch64_MemSingle_{set,read}__1` on a chunk inside
one 16-byte quantity) and one theorem pair over every `Mem_set__2` / `Mem_read__2` branch (`MemSet2Plan`,
`MemRead2Plan`: any size, alignment, pair flag, GPR or SIMD&FP data, acquire/release flags free). Owners:
SingleStore + MemSet2Plan wmm-1; SingleLoad + MemRead2Plan ct-1; atomics / exclusives burn-3 (on these).
-/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Mem

/-- A data store descriptor: GPR or SIMD&FP, a write, not exclusive / atomic / RCW (acquire-release free). -/
structure DataStoreAcc (acc : AccessDescriptor) : Prop where
  data : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_ASIMD
  write : acc.write = true
  read : acc.read = false
  plain : acc.exclusive = false ∧ acc.atomicop = false ∧ acc.rcw = false

/-- A data load descriptor: GPR or SIMD&FP, a read, not exclusive / atomic / RCW (acquire-release free). -/
structure DataLoadAcc (acc : AccessDescriptor) : Prop where
  data : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_ASIMD
  write : acc.write = false
  read : acc.read = true
  plain : acc.exclusive = false ∧ acc.atomicop = false ∧ acc.rcw = false

noncomputable def readAt? (s : State) (x : BitVec 64) (aligned : Bool) : Option (Nat × Option LeafUpdate) := do
  let c ← cfgAt s x
  okResult (translate c (memOf s) { fetch := false, read := true, write := false, aligned := aligned } x)

/-- Per-byte read plan (the read analogue of `writePlan`). -/
noncomputable def readPlan (s : State) (va : BitVec 64) (n : Nat) : Option (List (Nat × Option LeafUpdate)) :=
  (List.range n).mapM fun i => readAt? s (va + BitVec.ofNat 64 i) (isAligned va n)

/-- Memory after the leaf updates of the first `k` plan entries. -/
noncomputable def planUpd (ee : Bool) (plan : List (Nat × Option LeafUpdate)) (m : Std.ExtHashMap Nat (BitVec 8)) (k : Nat) :
    Std.ExtHashMap Nat (BitVec 8) :=
  (plan.take k).foldl (fun m p => applyUpdate ee m p.2) m

/-- Byte `i` a load returns: memory at its PA after the updates of bytes `0..i`. -/
noncomputable def planByte (ee : Bool) (plan : List (Nat × Option LeafUpdate)) (m : Std.ExtHashMap Nat (BitVec 8)) (i : Nat) :
    BitVec 8 :=
  (planUpd ee plan m (i + 1)).getD (plan.getD i (0, none)).1 0

/-- The common side conditions of a plan: no MMIO, no wrap, no store/read byte in a walked descriptor.
(AMENDMENT (signed by Doug 2026-12-10): the no-wrap bound is `p.1 + 1 ≤ 2 ^ 56`.) -/
def PlanOk (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (plan : List (Nat × Option LeafUpdate)) :
    Prop :=
  (∀ p ∈ plan, isMMIO p.1 = false) ∧ (∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56) ∧
  (∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
    ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
      ∀ p ∈ plan, p.1 ≠ a + j)

/-- Chunk primitive, store: one `MemSingle_set__1` on `k ≤ 16` bytes inside one 16-byte quantity.
(AMENDMENT (signed by Doug 2026-12-10): the bound is `pa + k ≤ 2 ^ 56`.) -/
def SingleStore : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned ispair : Bool) (k : Nat) (v : BitVec (k * 8))
    (c : Cfg),
    InScope s va acc c → DataStoreAcc acc → MemPremises s →
    (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) → (ispair = true → k = 8 ∨ k = 16) → inQuantity16 va k →
    (∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧
      (∀ i < k, isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56) →
    -- an ordered (acquire/release) access is aligned (else the model may take a MISALIGNEDATOMIC alignment fault)
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true) →
    ∃ u s', AArch64_MemSingle_set__1 va k acc aligned ispair v s = .ok u s' ∧
      ∃ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        s'.regs = s.regs ∧ s'.mem = storeBytes (n := k) (applyUpdate c.ee s.mem alt.update) pa (BitVec.cast (by omega) v) ∧
        s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput

/-- Chunk primitive, load: one `MemSingle_read__1` on `k ≤ 16` bytes inside one 16-byte quantity.
(AMENDMENT (signed by Doug 2026-12-10): the bound is `pa + k ≤ 2 ^ 56`.) -/
def SingleLoad : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned ispair : Bool) (k : Nat) (c : Cfg),
    InScope s va acc c → DataLoadAcc acc → MemPremises s →
    (k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8 ∨ k = 16) → (ispair = true → k = 8 ∨ k = 16) → inQuantity16 va k →
    (∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧
      (∀ i < k, isMMIO (pa + i) = false) ∧ pa + k ≤ 2 ^ 56 ∧
      -- the data bytes are in the model's memory (`PreSail.readByte` fails on an absent byte)
      (∀ i < k, ((applyUpdate c.ee s.mem alt.update).get? (pa + i)).isSome)) →
    -- an ordered (acquire/release) access is aligned (else the model may take a MISALIGNEDATOMIC alignment fault)
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → aligned = true) →
    ∃ v s', AArch64_MemSingle_read__1 va k acc aligned ispair s = .ok v s' ∧
      ∃ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧
        s'.regs = s.regs ∧ s'.mem = applyUpdate c.ee s.mem alt.update ∧
        (∀ i < k, v.extractLsb' (8 * i) 8 = (applyUpdate c.ee s.mem alt.update).getD (pa + i) 0) ∧
        s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput

/-- THE store theorem: `Mem_set__2` over every branch (single, halves, per-byte), any alignment, GPR or SIMD&FP.
Pairs store the low half first (`hi = true` pairs are LRCPC3, post-release). -/
def MemSet2Plan : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (ispair hi : Bool) (v : BitVec (n * 8))
    (c : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc c → DataStoreAcc acc → MemPremises s →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) → (ispair = true → (n = 8 ∨ n = 16) ∧ hi = false) →
    (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) →
    writePlan s va n = some plan → PlanOk s va acc n plan →
    runVal (BigEndian acc.acctype) s = some false →
    -- an ordered (acquire/release) access is aligned (else the model may take a MISALIGNEDATOMIC alignment fault)
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true) →
    ∃ s', Mem_set__2 va n acc ispair hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput

/-- THE load theorem: `Mem_read__2` over every branch; the value's bytes are the plan's bytes. -/
def MemRead2Plan : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (ispair hi : Bool) (c : Cfg)
    (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc c → DataLoadAcc acc → MemPremises s →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) → (ispair = true → (n = 8 ∨ n = 16) ∧ hi = false) →
    (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) →
    readPlan s va n = some plan → PlanOk s va acc n plan →
    -- every data byte is in the model's memory when it is read (`PreSail.readByte` fails on an absent byte)
    (∀ i < n, ((planUpd c.ee plan s.mem (i + 1)).get? (plan.getD i (0, none)).1).isSome) →
    runVal (BigEndian acc.acctype) s = some false →
    -- an ordered (acquire/release) access is aligned (else the model may take a MISALIGNEDATOMIC alignment fault)
    ((acc.acqsc || acc.acqpc || acc.relsc) = true → isAligned va n = true) →
    ∃ v s', Mem_read__2 va n acc ispair hi s = .ok v s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      (∀ i < n, v.extractLsb' (8 * i) 8 = planByte c.ee plan s.mem i) ∧
      s'.mem = planUpd c.ee plan s.mem n ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput

end IsaWitness.Std.Mem.Store
