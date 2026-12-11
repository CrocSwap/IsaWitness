/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Translate.Internal.View
public import IsaWitness.Std.Arch.Memory.Defs.CallFootprintFrames.Shared

@[expose] public section

/-!
# Memory: write and read sets, the generic store lemma, locality (statement draft 1, wmm-1)

l1-l5-completion item 4. Statements only; the proofs compose `TranslateEquiv` (proved). Everything is stated at the
virtual-address level through `Translate.View`, so a consumer (the IM's VA-region memory frames, L5) never unfolds the
model.

* `StoreSingle` (S1): one `AArch64_MemSingle_set__1` in scope (one translation): the bytes of the value land
  little-endian at the translated PA, over memory with the translation's leaf update (AF / dirty state) applied;
  registers are unchanged; the events are the walk's descriptor accesses, the leaf update and one `memWrite`.
* `StoreGPR` (S2, the generic store lemma): `Mem_set__2` (reached by `Mem.Call.write` through `Mem_set`, and by
  `writeP` / `writePO` for pair stores) composes S1 over the model's own dispatch: one single access when the bytes
  lie in one aligned 16-byte quantity (FEAT_LSE2), two halves for an aligned pair, otherwise one single access per
  byte, each byte translated on its own. The write set is exactly the translated PAs of `va .. va+n-1` plus the leaf
  descriptors updated (AF / dirty state). Registers: whole-run frame outside `memCallWrites` (l6-2's
  `memSet2_outside`; PMU / SPE / exclusive-monitor state are in that write set, no premise).
* `LoadGPR` (S3, read set): `Mem_read` returns the bytes `el0ReadByte?` gives (generalising View's `ReadByteIsLoad`
  to `n` bytes) and changes memory only by the read's leaf update.
* `StoreLocality'` (S4): if memory changed only at data PAs `W` and by translation-shaped leaf updates
  (`ValidUpdates`: AF set / AP[2] cleared on a DBM descriptor, from the current descriptor, one per descriptor), a byte
  whose PA and walk descriptors avoid `W` and whose PA is not an updated descriptor reads the same, and its read PA
  and write PA are unchanged. Fetch is excluded: a dirty update makes a page writable, which under `SCTLR.WXN`
  removes execute permission. (The first draft `StoreLocality` is false; counterexample in its docstring.)
* `TranslateMemCongr` (S5, spec only): `translate` depends on memory only at the descriptor bytes it reads.
Consumer obligations (not premises of these lemmas): alias freedom between a framed byte's PA and the store's PAs.

Premises beyond `InScope` (each a v1 GB10 fact with evidence; exclusions named):
* `noMTE2`: FEAT_MTE2 not implemented (GB10 profile: false); the model checks tags only under `HaveMTE2Ext()`, and
  the decoder sets `acc.tagchecked` for every base-register form whether or not MTE exists;
* `plain`: not exclusive / atomic / acquire / release / RCW (those forms have their own alignment rules);
* `noAlignCheck`: `AlignmentEnforced()` is false (SCTLR_EL2.A = 0 on GB10, `vheSctlrMask`); with it an unaligned
  access faults;
* `noMMIO`: no written byte is in the model's GIC or UART page (the model's MMIO writes have side effects);
* `lse2`: FEAT_LSE2 implemented (GB10 profile; without it `Mem_set__2` still splits unaligned accesses per byte, but
  the single-access path asserts natural alignment);
* `littleEndian`: `BigEndian acc.acctype` is false (EL0 data endianness, SCTLR_ELx.E0E = 0 on GB10 Linux; S2, S3).
PMU: no PMU counter is written on these paths (`PhysMemWrite` and `AArch64_MemSingle_set__1` do not reach
`PMUEvent`; to be confirmed in the proof, else the counters join the write set rather than becoming a premise).

## Closure table (store package)

Each store class, the statement covering it and its proof (all standard axioms), or the residual that covers it.
`StoreGPR` (S2) stays the generic target; the rows below are its cases, each with the premises its statement adds.

| class (`Mem_set__2` branch) | statement | proof (module) | status |
|---|---|---|---|
| one translation (`AArch64_MemSingle_set__1`) | `StoreSingle` (S1) | `storeSingle_holds` (StoreProof) | proved |
| aligned single, `n ∈ {1,2,4,8,16}` (GPR access type) | `StoreGPRAligned` (S2a) | `storeGPRAligned_holds` (StoreProof) | proved |
| pair (STP) aligned to its half, low half first (`hi = false`), in one 16-byte quantity or crossing one | `StoreGPR` shape, every byte under `va`'s cfg | `storeGPR_pair` (= `storeGPR_pairQ` + `storeGPR_pairX`, StorePair) | proved |
| unaligned single inside one aligned 16-byte quantity (LSE2 single access) | `StoreGPRUnalignedQ` (S2c) | `storeGPRUnalignedQ_holds` (StoreUnaligned) | proved |
| single crossing a 16-byte boundary (per-byte path, `DEVPAGE2` choice) | `StoreGPRCross` (S2d), every byte under `va`'s cfg | `storeGPRCross_holds` (StoreCross) | proved |
| pair not aligned to its half size, low half first (`hi = false`): one non-atomic single access in one 16-byte quantity, else the per-byte path | `StoreGPR` shape (crossing: every byte under `va`'s cfg) | `storeGPR_pairUQ` + `storeGPR_pairUX` (StorePairU) | proved |
| pair with FEAT_LRCPC3 highest-address-first (`hi = true`) | — | — | residual |
| **every `Mem_set__2` branch** (generic store theorem): single, LSE2 single, per-byte, pair halves, SIMD halves; GPR or SIMD&FP | MemPlanStmt `MemSet2Plan` shape (plain `StoreAcc`) | `memSet2_plan` (MemSet2) | proved |
| SIMD 16-byte, 16-aligned (`STR Q`; the model's two-halves branch) | `StoreGPR` shape | `storeVec_halves` (StoreVec) | proved |
| SIMD 16-byte 8- but not 16-aligned; SIMD 16-byte pairs 8-aligned | `memSet2_plan` premise `hres` | — | residual |
| STLR* / acquire-release stores (`acqsc`, `acqpc`, `relsc` free), aligned single, GPR or SIMD&FP | `DataStoreAcc` (MemPlanStmt), S2a shape | `storeOrdAligned` (StoreOrd) | proved |
| exclusive (STXR*), atomic (LSE), RCW | — | burn-3: `Std.Memory.Atomic.memAtomic_plan` (d028231), `Std.Memory.ExclusiveMonitor` set/pass/status (598f63d, 8043e7d); RCW: FEAT_THE = F on GB10 | proved / feature-excluded |
| tag-checked (MTE), MMIO page, alignment-checked, big-endian EL0 data | excluded by `noMTE2`, `noMMIO`, `noAlignCheck`, `littleEndian` | — | GB10 premises |
| read set | `LoadGPR` (S3) | `loadGPR_holds` (StoreProof) | proved |
| locality | `StoreLocality'` (S4) | `storeLocality'_holds` (StoreLocal) | proved |
| translation memory congruence | `TranslateMemCongr` (S5) | `translateMemCongr_holds` (StoreProof) | proved |

Consumer obligation (kept, not a premise): alias freedom between a framed byte's PA and the store's PAs.
-/

namespace IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.Mem

/-- The model's little-endian store of `v` at `pa` (`ConcurrencyInterfaceV1.writeBytes`, as a map update). -/
def storeBytes {n : Nat} (m : Std.ExtHashMap Nat (BitVec 8)) (pa : Nat) (v : BitVec (8 * n)) :
    Std.ExtHashMap Nat (BitVec 8) :=
  (List.ofFn fun i : Fin n => (pa + i.val, v.extractLsb' (8 * i.val) 8)).foldl (fun m p => m.insert p.1 p.2) m

/-- The bytes `va .. va+n-1` lie in one naturally aligned 16-byte quantity: the model's own test
(`AllInAlignedQuantity va n 16`, whose body is this comparison after `n ≤ 16`). -/
def inQuantity16 (va : BitVec 64) (n : Nat) : Prop :=
  (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = true

/-- An EL0 general-purpose data store descriptor in scope, as `CreateAccDescGPR` builds it for a plain store. -/
structure StoreAcc (acc : AccessDescriptor) : Prop where
  /-- GPR or SIMD&FP data (d2.7); the SIMD 16-byte two-halves branch is excluded per statement. -/
  gpr : acc.acctype = AccessType.AccessType_GPR ∨ acc.acctype = AccessType.AccessType_ASIMD
  write : acc.write = true
  read : acc.read = false
  plain : acc.exclusive = false ∧ acc.atomicop = false ∧ acc.acqsc = false ∧ acc.acqpc = false ∧
    acc.relsc = false ∧ acc.rcw = false

/-- The machine premises shared by S1-S3 (GB10 values in the module doc). -/
structure MemPremises (s : State) : Prop where
  lse2 : featureAt s.regs .FEAT_LSE2 = true
  noMTE2 : featureAt s.regs .FEAT_MTE2 = false
  noAlignCheck : runVal (AlignmentEnforced ()) s = some false

/-- Natural alignment as the model computes it (`IsAligned va n`). -/
def isAligned (va : BitVec 64) (n : Nat) : Bool := va.toNat % n == 0

/-- The S1 conclusion for a run from `s` to `s'` storing `v` (already at width `8 * n`): some alternative of
the translation is a success at `pa`; registers are unchanged; memory is the leaf update (AF / dirty state) then
the bytes of `v` little-endian at `pa`; the run appends the walk's accesses and the leaf update, then either one
`n`-byte write or (unaligned, memory not Normal write-back: `FEAT_LSE2: access is atomic` is false) `n` one-byte
writes; the event log, oracle state, cycle count and output are otherwise kept; tags are unchanged
(AMENDMENT (signed by Doug 2026-12-10): `s'.tags = s.tags`). -/
def StorePost (s : State) (r : Result) (ee : Bool) (n : Nat) (v : BitVec (8 * n)) (s' : State) : Prop :=
  ∃ alt ∈ r.alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ s'.regs = s.regs ∧
    s'.mem = storeBytes (applyUpdate ee s.mem alt.update) pa v ∧
    (memAccesses (s'.events.toList.drop s.events.size) = accessesOf r alt.update ++ [(true, pa, n)] ∨
      memAccesses (s'.events.toList.drop s.events.size) =
        accessesOf r alt.update ++ List.ofFn (fun i : Fin n => (true, pa + i.val, 1))) ∧
    s'.events.toList.take s.events.size = s.events.toList ∧
    s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput ∧
    s'.tags = s.tags

/-- S1: a single access store, success case: every alternative of the translation succeeds, its bytes avoid the
model's MMIO pages and do not wrap the 56-bit PA space. (A translation fault ends in `AArch64_Abort`, an exception
outside this lemma.) (AMENDMENT (signed by Doug 2026-12-10): the bound is `pa + n ≤ 2 ^ 56`, so an access may end exactly at the top of
the PA space.) -/
def StoreSingle : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (aligned : Bool) (n : Nat) (v : BitVec (n * 8)) (c : Cfg),
    InScope s va acc c → StoreAcc acc → MemPremises s →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) → inQuantity16 va n →
    (∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧
      (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) →
    ∃ u s', AArch64_MemSingle_set__1 va n acc aligned false v s = .ok u s' ∧
      StorePost s (translate c (memOf s) (accessOf acc aligned) va) c.ee n (BitVec.cast (by omega) v) s'

noncomputable def writeAt? (s : State) (x : BitVec 64) (aligned : Bool) : Option (Nat × Option LeafUpdate) := do
  let c ← cfgAt s x
  okResult (translate c (memOf s) { fetch := false, read := false, write := true, aligned := aligned } x)

/-- The per-byte write plan of an `n`-byte store at `va`: each byte's PA and leaf update, translated with the
model's alignment flag for the whole access (`none` if any byte has no single successful translation, e.g. an
unaligned access to Device memory). -/
noncomputable def writePlan (s : State) (va : BitVec 64) (n : Nat) : Option (List (Nat × Option LeafUpdate)) :=
  (List.range n).mapM fun i => writeAt? s (va + BitVec.ofNat 64 i) (isAligned va n)

/-- S2: the generic store lemma for `Mem_set`. When every byte of the store has a single successful translation
(`writePlan`), the store succeeds, registers are unchanged, and memory is the old memory with each byte's leaf update
and the byte written, in address order (later bytes see earlier bytes' leaf updates, as the model performs them). -/
def StoreGPR : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (ispair hi : Bool) (v : BitVec (n * 8))
    (c : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc c → StoreAcc acc → MemPremises s →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) →
    (∀ i < n, ∃ c', InScope s (va + BitVec.ofNat 64 i) acc c') →
    writePlan s va n = some plan →
    (∀ p ∈ plan, isMMIO p.1 = false) →
    (plan.map Prod.fst).Nodup →
    -- no byte of the store lands in a descriptor any byte's walk reads (the model translates byte `i` after the
    -- earlier bytes are written; a store into its own page tables is outside this lemma)
    (∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j) →
    runVal (BigEndian acc.acctype) s = some false →
    (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false →
    ∃ s', Mem_set__2 va n acc ispair hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput

/-- S2a: `StoreGPR` for a naturally aligned, non-pair store (`Mem_set`; every aligned `STR`/`STRB`/`STRH`/`STR Q`),
taken by `Mem_set__2` as one single access. The plan's PAs lie in the 56-bit PA space (AMENDMENT (signed by Doug 2026-12-10):
`p.1 + 1 ≤ 2 ^ 56`). Pair stores and stores crossing a 16-byte boundary are `StoreGPR` (S2b). -/
def StoreGPRAligned : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (hi : Bool) (v : BitVec (n * 8))
    (c : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc c → StoreAcc acc → MemPremises s →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) → isAligned va n = true → inQuantity16 va n →
    writePlan s va n = some plan →
    (∀ p ∈ plan, isMMIO p.1 = false) → (∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56) →
    (∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j) →
    runVal (BigEndian acc.acctype) s = some false →
    (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false →
    ∃ s', Mem_set__2 va n acc false hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput

/-- S2c: `StoreGPR` for a non-pair store that is not naturally aligned but stays inside one aligned 16-byte quantity
(`Mem_set`; LSE2 makes it one single, non-atomic access after `AArch64_UnalignedAccessFaults`, which `noAlignCheck`
answers false). The plan's PAs lie in the 56-bit PA space.
(AMENDMENT (signed by Doug 2026-12-10): the bound is `p.1 + 1 ≤ 2 ^ 56`.) -/
def StoreGPRUnalignedQ : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (hi : Bool) (v : BitVec (n * 8))
    (c : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc c → StoreAcc acc → MemPremises s →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) → isAligned va n = false → inQuantity16 va n →
    writePlan s va n = some plan →
    (∀ p ∈ plan, isMMIO p.1 = false) → (∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56) →
    (∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j) →
    runVal (BigEndian acc.acctype) s = some false →
    (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false →
    ∃ s', Mem_set__2 va n acc false hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput

/-- S2d: `StoreGPR` for a non-pair store crossing a 16-byte boundary (so not aligned; `Mem_set`). The model writes it
byte by byte (the first byte, the `DEVPAGE2` choice, then bytes `1 .. n-1`), translating each byte after the earlier
bytes' writes and leaf updates. Every byte is under `va`'s configuration; the plan's PAs lie in the
56-bit PA space.
(AMENDMENT (signed by Doug 2026-12-10): the bound is `p.1 + 1 ≤ 2 ^ 56`.) -/
def StoreGPRCross : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (hi : Bool) (v : BitVec (n * 8))
    (c : Cfg) (plan : List (Nat × Option LeafUpdate)),
    InScope s va acc c → StoreAcc acc → MemPremises s →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) → ¬ inQuantity16 va n →
    (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) →
    writePlan s va n = some plan →
    (∀ p ∈ plan, isMMIO p.1 = false) → (∀ p ∈ plan, p.1 + 1 ≤ 2 ^ 56) →
    (∀ i < n, ∀ c', cfgAt s (va + BitVec.ofNat 64 i) = some c' →
      ∀ a ∈ (translate c' (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 i)).reads, ∀ j < 8,
        ∀ p ∈ plan, p.1 ≠ a + j) →
    runVal (BigEndian acc.acctype) s = some false →
    (acc.acctype == AccessType.AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false →
    ∃ s', Mem_set__2 va n acc false hi v s = .ok () s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      s'.regs.PSTATE = s.regs.PSTATE ∧ (∀ x, cfgAt s' x = cfgAt s x) ∧
      s'.mem = (plan.zipIdx).foldl (fun m (p, i) =>
        let m := applyUpdate c.ee m p.2
        m.insert p.1 ((BitVec.cast (by omega) v : BitVec (8 * n)).extractLsb' (8 * i) 8)) s.mem ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput

/-- The PA and leaf update of an EL0 data read of `x` (the read half of `el0ReadByte?`). -/
noncomputable def el0ReadAt? (s : State) (x : BitVec 64) : Option (Nat × Option LeafUpdate) := do
  let c ← cfgAt s x
  okResult (translate c (memOf s) { fetch := false, read := true, write := false, aligned := true } x)

/-- S3: the load lemma (read set), for a naturally aligned load (unaligned loads: the per-byte reads compose the same
way as S2; v1 consumers load aligned). -/
def LoadGPR : Prop :=
  ∀ (s : State) (va : BitVec 64) (acc : AccessDescriptor) (n : Nat) (c : Cfg) (bytes : List (BitVec 8)),
    InScope s va acc c → acc.acctype = AccessType.AccessType_GPR → acc.read = true → acc.write = false →
    (acc.exclusive = false ∧ acc.atomicop = false ∧ acc.acqsc = false ∧ acc.acqpc = false ∧ acc.rcw = false) →
    MemPremises s → isAligned va n = true →
    (n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) → inQuantity16 va n →
    (List.range n).mapM (fun i => el0ReadByte? s (va + BitVec.ofNat 64 i)) = some bytes →
    runVal (BigEndian acc.acctype) s = some false →
    ∃ v s', Mem_read va n acc s = .ok v s' ∧
      (∀ l : { l : Loc // ∀ w ∈ CallFootprintFrames.memCallWrites, w.overlaps l = false },
        CallFootprintFrames.memOutside s' l = CallFootprintFrames.memOutside s l) ∧
      (∀ i < n, v.extractLsb' (8 * i) 8 = bytes.getD i 0#8) ∧
      -- memory changes only by the read's leaf update (AF)
      (∀ pa u, el0ReadAt? s va = some (pa, u) → s'.mem = applyUpdate c.ee s.mem u) ∧
      s'.choiceState = s.choiceState ∧ s'.cycleCount = s.cycleCount ∧ s'.sailOutput = s.sailOutput

/-- The data access an EL0 read of `x` makes through the view. -/
def readAccess : Access := { fetch := false, read := true, write := false, aligned := true }

/-- A leaf update only sets AF (bit 10) and clears AP[2] (bit 7) of the descriptor at its address
(`Translate.leafUpdate`). -/
def AFDBOnly (u : LeafUpdate) : Prop :=
  ∃ af db, leafUpdate u.addr u.old af db = some u

/-- S4 (superseded by `StoreLocality'`; FALSE as stated). The configuration at `x` unchanged (S2 gives it); memory
changed only at data PAs `W` and by AF/dirty leaf updates `us` (applied over the old memory). A byte whose walk
descriptors and PA avoid `W`, and whose PA is not one of the updated descriptors, reads the same, at the same PA, and a
store to it reaches the same PA.

Counterexample. `AFDBOnly` does not tie an update to memory. (1) With `x`'s leaf at `A`, `W = ∅` and
`us = [{ addr := A, old := 0, new := 1 <<< 10 }]` (AF set, `af = true, db = false`), `s'` holds an invalid leaf and
`el0ReadPA? s' x = none ≠ el0ReadPA? s x`. (2) An update with `db = true` on a descriptor without DBM clears AP[2], so a
read-only page becomes writable and `el0Write? s' x ≠ none = el0Write? s x`. -/
def StoreLocality : Prop :=
  ∀ (s s' : State) (W : Nat → Prop) (us : List LeafUpdate) (x : BitVec 64) (c : Cfg),
    cfgAt s' x = cfgAt s x → (∀ u ∈ us, AFDBOnly u) →
    (∀ a, ¬ W a → s'.mem.get? a = (us.foldl (fun m u => applyUpdate c.ee m (some u)) s.mem).get? a) →
    cfgAt s x = some c →
    (∀ a ∈ (translate c (memOf s) readAccess x).reads, ∀ i < 8, ¬ W (a + i)) →
    (∀ pa, el0ReadPA? s x = some pa → ¬ W pa ∧ ∀ u ∈ us, ∀ i < 8, pa ≠ u.addr + i) →
    el0ReadByte? s' x = el0ReadByte? s x ∧ el0ReadPA? s' x = el0ReadPA? s x ∧
      (el0Write? s' x).map Prod.fst = (el0Write? s x).map Prod.fst

/-- Leaf updates that translations of memory `m` under `c` perform: each at an aligned descriptor, from its current
value, setting AF exactly when the hardware manages it (`c.ha`) and clearing AP[2] only on a DBM descriptor; at most one
update per descriptor. (A store's plan updates are of this form.) -/
def ValidUpdates (m : PhysMem) (c : Cfg) (us : List LeafUpdate) : Prop :=
  (∀ u ∈ us, u.addr % 8 = 0 ∧ u.old = readDesc m c.ee u.addr ∧
    ∃ db, (db = true → c.dbmWritable u.old.toNat = true) ∧ leafUpdate u.addr u.old c.ha db = some u) ∧
  (∀ u ∈ us, ∀ u' ∈ us, u.addr = u'.addr → u = u')

/-- S4': locality, with the updates of `us` shaped like a translation's (`ValidUpdates`; see `StoreLocality` for why
`AFDBOnly` is not enough). The configuration at `x` unchanged; memory changed only at data PAs `W` and by the updates
`us`. A byte whose walk descriptors and PA avoid `W`, and whose PA is not one of the updated descriptors, reads the same,
at the same PA, and a store to it reaches the same PA. -/
def StoreLocality' : Prop :=
  ∀ (s s' : State) (W : Nat → Prop) (us : List LeafUpdate) (x : BitVec 64) (c : Cfg),
    cfgAt s' x = cfgAt s x → ValidUpdates (memOf s) c us →
    (∀ a, ¬ W a → s'.mem.get? a = (us.foldl (fun m u => applyUpdate c.ee m (some u)) s.mem).get? a) →
    cfgAt s x = some c →
    (∀ a ∈ (translate c (memOf s) readAccess x).reads, ∀ i < 8, ¬ W (a + i)) →
    (∀ pa, el0ReadPA? s x = some pa → ¬ W pa ∧ ∀ u ∈ us, ∀ i < 8, pa ≠ u.addr + i) →
    el0ReadByte? s' x = el0ReadByte? s x ∧ el0ReadPA? s' x = el0ReadPA? s x ∧
      (el0Write? s' x).map Prod.fst = (el0Write? s x).map Prod.fst

/-- S5 (spec only): `translate` reads memory only at the descriptor bytes it reports. -/
def TranslateMemCongr : Prop :=
  ∀ (c : Cfg) (m m' : PhysMem) (acc : Access) (va : BitVec 64),
    (∀ a ∈ (translate c m acc va).reads, ∀ i < 8, m (a + i) = m' (a + i)) →
    translate c m' acc va = translate c m acc va

end IsaWitness.Std.Mem.Store
