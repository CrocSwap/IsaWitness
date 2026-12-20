/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.PairTerminal
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryStoreTerminal
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryLoadTerminal
public import IsaWitness.ModelIface.Step.Shims

/-!
# D2711 E-IW Pair + Abort-Mem Supply (`PairRetrySupply`)

Strengthens `MemoryLoadTerminal` and `PairTerminal` for the generic committed-instruction transfer
(D2709/D2710/D2711) without modifying any existing signatures:
1. `DataAbortEntryMem`: carries the exact pre-abort memory `before.mem = applyUpdate c.ee s.mem alt.update`
   alongside `before.regs = s.regs` and `alt ∈ (translate ...).alts` (fixing the arbitrary-memory
   quantification of `DataAbortEntryWith`), with `AArch64_Abort` determining `ELR` and target EL.
2. `translateData_fault_taken_with_mem`, `readHalf_with_mem`, `storeHalf_with_mem`.
3. `set2_alignedPairCross_with_post`, `memSet2_pairAlignedCross_retry` (3-way split-STP dichotomy:
   full commit with both `StorePost`s and exact low/high bytes; low fault with 0 data writes; high
   fault with exact low-half `StorePost` carried into `DataAbortEntryMem`).
4. `read2_alignedPairCross_with_post`, `memRead2_pairAlignedCross_retry` (3-way split-LDP dichotomy:
   full commit with both `ReadPost`s and exact low/high bytes; low fault; high fault with low
   `ReadPost` carried into `DataAbortEntryMem`).
5. Physical-level `storePost_physFrame` and `readPost_physFrame`: exact physical byte delta outside
   descriptor updates and written bytes (covers hidden/unmapped/TBI-aliased bytes with no
   `el0ReadByte?` readability restriction).
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime
open IsaWitness.Std.Kit.Closure.UserOnly (ReadBacked)
open IsaWitness.ModelIface.Model

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false
section WithStepFacts
variable [IsaWitness.ModelIface.Step.StepFacts]

/-! ## 1. `DataAbortWitness` & `DataAbortEntryMem`: exact pre-abort memory + walk descriptor update -/

/-- Concrete data-abort witness: an actual faulting translation alternative `alt`, a matching
`FaultRecord` with `fault.access = acc`, the exact pre-abort state `before` (`before.regs = s.regs`
and `before.mem = applyUpdate c.ee s.mem alt.update`), and `AArch64_Abort va fault before` taking
the exception to `final`. -/
def DataAbortWitness (s : State) (c : Cfg) (acc : AccessDescriptor)
    (aligned : Bool) (va : BitVec 64) (final : State) : Prop :=
  ∃ (fault : FaultRecord) (before : State) (alt : Alt),
    alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts ∧
    (∃ kind level, alt.outcome = .fault kind level) ∧
    Exception.TranslationFaultShape fault ∧ fault.access = acc ∧
    before.regs = s.regs ∧ before.mem = applyUpdate c.ee s.mem alt.update ∧
    AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final

/-- Data-abort entry predicate carrying the exact pre-abort state `before` (`before.regs = s.regs`
and `before.mem = applyUpdate c.ee s.mem alt.update` for a faulting `alt` of the translation),
with `AArch64_Abort` determining `ELR` and exception target EL (no fixed EL1 assumption). -/
def DataAbortEntryMem (terminal : State → Prop) (s : State) (c : Cfg) (acc : AccessDescriptor)
    (aligned : Bool) (va : BitVec 64) : Prop :=
  ∀ (fault : FaultRecord) (before : State) (alt : Alt),
    alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts →
    (∃ kind level, alt.outcome = .fault kind level) →
    Exception.TranslationFaultShape fault → fault.access = acc →
    before.regs = s.regs → before.mem = applyUpdate c.ee s.mem alt.update →
    ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧
      terminal final

omit [IsaWitness.ModelIface.Step.StepFacts] in
theorem dataAbortEntryMem_mono {t1 t2 : State → Prop} {s : State} {c : Cfg}
    {acc : AccessDescriptor} {aligned : Bool} {va : BitVec 64}
    (h : DataAbortEntryMem t1 s c acc aligned va) (hm : ∀ u, t1 u → t2 u) :
    DataAbortEntryMem t2 s c acc aligned va := by
  intro fault before alt halt hfault hsh hacc hregs hmem
  obtain ⟨final, habort, ht1⟩ := h fault before alt halt hfault hsh hacc hregs hmem
  exact ⟨final, habort, hm final ht1⟩

theorem translateData_fault_taken_with_mem {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c)
    (dataKind : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD)
    (aligned : Bool)
    (faults : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (entry : DataAbortEntryMem terminal s c acc aligned va) :
    ∀ cut, Frame s cut → ∃ ad u,
      AArch64_TranslateAddress va acc aligned n cut = .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final ∧
        DataAbortWitness s c acc aligned va final ∧ terminal final := by
  intro cut frame
  have scopeCut := inScope_same_regs_mem scope frame.1 frame.2.1
  obtain ⟨ad, beforeAbort, translated, alt, member, _, agrees, walked, _, abi⟩ :=
    Exception.translateAddress_with_fault_shape scopeCut aligned n
  have bytes : memOf cut = memOf s := by unfold memOf; rw [frame.2.1]
  have memberS : alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts := by
    simpa only [bytes] using member
  obtain ⟨kind, level, outcome⟩ := faults alt memberS
  rw [outcome] at agrees
  simp only [Agrees] at agrees
  have faulted : IsFault ad = true := by
    rw [IsFault, agrees.2.1]
    cases kind <;> rfl
  obtain ⟨shape, access⟩ := abi faulted
  have leafRegs : (leafBase acc (translate c (memOf cut) (accessOf acc aligned) va) cut).regs =
      cut.regs := by
    unfold leafBase
    split
    · rw [regsAt_data (by rcases dataKind with kind | kind <;> rw [kind] <;> rfl)]
    · rfl
  have leafMem : (leafBase acc (translate c (memOf cut) (accessOf acc aligned) va) cut).mem =
      cut.mem := by
    unfold leafBase
    split
    · unfold regsAt; split <;> rfl
    · rfl
  have regsBefore : beforeAbort.regs = s.regs := walked.1.trans (leafRegs.trans frame.1)
  have memBefore : beforeAbort.mem = applyUpdate c.ee s.mem alt.update := by
    rw [walked.2.1, leafMem, frame.2.1]
  obtain ⟨final, aborted, done⟩ :=
    entry ad.fault beforeAbort alt memberS ⟨kind, level, outcome⟩ shape access regsBefore memBefore
  exact ⟨ad, beforeAbort, translated, faulted, final, aborted,
    ⟨ad.fault, beforeAbort, alt, memberS, ⟨kind, level, outcome⟩, shape, access, regsBefore, memBefore,
      aborted⟩, done⟩

/-- Single aligned half-store with exact `StorePost` on `.ok` and concrete `DataAbortWitness` +
`terminal` on `.error`. -/
theorem storeHalf_with_mem {terminal : State → Prop} {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (scope : InScope s va acc c) (store : StoreAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (value : BitVec (n * 8)) (memory : MemPremises s)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56)
    (entry : DataAbortEntryMem terminal s c acc true va) :
    NormalOrTakenWith (fun final => DataAbortWitness s c acc true va final ∧ terminal final)
      (AArch64_MemSingle_set__1 va n acc true false value) s
      (fun _ t => StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee n
        (Sail.BitVec.castWidth value) t) := by
  have data : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc true) va data with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf s) (accessOf acc true) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome, ram alt (by
          rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    obtain ⟨v, t, actual, post⟩ := storeSingle_run true value scope store memory.lse2 memory.noMTE2
      width quantity chunks
    exact Or.inl ⟨v, t, actual, by simpa only [castWidth_eq_cast (Nat.mul_comm _ _)] using post⟩
  · exact Or.inr
      (memSingleSet_fault_taken_with_terminal
          (fun final => DataAbortWitness s c acc true va final ∧ terminal final)
          s va n acc true false value width quantity memory.lse2 memory.noMTE2
        (fun cut hfr => by
          obtain ⟨ad, u, htr, hflt, final, hab, hw, ht⟩ :=
            translateData_fault_taken_with_mem scope (.inl gpr) true faults entry cut hfr
          exact ⟨ad, u, htr, hflt, final, hab, hw, ht⟩))

/-- Single aligned half-load with exact `ReadPost` on `.ok` and concrete `DataAbortWitness` +
`terminal` on `.error`. -/
theorem readHalf_with_mem {terminal : State → Prop} {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} {n : Nat}
    (scope : InScope s va acc c) (data : DataLoadAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (memory : MemPremises s)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (backing : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ReadBacked n pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (entry : DataAbortEntryMem terminal s c acc true va) :
    NormalOrTakenWith (fun final => DataAbortWitness s c acc true va final ∧ terminal final)
      (AArch64_MemSingle_read va n acc true) s
      (fun v t => ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee n v t) := by
  have hdata : (accessOf acc true).fetch = false := by unfold accessOf; rw [gpr]; rfl
  rcases dataTranslation_cases c (memOf s) (accessOf acc true) va hdata with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunk : ∀ selected ∈ (translate c (memOf s) (accessOf acc true) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 ∧
          ∀ i < n, ((applyUpdate c.ee s.mem selected.update).get? (pa + i)).isSome := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      have covers := backing alt (by rw [singleton]; exact List.mem_singleton_self _)
        pa attrs ng gp outcome
      exact ⟨pa, attrs, ng, gp, outcome, covers.1, covers.2.1,
        fun i hi => Option.isSome_iff_exists.mpr (covers.2.2 i hi)⟩
    refine Or.inl ?_
    unfold AArch64_MemSingle_read
    exact runs_map ((readSingleChunk_run true false scope data memory width
      (fun bad => False.elim (Bool.false_ne_true bad)) quantity chunk (fun _ => rfl)).mono
      fun _ _ actual => ReadPost.cast actual)
  · obtain ⟨final, fault, terminalAt⟩ :=
      memSingleRead_fault_taken_with_terminal
        (fun final => DataAbortWitness s c acc true va final ∧ terminal final)
        s va n acc true false width quantity memory.lse2 memory.noMTE2
        (fun cut hfr => by
          obtain ⟨ad, u, htr, hflt, final, hab, hw, ht⟩ :=
            translateData_fault_taken_with_mem scope (.inl gpr) true faults entry cut hfr
          exact ⟨ad, u, htr, hflt, final, hab, hw, ht⟩)
    exact Or.inr ⟨final, by unfold AArch64_MemSingle_read; simp only [Functor.map, EStateM.map, fault], terminalAt⟩

/-! ## 2. Strengthened split-STP and split-LDP 3-way dichotomies -/

theorem set2_alignedPairCross_with_post {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc)
    (memory : MemPremises s) (gpr : acc.acctype = .AccessType_GPR) (v : BitVec (n * 8))
    (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (Stable FinalPost : State → Prop)
    (first : ∀ (low : BitVec (readHalf n * 8)) t, Frame s t →
      (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = v.extractLsb' (8 * j) 8) →
      NormalOrTakenWith terminal (AArch64_MemSingle_set__1 va (readHalf n) acc true false low) t
        (fun _ u => u.regs = s.regs ∧ Stable u))
    (second : ∀ (high : BitVec (readHalf n * 8)) t, t.regs = s.regs → Stable t →
      (∀ j < readHalf n, high.extractLsb' (8 * j) 8 = v.extractLsb' (8 * (readHalf n + j)) 8) →
      NormalOrTakenWith terminal
        (AArch64_MemSingle_set__1 (BitVec.addInt va (readHalf n)) (readHalf n) acc true false high)
        t (fun _ u => FinalPost u)) :
    NormalOrTakenWith terminal (Mem_set__2 va n acc true false v) s (fun _ u => FinalPost u) := by
  have modelAligned := readAlignment (va := va) (n := n) (pair := true) (aligned := true)
    (by omega) (fun _ => width) aligned
  change IsAligned__1 va (readHalf n : Int) = true at modelAligned
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
    rw [gpr]; rfl
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [store.be] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  unfold Mem_set__2
  dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves, modelAligned, Bool.not_true, ite_true,
             pure_bind]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame))) fun _ t frame => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
      (fun _ _ draw => draw))) fun _ u draw => ?_
  have checked := frame.trans draw
  rw [store.be]
  have endian := LdstKit.bigEndian_run u
    (by rw [checked.1]; exact scope.execEL0) (by rw [checked.1]; exact scope.aarch64)
    (by rw [checked.1]; exact scope.noA32) (by rw [checked.1]; exact scope.aa64el0)
  have littleAt : LdstKit.bigEnd u.regs = false := by rw [checked.1]; exact hbe
  rw [littleAt] at endian
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, LdstKit.BigEnd.bigEndState u, endian, rfl, rfl⟩ :
      Runs (BigEndian .AccessType_GPR) u (fun big t => big = false ∧ t = LdstKit.BigEnd.bigEndState
          u)))
    fun _ endianState endianPost => ?_
  obtain ⟨rfl, rfl⟩ := endianPost
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  let atStore := LdstKit.BigEnd.bigEndState u
  have total := checked.trans (frame_bigEndState u)
  have lseOn : HaveLSE2Ext () atStore = .ok true atStore := by
    rw [HaveLSE2Ext, feature_run, total.1, memory.lse2]
  have n16 : ((n : Int) ≤b 16) = true := by
    rcases width with rfl | rfl <;> rfl
  have quantityFalse :
      (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = false := by
    unfold inQuantity16 at crosses
    simpa using crosses
  have query :
      (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false : SailM Bool)
      atStore = .ok false atStore := by
    rw [bind_okS lseOn]
    simp only [ite_true]
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((n : Int) ≤b 16) _ atStore = .ok () atStore by
        rw [n16]; rfl)]
    rw [quantityFalse]
    rfl
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, atStore, query, rfl,
      rfl⟩ : Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false)
      atStore (fun quantity state => quantity = false ∧ state = atStore))) fun _ state tested => ?_
  obtain ⟨rfl, rfl⟩ := tested
  simp only [Bool.false_eq_true, ite_false, Bool.and_false, Bool.true_and, ite_true]
  have halfPositive : (readHalf n >b 0) = true := by rcases width with rfl | rfl <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := atStore)
    (P := fun _ t => t = atStore) halfPositive rfl)) fun _ state same => ?_
  subst state
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1650) (fun _ _ f => f))) fun label w f1 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ v1 f2 => ?_
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.occ 1651) (fun _ _ f => f))) fun label v2 f3 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.map _ (FrameOk.undefBV label _)) (fun _ _ f => f))) fun _ ready f4 => ?_
  have readyFrame := ((total.trans f1).trans f2).trans (f3.trans f4)
  have fullWidth : (((n : Int) *i 8) == (((readHalf n : Int) *i 8) +i ((readHalf n : Int) *i 8))) =
      true := by
    rcases width with rfl | rfl <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := ready)
    (P := fun _ t => t = ready) fullWidth rfl)) fun _ state same => ?_
  subst state
  have lrcpc : HaveLRCPC3Ext () ready = .ok (featureAt ready.regs .FEAT_LRCPC3) ready := by
    rw [HaveLRCPC3Ext, feature_run]
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.ofOk (P := fun b t => b = featureAt ready.regs .FEAT_LRCPC3 ∧ t = ready) lrcpc
     ⟨rfl, rfl⟩))
    fun _ before low => ?_
  obtain ⟨rfl, same⟩ := low
  subst before
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have halfWidth :
      (readHalf n == 1 || readHalf n == 2 || readHalf n == 4 || readHalf n == 8 || readHalf n == 16)
          = true := by
    rcases width with rfl | rfl <;> rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run (Runs.assert (s := ready)
    (P := fun _ t => t = ready) halfWidth rfl)) fun _ state same => ?_
  subst state
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (first _ ready readyFrame ?_) fun _ middle firstPost => ?_
  · intro j hj
    have ediv2 (x : Int) : x.ediv 2 = x / 2 := rfl
    rw [extractLsb'_castWidth _, extractLsb'_castWidth _, byte_extract]
    · congr 1
      simp (disch := omega) only [Int.toNatChecked_of_nonneg, ediv2]; omega
    all_goals simp (disch := omega) only [readHalf, Int.toNatChecked_of_nonneg, ediv2] at hj ⊢ <;>
      omega
  · refine second _ middle firstPost.1 firstPost.2 ?_
    intro j hj
    have ediv2 (x : Int) : x.ediv 2 = x / 2 := rfl
    rw [extractLsb'_castWidth _, extractLsb'_castWidth _, byte_extract]
    · congr 1
      simp (disch := omega) only [readHalf, Int.toNatChecked_of_nonneg, ediv2]; omega
    all_goals simp (disch := omega) only [readHalf, Int.toNatChecked_of_nonneg, ediv2] at hj ⊢ <;>
      omega

/-- **3-way split-STP dichotomy (D2711)**:
1. Full commit (`.ok () final`): both halves written with exact low/high byte equalities and
   exact `StorePost`s (`s → mid → final`).
2. Low-half fault (`.error (.User (.Error_ExceptionTaken ())) final`): concrete `DataAbortWitness`
   from `s` (0 data writes) plus `terminalLow final`.
3. High-half fault (`.error (.User (.Error_ExceptionTaken ())) final`): exact low-half `StorePost`
   at `mid` (with exact low bytes), then concrete `DataAbortWitness` from `mid` plus
   `terminalHigh low mid final`. -/
theorem memSet2_pairAlignedCross_retry
    {terminalLow : State → Prop}
    {terminalHigh : ∀ {n : Nat}, BitVec (8 * readHalf n) → State → State → Prop}
    {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (store : StoreAcc acc)
    (memory : MemPremises s) (gpr : acc.acctype = .AccessType_GPR) (value : BitVec (n * 8))
    (width : n = 8 ∨ n = 16) (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (firstRam : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (secondRam : ∀ (low : BitVec (8 * readHalf n)) t,
      StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56)
    (entryLow : DataAbortEntryMem terminalLow s c acc true va)
    (entryHigh : ∀ (low : BitVec (8 * readHalf n)) t,
      (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) →
      StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t →
      DataAbortEntryMem (terminalHigh (n := n) low t) t c acc true (BitVec.addInt va (readHalf n))) :
    (∃ final mid, ∃ (low high : BitVec (8 * readHalf n)),
      Mem_set__2 va n acc true false value s = .ok () final ∧
      (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) ∧
      (∀ j < readHalf n, high.extractLsb' (8 * j) 8 = value.extractLsb' (8 * (readHalf n + j)) 8) ∧
      StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low mid ∧
      StorePost mid (translate c (memOf mid) (accessOf acc true) (BitVec.addInt va (readHalf n)))
        c.ee (readHalf n) high final) ∨
    (∃ final, Mem_set__2 va n acc true false value s = .error (.User (.Error_ExceptionTaken ())) final ∧
      ((DataAbortWitness s c acc true va final ∧ terminalLow final) ∨
        ∃ (low : BitVec (8 * readHalf n)) (mid : State),
          (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) ∧
          StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low mid ∧
          DataAbortWitness mid c acc true (BitVec.addInt va (readHalf n)) final ∧
          terminalHigh (n := n) low mid final)) := by
  have halfWidth : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n = 16 := by
    rw [readHalf_eq]; omega
  have halfAligned : isAligned va (readHalf n) = true := by rwa [readHalf_eq]
  have firstQuantity := inQuantity16_of_aligned halfWidth halfAligned
  have secondQuantity := readSecond_quantity (va := va) width aligned
  have premises {t : State} (regs : t.regs = s.regs) : MemPremises t :=
    ⟨regs ▸ memory.lse2, regs ▸ memory.noMTE2,
      (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
  let term : State → Prop := fun final =>
    (DataAbortWitness s c acc true va final ∧ terminalLow final) ∨
      ∃ (low : BitVec (8 * readHalf n)) (mid : State),
        (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) ∧
        StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low mid ∧
        DataAbortWitness mid c acc true (BitVec.addInt va (readHalf n)) final ∧
        terminalHigh (n := n) low mid final
  let midProp : State → Prop := fun mid =>
    ∃ low : BitVec (8 * readHalf n),
      (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) ∧
      StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low mid
  let finProp : State → Prop := fun final =>
    ∃ mid, ∃ (low high : BitVec (8 * readHalf n)),
      (∀ j < readHalf n, low.extractLsb' (8 * j) 8 = value.extractLsb' (8 * j) 8) ∧
      (∀ j < readHalf n, high.extractLsb' (8 * j) 8 = value.extractLsb' (8 * (readHalf n + j)) 8) ∧
      StorePost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low mid ∧
      StorePost mid (translate c (memOf mid) (accessOf acc true) (BitVec.addInt va (readHalf n)))
        c.ee (readHalf n) high final
  have raw := set2_alignedPairCross_with_post (terminal := term) scope store memory gpr value width
    aligned crosses little midProp finProp ?_ ?_
  · rcases raw with ⟨u, final, hok, hfin⟩ | ⟨final, herr, hterm⟩
    · cases u
      obtain ⟨mid, low, high, hlo, hhi, hp1, hp2⟩ := hfin
      exact Or.inl ⟨final, mid, low, high, hok, hlo, hhi, hp1, hp2⟩
    · exact Or.inr ⟨final, herr, hterm⟩
  · intro low t frame hlow
    have here := inScope_same_regs_mem scope frame.1 frame.2.1
    have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
    have hEntryT : DataAbortEntryMem term t c acc true va := by
      intro fault before alt halt hfault hsh hacc hregs hmem
      have haltS : alt ∈ (translate c (memOf s) (accessOf acc true) va).alts := by
        simpa only [sameMem] using halt
      have hregsS : before.regs = s.regs := hregs.trans frame.1
      have hmemS : before.mem = applyUpdate c.ee s.mem alt.update := by rw [hmem, frame.2.1]
      obtain ⟨final, hab, htl⟩ := entryLow fault before alt haltS hfault hsh hacc hregsS hmemS
      exact ⟨final, hab, Or.inl ⟨⟨fault, before, alt, haltS, hfault, hsh, hacc, hregsS, hmemS, hab⟩, htl⟩⟩
    rcases storeHalf_with_mem here store gpr low (premises frame.1) halfWidth firstQuantity
      (by rw [sameMem]; exact firstRam) hEntryT with ⟨u, after, completed, post⟩ | ⟨final, herr, _, hterm⟩
    · rw [sameMem] at post
      have same : after.regs = t.regs := by
        obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post; exact regs
      have hlowCast : ∀ j < readHalf n,
          (Sail.BitVec.castWidth (m := 8 * readHalf n) low).extractLsb' (8 * j) 8 =
            value.extractLsb' (8 * j) 8 := by
        intro j hj
        rw [castWidth_eq_cast (Nat.mul_comm _ _), BitVec.extractLsb'_cast]
        exact hlow j hj
      exact Or.inl ⟨u, after, completed, same.trans frame.1,
        Sail.BitVec.castWidth low, hlowCast, StorePost.before frame post⟩
    · exact Or.inr ⟨final, herr, hterm⟩
  · intro high t regs ⟨low, hlow, post1⟩ hhigh
    obtain ⟨here, ram⟩ := secondRam low t post1
    have hEntryH : DataAbortEntryMem (terminalHigh (n := n) low t) t c acc true
        (BitVec.addInt va (readHalf n)) := entryHigh low t hlow post1
    rcases storeHalf_with_mem here store gpr high (premises regs) halfWidth secondQuantity ram
      hEntryH with ⟨u, after, completed, post2⟩ | ⟨final, herr, hw, hth⟩
    · have hhighCast : ∀ j < readHalf n,
          (Sail.BitVec.castWidth (m := 8 * readHalf n) high).extractLsb' (8 * j) 8 =
            value.extractLsb' (8 * (readHalf n + j)) 8 := by
        intro j hj
        rw [castWidth_eq_cast (Nat.mul_comm _ _), BitVec.extractLsb'_cast]
        exact hhigh j hj
      exact Or.inl ⟨u, after, completed, t, low, Sail.BitVec.castWidth high, hlow, hhighCast, post1, post2⟩
    · exact Or.inr ⟨final, herr, Or.inr ⟨low, t, hlow, post1, hw, hth⟩⟩

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem normalOrTakenWith_map' {α β : Type} {terminal : State → Prop} {m : SailM α}
    {s : State} {P : α → State → Prop} (f : α → β)
    (h : NormalOrTakenWith terminal m s P) :
    NormalOrTakenWith terminal (f <$> m) s (fun b t => ∃ a, f a = b ∧ P a t) := by
  rcases h with ⟨a, t, hrun, hp⟩ | ⟨t, herr, ht⟩
  · exact Or.inl ⟨f a, t, by simp only [Functor.map, EStateM.map, hrun], a, rfl, hp⟩
  · exact Or.inr ⟨t, by simp only [Functor.map, EStateM.map, herr], ht⟩

omit [IsaWitness.ModelIface.Step.StepFacts] in
private theorem readPost_after {s s' s'' : State} {r : Result} {ee : Bool} {n : Nat}
    {v : BitVec (n * 8)} (post : ReadPost s r ee n v s') (fr : Frame s' s'') :
    ReadPost s r ee n v s'' := by
  obtain ⟨alt, halt, pa, a, g, p, hok, hr, hm, hb, hc, hcy, ho, ht⟩ := post
  obtain ⟨frr, frm, -, frc, frcy, fro, frt⟩ := fr
  exact ⟨alt, halt, pa, a, g, p, hok, frr.trans hr, frm.trans hm, hb,
    frc.trans hc, frcy.trans hcy, fro.trans ho, frt.trans ht⟩

/-- Aligned crossing pair read carrying exact `low`/`high` returned halves, `Frame exit final`, and
value equality `value = Sail.BitVec.castWidth (high +++ low)` on `.ok`. -/
theorem read2_alignedPairCross_with_post {terminal : State → Prop} {s : State}
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (width : n = 8 ∨ n = 16)
    (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (gpr : acc.acctype = .AccessType_GPR) (little : runVal (BigEndian acc.acctype) s = some false)
    (Stable : BitVec (readHalf n * 8) → State → Prop)
    (FinalPost : BitVec (readHalf n * 8) → BitVec (readHalf n * 8) → State → Prop)
    (first : ∀ t, Frame s t → NormalOrTakenWith terminal (AArch64_MemSingle_read va (readHalf n)
                                                          acc true) t
      (fun low u => u.regs = s.regs ∧ Stable low u))
    (second : ∀ (low : BitVec (readHalf n * 8)) t, t.regs = s.regs → Stable low t →
      NormalOrTakenWith terminal
          (AArch64_MemSingle_read (BitVec.addInt va (readHalf n)) (readHalf n) acc true) t
        (fun high u => u.regs = s.regs ∧ FinalPost low high u)) :
    NormalOrTakenWith terminal (Mem_read__2 va n acc true false) s
      (fun value final => final.regs = s.regs ∧
        ∃ (low high : BitVec (readHalf n * 8)) (exit : State),
          value = Sail.BitVec.castWidth (high +++ low) ∧ Frame exit final ∧
          FinalPost low high exit) := by
  have modelAligned := readAlignment (va := va) (n := n) (pair := true) (aligned := true)
    (by omega) (fun _ => width) aligned
  change IsAligned__1 va (readHalf n : Int) = true at modelAligned
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
    rw [gpr]; rfl
  have hbe : LdstKit.bigEnd s.regs = false := by
    rw [data.be] at little
    unfold runVal at little
    rw [LdstKit.bigEndian_run s scope.execEL0 scope.aarch64 scope.noA32 scope.aa64el0] at little
    exact Option.some.inj little
  have quantityFalse :
      (Align_bits (BitVec.subInt (BitVec.addInt va (n : Int)) 1) 16 == Align_bits va 16) = false := by
    unfold inQuantity16 at crosses
    simpa using crosses
  unfold Mem_read__2
  dsimp only
  simp only [modelAligned, noHalves, Bool.false_eq_true, Bool.not_true, ite_false, ite_true,
             pure_bind]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
      (fun _ _ f => f))) fun _ t f1 => ?_
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1641)
      (fun label => FrameOk.map (Sail.BitVec.castWidth (m := n * 8))
        (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((n : Int) * 8))))) (fun _ _ f => f))) fun _
        u f2 => ?_
  have pref := f1.trans f2
  have lseOn : HaveLSE2Ext () u = .ok true u := by
    rw [HaveLSE2Ext, feature_run, pref.1, memory.lse2]
  have short : ((n : Int) ≤b 16) = true := by rcases width with rfl | rfl <;> rfl
  have tested :
      (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false : SailM Bool) u =
      .ok false u := by
    rw [bind_okS lseOn]
    simp only [ite_true]
    unfold AllInAlignedQuantity
    rw [bind_okS
      (show ArmFull.assert ((n : Int) ≤b 16) _ u = .ok () u by rw [short]; rfl)]
    rw [quantityFalse]
    rfl
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, u, tested, rfl,
      rfl⟩ : Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false)
      u (fun b next => b = false ∧ next = u))) fun _ next testedPost => ?_
  obtain ⟨rfl, same⟩ := testedPost
  subst next
  simp only [Bool.false_eq_true, ite_false, Bool.true_and, ite_true]
  try rw [bind_assoc]
  refine normalOrTakenWith_bind
      (normalOrTakenWith_of_run (Runs.assert (s := u) (P := fun _ t => t = u)
    (by rcases width with rfl | rfl <;> rfl) rfl)) fun _ before same => ?_
  subst before
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1644)
      (fun label => FrameOk.map _ (FrameOk.undefBV label _))) (fun _ _ f => f))) fun _ v f3 => ?_
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1645)
      (fun label => FrameOk.map _ (FrameOk.undefBV label _))) (fun _ _ f => f))) fun _ begin f4 => ?_
  have ready := pref.trans (f3.trans f4)
  have lrcpc : HaveLRCPC3Ext () begin = .ok (featureAt begin.regs .FEAT_LRCPC3) begin := by
    rw [HaveLRCPC3Ext, feature_run]
  have lowFirst :
      (do let _ ← HaveLRCPC3Ext (); pure false : SailM Bool) begin = .ok false begin := by
    rw [bind_okS lrcpc]
    rfl
  simp only [Bool.and_false]
  try rw [bind_assoc]
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, begin, lowFirst, rfl, rfl⟩ : Runs (do let _ ← HaveLRCPC3Ext (); pure false)
      begin (fun high t => high = false ∧ t = begin))) fun _ before low => ?_
  obtain ⟨rfl, same⟩ := low
  subst before
  simp only [Bool.false_eq_true, ite_false]
  refine normalOrTakenWith_bind
    (P := fun val after => after.regs = s.regs ∧
      ∃ (low high : BitVec (readHalf n * 8)),
        val = Sail.BitVec.castWidth (high +++ low) ∧ FinalPost low high after) ?_
    fun val after ⟨finalRegs, low, high, hval, hpost⟩ => ?_
  · refine normalOrTakenWith_bind
      (P := fun p after => after.regs = s.regs ∧
        ∃ (low high : BitVec (readHalf n * 8)),
          p.1 = Sail.BitVec.castWidth high ∧ p.2 = Sail.BitVec.castWidth low ∧
          FinalPost low high after) ?_
      fun p finish ⟨sameRegs, low, high, hp1, hp2, hpost⟩ => ?_
    · refine normalOrTakenWith_bind (normalOrTakenWith_map' _ (first begin ready)) fun low midway
        lowPost => ?_
      obtain ⟨lowRaw, hlowEq, midRegs, stable⟩ := lowPost
      refine normalOrTakenWith_bind (normalOrTakenWith_map' _ (second lowRaw midway midRegs stable))
        fun high finish highPost => ?_
      obtain ⟨highRaw, hhighEq, sameRegs, hpost⟩ := highPost
      exact Or.inl ⟨(high, low), finish, rfl, sameRegs, lowRaw, highRaw, hhighEq.symm, hlowEq.symm,
        hpost⟩
    · refine Or.inl ⟨_, finish, rfl, sameRegs, low, high, ?_, hpost⟩
      rw [hp1, hp2]
      rcases width with rfl | rfl <;> first | rfl | simp [Sail.BitVec.castWidth]
  rw [data.be]
  have bigEndian := LdstKit.bigEndian_run after
    (by rw [finalRegs]; exact scope.execEL0) (by rw [finalRegs]; exact scope.aarch64)
    (by rw [finalRegs]; exact scope.noA32) (by rw [finalRegs]; exact scope.aa64el0)
  have be : LdstKit.bigEnd after.regs = false := by rw [finalRegs]; exact hbe
  rw [be] at bigEndian
  refine normalOrTakenWith_bind (normalOrTakenWith_of_run
    (⟨false, LdstKit.BigEnd.bigEndState after, bigEndian, rfl, rfl⟩ : Runs (BigEndian
        .AccessType_GPR)
      after (fun big t => big = false ∧ t = LdstKit.BigEnd.bigEndState after))) fun big finish
          result => ?_
  obtain ⟨rfl, rfl⟩ := result
  simp only [Bool.false_eq_true, ite_false, Sail.BitVec.castWidth_eq]
  exact Or.inl ⟨val, LdstKit.BigEnd.bigEndState after, rfl,
    (frame_bigEndState after).1.trans finalRegs, low, high, after, hval,
    frame_bigEndState after, hpost⟩

/-- **3-way split-LDP dichotomy (D2711)**:
1. Full commit (`.ok value final`): `value = Sail.BitVec.castWidth (high +++ low)`, `final.regs = s.regs`,
   and exact `ReadPost`s `s → mid` (`low`) and `mid → final` (`high`) directly at the actual
   endpoint `final` (so `readPost_physFrame` applies directly to `final`).
2. Low-half fault (`.error (.User (.Error_ExceptionTaken ())) final`): concrete `DataAbortWitness`
   from `s` plus `terminalLow final`.
3. High-half fault (`.error (.User (.Error_ExceptionTaken ())) final`): low-half `ReadPost` at
   `mid` (`mid.regs = s.regs`, 0 user data writes), then concrete `DataAbortWitness` from `mid`
   plus `terminalHigh low mid final`. -/
theorem memRead2_pairAlignedCross_retry
    {terminalLow : State → Prop}
    {terminalHigh : ∀ {n : Nat}, BitVec (readHalf n * 8) → State → State → Prop}
    {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {c : Cfg}
    (scope : InScope s va acc c) (data : DataLoadAcc acc)
    (memory : MemPremises s) (width : n = 8 ∨ n = 16)
    (aligned : isAligned va (n / 2) = true) (crosses : ¬ inQuantity16 va n)
    (gpr : acc.acctype = .AccessType_GPR)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (firstBacking : ∀ alt ∈ (translate c (memOf s) (accessOf acc true) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56 ∧
          ReadBacked (readHalf n) pa {s with mem := applyUpdate c.ee s.mem alt.update})
    (secondBacking : ∀ (low : BitVec (readHalf n * 8)) t,
      ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t →
      InScope t (BitVec.addInt va (readHalf n)) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc true) (BitVec.addInt va (readHalf n))).alts,
          ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
            (∀ i < readHalf n, isMMIO (pa + i) = false) ∧ pa + readHalf n ≤ 2 ^ 56 ∧
              ReadBacked (readHalf n) pa {t with mem := applyUpdate c.ee t.mem alt.update})
    (entryLow : DataAbortEntryMem terminalLow s c acc true va)
    (entryHigh : ∀ (low : BitVec (readHalf n * 8)) t,
      ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low t →
      DataAbortEntryMem (terminalHigh (n := n) low t) t c acc true (BitVec.addInt va (readHalf n))) :
    (∃ value final mid, ∃ (low high : BitVec (readHalf n * 8)),
      Mem_read__2 va n acc true false s = .ok value final ∧
      final.regs = s.regs ∧
      value = Sail.BitVec.castWidth (high +++ low) ∧
      ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low mid ∧
      ReadPost mid (translate c (memOf mid) (accessOf acc true) (BitVec.addInt va (readHalf n)))
        c.ee (readHalf n) high final) ∨
    (∃ final, Mem_read__2 va n acc true false s = .error (.User (.Error_ExceptionTaken ())) final ∧
      ((DataAbortWitness s c acc true va final ∧ terminalLow final) ∨
        ∃ (low : BitVec (readHalf n * 8)) (mid : State),
          ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low mid ∧
          DataAbortWitness mid c acc true (BitVec.addInt va (readHalf n)) final ∧
          terminalHigh (n := n) low mid final)) := by
  have halfWidth : readHalf n = 1 ∨ readHalf n = 2 ∨ readHalf n = 4 ∨ readHalf n = 8 ∨ readHalf n = 16 := by
    rw [readHalf_eq]; omega
  have halfAligned : isAligned va (readHalf n) = true := by rwa [readHalf_eq]
  have firstQuantity := inQuantity16_of_aligned halfWidth halfAligned
  have secondQuantity := readSecond_quantity (va := va) width aligned
  have premises {t : State} (regs : t.regs = s.regs) : MemPremises t :=
    ⟨regs ▸ memory.lse2, regs ▸ memory.noMTE2,
      (runVal_regs (alignmentEnforced_det s scope.execEL0) regs).trans memory.noAlignCheck⟩
  let term : State → Prop := fun final =>
    (DataAbortWitness s c acc true va final ∧ terminalLow final) ∨
      ∃ (low : BitVec (readHalf n * 8)) (mid : State),
        ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low mid ∧
        DataAbortWitness mid c acc true (BitVec.addInt va (readHalf n)) final ∧
        terminalHigh (n := n) low mid final
  let midProp : BitVec (readHalf n * 8) → State → Prop := fun low mid =>
    ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low mid
  let finProp : BitVec (readHalf n * 8) → BitVec (readHalf n * 8) → State → Prop :=
    fun low high exit =>
      ∃ mid : State,
        ReadPost s (translate c (memOf s) (accessOf acc true) va) c.ee (readHalf n) low mid ∧
        ReadPost mid (translate c (memOf mid) (accessOf acc true) (BitVec.addInt va (readHalf n)))
          c.ee (readHalf n) high exit
  have raw := read2_alignedPairCross_with_post (terminal := term)
    scope data memory width aligned crosses gpr little midProp finProp ?_ ?_
  · rcases raw with ⟨val, final, hok, hregs, low, high, exit, hval, hfr, mid, hp1, hp2⟩ | ⟨final, herr, hterm⟩
    · exact Or.inl ⟨val, final, mid, low, high, hok, hregs, hval, hp1, readPost_after hp2 hfr⟩
    · exact Or.inr ⟨final, herr, hterm⟩
  · intro t frame
    have here := inScope_same_regs_mem scope frame.1 frame.2.1
    have sameMem : memOf t = memOf s := by unfold memOf; rw [frame.2.1]
    have hEntryT : DataAbortEntryMem term t c acc true va := by
      intro fault before alt halt hfault hsh hacc hregs hmem
      have haltS : alt ∈ (translate c (memOf s) (accessOf acc true) va).alts := by
        simpa only [sameMem] using halt
      have hregsS : before.regs = s.regs := hregs.trans frame.1
      have hmemS : before.mem = applyUpdate c.ee s.mem alt.update := by rw [hmem, frame.2.1]
      obtain ⟨final, hab, htl⟩ := entryLow fault before alt haltS hfault hsh hacc hregsS hmemS
      exact ⟨final, hab, Or.inl ⟨⟨fault, before, alt, haltS, hfault, hsh, hacc, hregsS, hmemS, hab⟩, htl⟩⟩
    rcases readHalf_with_mem here data gpr (premises frame.1) halfWidth firstQuantity
      (by rw [sameMem]; intro alt member pa attrs ng gp outcome
          obtain ⟨o, w, b⟩ := firstBacking alt member pa attrs ng gp outcome
          exact ⟨o, w, by unfold ReadBacked at b ⊢; simpa only [frame.2.1] using b⟩)
      hEntryT with ⟨val, u, completed, post⟩ | ⟨final, herr, _, hterm⟩
    · rw [sameMem] at post
      have same : u.regs = t.regs := by
        obtain ⟨_, _, _, _, _, _, _, regs, _⟩ := post; exact regs
      exact Or.inl ⟨val, u, completed, same.trans frame.1, ReadPost.before frame post⟩
    · exact Or.inr ⟨final, herr, hterm⟩
  · intro low t regs post1
    obtain ⟨here, back⟩ := secondBacking low t post1
    have hEntryH : DataAbortEntryMem (terminalHigh (n := n) low t) t c acc true
        (BitVec.addInt va (readHalf n)) := entryHigh low t post1
    rcases readHalf_with_mem here data gpr (premises regs) halfWidth secondQuantity back
      hEntryH with ⟨val, u, completed, post2⟩ | ⟨final, herr, hw, hth⟩
    · have same : u.regs = t.regs := by
        obtain ⟨_, _, _, _, _, _, _, r, _⟩ := post2; exact r
      exact Or.inl ⟨val, u, completed, same.trans regs, t, post1, post2⟩
    · exact Or.inr ⟨final, herr, Or.inr ⟨low, t, post1, hw, hth⟩⟩

end WithStepFacts

/-! ## 3. Physical-level `StorePost` and `ReadPost` frames (TBI / pre-translation / unmapped) -/

private theorem foldl_insert_outside (l : List (Nat × BitVec 8))
    (m : Std.ExtHashMap Nat (BitVec 8)) (q : Nat) (h : ∀ p ∈ l, p.1 ≠ q) :
    (l.foldl (fun a p => a.insert p.1 p.2) m).get? q = m.get? q := by
  induction l generalizing m with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    rw [ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    have hne : p.1 ≠ q := h p (List.mem_cons_self ..)
    simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, hne]

private theorem foldl_insert_mem (l : List (Nat × BitVec 8))
    (m : Std.ExtHashMap Nat (BitVec 8)) (p : Nat × BitVec 8)
    (hnd : (l.map Prod.fst).Nodup) (hm : p ∈ l) :
    (l.foldl (fun a x => a.insert x.1 x.2) m).get? p.1 = some p.2 := by
  induction l generalizing m with
  | nil => cases hm
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.1 hm with rfl | hm'
    · rw [foldl_insert_outside xs _ p.1 (fun y hy heq => hnd.1 (List.mem_map.2 ⟨y, hy, heq⟩))]
      simp [Std.ExtHashMap.get?_eq_getElem?]
    · exact ih _ hnd.2 hm'

private theorem applyUpdate_get?_outside (ee : Bool) (m : Std.ExtHashMap Nat (BitVec 8))
    (u : Option LeafUpdate) (q : Nat)
    (hout : ∀ lu, u = some lu → ¬ (lu.addr ≤ q ∧ q < lu.addr + 8)) :
    (applyUpdate ee m u).get? q = m.get? q := by
  cases u with
  | none => rfl
  | some lu =>
    unfold applyUpdate
    have hstep : ∀ (ks : List Nat) (acc : Std.ExtHashMap Nat (BitVec 8)),
        (∀ i ∈ ks, lu.addr + i ≠ q) →
        (ks.foldl (fun m i =>
          let sh := 8 * (if ee then 7 - i else i)
          m.insert (lu.addr + i) (BitVec.ofNat 8 (lu.new.toNat >>> sh))) acc).get? q =
          acc.get? q := by
      intro ks
      induction ks with
      | nil => intro _ _; rfl
      | cons k ks ih =>
        intro acc hne
        simp only [List.foldl_cons]
        rw [ih _ (fun i hi => hne i (List.mem_cons_of_mem _ hi))]
        have hneq : lu.addr + k ≠ q := hne k (List.mem_cons_self ..)
        simp [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, hneq]
    exact hstep (List.range 8) m fun i hi => by
      have hlt : i < 8 := List.mem_range.1 hi
      have hno := hout lu rfl
      omega

private theorem storeBytes_get?_outside {n : Nat} (m : Std.ExtHashMap Nat (BitVec 8))
    (pa : Nat) (v : BitVec (8 * n)) (q : Nat) (hout : ¬ (pa ≤ q ∧ q < pa + n)) :
    (storeBytes m pa v).get? q = m.get? q := by
  unfold storeBytes
  apply foldl_insert_outside
  intro p hp
  rw [List.mem_ofFn] at hp
  obtain ⟨i, rfl⟩ := hp
  have := i.isLt
  omega

private theorem storeBytes_get?_inside {n : Nat} (m : Std.ExtHashMap Nat (BitVec 8))
    (pa : Nat) (v : BitVec (8 * n)) (j : Nat) (hj : j < n) :
    (storeBytes m pa v).get? (pa + j) = some (v.extractLsb' (8 * j) 8) := by
  unfold storeBytes
  have hmap : (List.ofFn fun i : Fin n => (pa + i.val, v.extractLsb' (8 * i.val) 8)).map Prod.fst =
      (List.range n).map (fun i => pa + i) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  have nodup_map_inj : ∀ (l : List Nat) (f : Nat → Nat),
      (∀ a b, f a = f b → a = b) → l.Nodup → (l.map f).Nodup := by
    intro l f hinj hnd
    induction l with
    | nil => exact List.nodup_nil
    | cons a xs ih =>
      simp only [List.nodup_cons] at hnd
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, ih hnd.2⟩
      rw [List.mem_map] at hm
      obtain ⟨b, hb, hfab⟩ := hm
      exact hnd.1 (hinj b a hfab ▸ hb)
  have hnd : ((List.ofFn fun i : Fin n => (pa + i.val, v.extractLsb' (8 * i.val) 8)).map Prod.fst).Nodup := by
    rw [hmap]
    exact nodup_map_inj (List.range n) (fun i => pa + i) (fun a b hab => by omega) List.nodup_range
  have hm : (pa + j, v.extractLsb' (8 * j) 8) ∈
      List.ofFn fun i : Fin n => (pa + i.val, v.extractLsb' (8 * i.val) 8) := by
    rw [List.mem_ofFn]
    exact ⟨⟨j, hj⟩, rfl⟩
  exact foldl_insert_mem _ m (pa + j, v.extractLsb' (8 * j) 8) hnd hm

/-- **Physical-level `StorePost` frame**: for EVERY physical address `q` (including hidden,
unmapped, or TBI-aliased bytes — no `el0ReadByte?` readability assumption!), `StorePost` writes
exact `v` bytes at `[pa, pa + n)` and leaves every other byte outside any leaf update `alt.update`
strictly equal to `s.mem.get? q`. -/
theorem storePost_physFrame {s s' : State} {r : Result} {ee : Bool} {n : Nat} {v : BitVec (8 * n)}
    (post : StorePost s r ee n v s') :
    ∃ alt ∈ r.alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ s'.regs = s.regs ∧
      (∀ j < n, s'.mem.get? (pa + j) = some (v.extractLsb' (8 * j) 8)) ∧
      (∀ q : Nat, ¬ (pa ≤ q ∧ q < pa + n) →
        (∀ lu, alt.update = some lu → ¬ (lu.addr ≤ q ∧ q < lu.addr + 8)) →
        s'.mem.get? q = s.mem.get? q) := by
  obtain ⟨alt, halt, pa, a, g, p, hok, hregs, hmem, _⟩ := post
  refine ⟨alt, halt, pa, a, g, p, hok, hregs, ?_, ?_⟩
  · intro j hj
    rw [hmem]
    exact storeBytes_get?_inside _ pa v j hj
  · intro q hout hdesc
    rw [hmem, storeBytes_get?_outside _ pa v q hout, applyUpdate_get?_outside ee s.mem alt.update q hdesc]

/-- **Physical-level `ReadPost` frame**: for EVERY physical address `q` outside any leaf update
`alt.update`, `ReadPost` leaves `s'.mem.get? q = s.mem.get? q` and `s'.regs = s.regs`. -/
theorem readPost_physFrame {s s' : State} {r : Result} {ee : Bool} {n : Nat} {v : BitVec (n * 8)}
    (post : ReadPost s r ee n v s') :
    ∃ alt ∈ r.alts, ∃ pa a g p, alt.outcome = .ok pa a g p ∧ s'.regs = s.regs ∧
      (∀ q : Nat, (∀ lu, alt.update = some lu → ¬ (lu.addr ≤ q ∧ q < lu.addr + 8)) →
        s'.mem.get? q = s.mem.get? q) := by
  obtain ⟨alt, halt, pa, a, g, p, hok, hregs, hmem, _⟩ := post
  refine ⟨alt, halt, pa, a, g, p, hok, hregs, ?_⟩
  intro q hdesc
  rw [hmem, applyUpdate_get?_outside ee s.mem alt.update q hdesc]

/-- **Split-STP physical byte characterization**: composing low-half `StorePost` (`s → mid` at
`pa1`) and high-half `StorePost` (`mid → fin` at `pa2`) with disjoint lanes and descriptor updates
gives exact physical bytes at `[pa1, pa1 + h)`, `[pa2, pa2 + h)`, and strict preservation
`fin.mem.get? q = s.mem.get? q` at EVERY other physical address `q` (including hidden, unmapped,
and TBI-aliased bytes). -/
theorem storePost_split_phys {s mid fin : State} {r1 r2 : Result} {ee : Bool} {h : Nat}
    {low high : BitVec (8 * h)}
    (p1 : StorePost s r1 ee h low mid) (p2 : StorePost mid r2 ee h high fin) :
    ∃ alt1 ∈ r1.alts, ∃ alt2 ∈ r2.alts,
      ∃ pa1 a1 g1 gp1 pa2 a2 g2 gp2,
        alt1.outcome = .ok pa1 a1 g1 gp1 ∧ alt2.outcome = .ok pa2 a2 g2 gp2 ∧
        mid.regs = s.regs ∧ fin.regs = s.regs ∧
        (∀ j < h, fin.mem.get? (pa2 + j) = some (high.extractLsb' (8 * j) 8)) ∧
        (∀ j < h, ¬ (pa2 ≤ pa1 + j ∧ pa1 + j < pa2 + h) →
          (∀ lu2, alt2.update = some lu2 → ¬ (lu2.addr ≤ pa1 + j ∧ pa1 + j < lu2.addr + 8)) →
          fin.mem.get? (pa1 + j) = some (low.extractLsb' (8 * j) 8)) ∧
        (∀ q : Nat, ¬ (pa1 ≤ q ∧ q < pa1 + h) → ¬ (pa2 ≤ q ∧ q < pa2 + h) →
          (∀ lu1, alt1.update = some lu1 → ¬ (lu1.addr ≤ q ∧ q < lu1.addr + 8)) →
          (∀ lu2, alt2.update = some lu2 → ¬ (lu2.addr ≤ q ∧ q < lu2.addr + 8)) →
          fin.mem.get? q = s.mem.get? q) := by
  obtain ⟨alt1, ha1, pa1, a1, g1, gp1, ho1, hr1, hin1, hout1⟩ := storePost_physFrame p1
  obtain ⟨alt2, ha2, pa2, a2, g2, gp2, ho2, hr2, hin2, hout2⟩ := storePost_physFrame p2
  refine ⟨alt1, ha1, alt2, ha2, pa1, a1, g1, gp1, pa2, a2, g2, gp2, ho1, ho2, hr1, hr2.trans hr1,
    hin2, ?_, ?_⟩
  · intro j hj hdis hdesc2
    rw [hout2 (pa1 + j) hdis hdesc2]
    exact hin1 j hj
  · intro q ho1q ho2q hd1 hd2
    rw [hout2 q ho2q hd2, hout1 q ho1q hd1]

/-- **VA-level migration-safe repeated-prefix absorption (D2711)** (consumes VA readback and
outside-lane equalities directly, with no `StorePost` or PA-frame premise in its signature;
deriving those VA facts from physical posts across migration remains separate):
If an uninterrupted split store (`s → fin`) and a migrated retry split store (`s' → fin'`) write
identical logical payloads `low` on `lowLane` and `high` on `highLane` (at possibly DIFFERENT
physical addresses after OS migration!) and preserve `readVA` outside `lowLane ∪ highLane`, and
`s'` agrees with `s` on `readVA` for every VA outside `lowLane` (so `s'` may carry any pending
low-half prefix from 1 or more earlier high-fault retries), then `readVA fin' q = readVA fin q`
for EVERY virtual address `q`. -/
theorem splitStore_prefixAbsorb_va {h : Nat} {low high : BitVec (8 * h)}
    {readVA : State → BitVec 64 → Option (BitVec 8)}
    {lowLane highLane : BitVec 64 → Option (Fin h)}
    {s fin s' fin' : State}
    (hpre : ∀ q, lowLane q = none → readVA s' q = readVA s q)
    (hfin_hi : ∀ q j, highLane q = some j → readVA fin q = some (high.extractLsb' (8 * j.val) 8))
    (hfin'_hi : ∀ q j, highLane q = some j → readVA fin' q = some (high.extractLsb' (8 * j.val) 8))
    (hfin_lo : ∀ q j, highLane q = none → lowLane q = some j →
      readVA fin q = some (low.extractLsb' (8 * j.val) 8))
    (hfin'_lo : ∀ q j, highLane q = none → lowLane q = some j →
      readVA fin' q = some (low.extractLsb' (8 * j.val) 8))
    (hfin_out : ∀ q, highLane q = none → lowLane q = none → readVA fin q = readVA s q)
    (hfin'_out : ∀ q, highLane q = none → lowLane q = none → readVA fin' q = readVA s' q)
    (q : BitVec 64) :
    readVA fin' q = readVA fin q := by
  cases hhi : highLane q with
  | some j => rw [hfin'_hi q j hhi, hfin_hi q j hhi]
  | none =>
    cases hlo : lowLane q with
    | some j => rw [hfin'_lo q j hhi hlo, hfin_lo q j hhi hlo]
    | none => rw [hfin'_out q hhi hlo, hfin_out q hhi hlo, hpre q hlo]

end IsaWitness.Std.Translate.Proof
