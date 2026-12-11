/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
public import IsaWitness.Chip.GB10.FpEntryLiveness
public import IsaWitness.Chip.GB10.ReleaseReadBacking

import IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import IsaWitness.Std.Model.Regime
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
import all IsaWitness.Std.Kit.Memory.Internal.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Kit.Closure.UserOnly
open IsaWitness.Std.Exception IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.SimdFpUnsigned

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

private theorem simdDataAbortEntry {s : State} {acc : AccessDescriptor}
    (simd : acc.acctype = .AccessType_ASIMD) (user : Debug.UserCtx s)
    (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    ∀ t, t.regs = s.regs → DataAbortEntry t acc := by
  intro t regs va fault before shape access beforeRegs
  have same := beforeRegs.trans regs
  exact dataAbort_taken_of_matches va fault before (userCtx_congr user same) shape
    (by rw [access, simd]; rfl) (same.symm ▸ halted) (by unfold CatchQuiet at *; rwa [same])
    (same.symm ▸ encoding) (same.symm ▸ matched)

private theorem simd_width (size : VectorTransferSize) :
    size.bytes = 1 ∨ size.bytes = 2 ∨ size.bytes = 4 ∨ size.bytes = 8 ∨ size.bytes = 16 := by
  cases size <;> decide

private theorem simd_noHalves {n : Nat} {acc : AccessDescriptor} {va : BitVec 64}
    (miss : ¬ (n = 16 ∧ va.toNat % 8 = 0)) :
    (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
  have t : IsAligned__1 va 8 = isAligned va 8 := by
    cases h : isAligned va 8
    · exact isAligned1_false va 8 (by decide) h
    · exact isAligned1_of va 8 (by decide) (by simpa [isAligned] using h)
  rw [t, isAligned]
  apply Bool.and_eq_false_imp.mpr
  intro selected
  cases width : n == 16
  · rw [width, Bool.and_false] at selected
    cases selected
  · exact beq_eq_false_iff_ne.mpr (fun aligned => miss ⟨beq_iff_eq.mp width, aligned⟩)

private theorem simd_byteCross {n : Nat} {va : BitVec 64}
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16)
    (crosses : ¬ inQuantity16 va n) :
    (n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) ∧ IsAligned__1 va (n : Int) = false := by
  have size : n ≠ 1 := by
    rintro rfl
    exact crosses (inQuantity16_of (by omega) (by omega))
  have aligned : isAligned va n = false := by
    cases test : isAligned va n
    · rfl
    · exact False.elim (crosses (inQuantity16_of_aligned width test))
  exact ⟨width.resolve_left size, isAligned1_false va n width aligned⟩

/-- GB10 backing for the actual scalar SIMD/FP load chunks after translation. -/
def SimdReadReleaseBacking (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Prop :=
  ∃ c : Cfg, InScope s va acc c ∧ MemPremises s ∧ runVal (BigEndian acc.acctype) s = some false ∧
    (¬ (n = 16 ∧ va.toNat % 8 = 0) → inQuantity16 va n →
      ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          ReleaseRamReadBacking gb10 {s with mem := applyUpdate c.ee s.mem alt.update} n pa) ∧
    (n = 16 ∧ va.toNat % 8 = 0 →
      (∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va 16)) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          ReleaseRamReadBacking gb10 {s with mem := applyUpdate c.ee s.mem alt.update} 8 pa) ∧
      (∀ low t, ReadPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va 16)) va) c.ee 8 low t →
        InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va 16)) (BitVec.addInt va 8)).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p →
            ReleaseRamReadBacking gb10 {t with mem := applyUpdate c.ee t.mem alt.update} 8 pa)) ∧
    (¬ (n = 16 ∧ va.toNat % 8 = 0) → ¬ inQuantity16 va n →
      (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = s.regs →
        CrossingReadMemory s c acc va n t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p →
            ReleaseRamReadBacking gb10 {t with mem := applyUpdate c.ee t.mem alt.update} 1 pa))

theorem simdRead_normal_or_fault_regs {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (size : VectorTransferSize) (backing : SimdReadReleaseBacking s va size.bytes acc)
    (simd : acc.acctype = .AccessType_ASIMD) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ value final, Mem_read va size.bytes acc s = .ok value final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_read va size.bytes acc s = .error (.User (.Error_ExceptionTaken ())) final := by
  generalize widthEq : size.bytes = n at backing ⊢
  have width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := widthEq ▸ simd_width size
  obtain ⟨c, scope, memory, little, whole, halves, bytes⟩ := backing
  have wrap : ((∃ v t, Mem_read__2 va n acc false false s = .ok v t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_read__2 va n acc false false s = .error (.User (.Error_ExceptionTaken ())) t) →
      (∃ v t, Mem_read va n acc s = .ok v t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) t := by
    have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
      rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
    unfold Mem_read
    rintro (⟨value, t, completed, regs⟩ | ⟨t, fault⟩)
    · refine Or.inl ⟨value, t, ?_, regs⟩
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
    · refine Or.inr ⟨t, ?_⟩
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind, Functor.map, EStateM.map, fault]
  by_cases split : n = 16 ∧ va.toNat % 8 = 0
  · obtain ⟨rfl, aligned⟩ := split
    obtain ⟨first, second⟩ := halves ⟨rfl, aligned⟩
    apply wrap
    refine memRead2_simdHalves_normal_or_fault_regs scope data memory false aligned simd little unordered ?_ ?_ entry
    · intro alt member pa a g p outcome
      exact releaseRead_backedConditions (by decide) (first alt member pa a g p outcome)
    · intro low t post
      obtain ⟨current, backed⟩ := second low t post
      exact ⟨current, fun alt member pa a g p outcome =>
        releaseRead_backedConditions (by decide) (backed alt member pa a g p outcome)⟩
  · have noHalves := simd_noHalves (acc := acc) split
    by_cases qty : inQuantity16 va n
    · exact memRead_quantity_data_normal_or_fault_regs scope noHalves width data unordered qty memory little
        (fun alt member pa a g p outcome =>
          releaseRead_backedConditions (by omega) (whole split qty alt member pa a g p outcome)) (entry s rfl)
    · obtain ⟨lanes, backed⟩ := bytes split qty
      obtain ⟨nonByte, misaligned⟩ := simd_byteCross width qty
      apply wrap
      refine memRead2_dataByteCross_normal_or_fault_regs scope lanes noHalves data memory unordered nonByte
        false misaligned qty ?_ (fun _ _ t regs _ => entry t regs)
      intro i hi aligned t regs stable alt member pa a g p outcome
      exact releaseRead_backedConditions (by decide) (backed i hi aligned t regs stable alt member pa a g p outcome)

theorem simdRead_normal_or_fault {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (size : VectorTransferSize) (backing : SimdReadReleaseBacking s va size.bytes acc)
    (simd : acc.acctype = .AccessType_ASIMD) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ value final, Mem_read va size.bytes acc s = .ok value final) ∨
      ∃ final, Mem_read va size.bytes acc s = .error (.User (.Error_ExceptionTaken ())) final := by
  rcases simdRead_normal_or_fault_regs size backing simd data unordered entry with ⟨value, final, completed, _⟩ | fault
  · exact Or.inl ⟨value, final, completed⟩
  · exact Or.inr fault

/-- GB10 write scope for the actual scalar SIMD/FP chunks and their subsequent walks. -/
def SimdStoreReleaseScope (s : State) (va : BitVec 64) (n : Nat) (acc : AccessDescriptor) : Prop :=
  ∃ c : Cfg, InScope s va acc c ∧ MemPremises s ∧ runVal (BigEndian acc.acctype) s = some false ∧
    (¬ (n = 16 ∧ va.toNat % 8 = 0) → inQuantity16 va n →
      ∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va n)) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < n, InRam gb10 (pa + i)) ∧
    (n = 16 ∧ va.toNat % 8 = 0 →
      (∀ alt ∈ (translate c (memOf s) (accessOf acc (IsAligned__1 va 16)) va).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 8, InRam gb10 (pa + i)) ∧
      (∀ low t, PairPost s (translate c (memOf s) (accessOf acc (IsAligned__1 va 16)) va) c.ee 8 low t →
        InScope t (BitVec.addInt va 8) acc c ∧
        ∀ alt ∈ (translate c (memOf t) (accessOf acc (IsAligned__1 va 16)) (BitVec.addInt va 8)).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p → ∀ i < 8, InRam gb10 (pa + i))) ∧
    (¬ (n = 16 ∧ va.toNat % 8 = 0) → ¬ inQuantity16 va n →
      (∀ i < n, InScope s (va + BitVec.ofNat 64 i) acc c) ∧
      (∀ i < n, ∀ aligned (t : State), t.regs = s.regs →
        CrossingReadMemory s c acc va n t.mem →
        ∀ alt ∈ (translate c (memOf t) (accessOf acc aligned) (va + BitVec.ofNat 64 i)).alts,
          ∀ pa a g p, alt.outcome = .ok pa a g p → InRam gb10 pa ∧
            ∀ j < n, ∀ a ∈ (translate c (memOf s) (accessOf acc true) (va + BitVec.ofNat 64 j)).reads,
              ∀ k < 8, pa ≠ a + k))

theorem simdStore_normal_or_fault_regs {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (size : VectorTransferSize) (value : BitVec (size.bytes * 8))
    (backing : SimdStoreReleaseScope s va size.bytes acc)
    (simd : acc.acctype = .AccessType_ASIMD) (store : StoreAcc acc)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ final, Mem_set va size.bytes acc value s = .ok () final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_set va size.bytes acc value s = .error (.User (.Error_ExceptionTaken ())) final := by
  generalize widthEq : size.bytes = n at value backing ⊢
  have width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := widthEq ▸ simd_width size
  obtain ⟨c, scope, memory, little, whole, halves, bytes⟩ := backing
  unfold Mem_set
  simp only [Sail.BitVec.castWidth_eq]
  by_cases split : n = 16 ∧ va.toNat % 8 = 0
  · obtain ⟨rfl, aligned⟩ := split
    obtain ⟨first, second⟩ := halves ⟨rfl, aligned⟩
    refine memSet2_simdHalves_normal_or_fault_regs scope store memory false aligned simd little value ?_ ?_ entry
    · intro alt member pa a g p outcome
      exact ordinaryRamSpan (by decide) (first alt member pa a g p outcome)
    · intro low t post
      obtain ⟨current, mapped⟩ := second low t post
      exact ⟨current, fun alt member pa a g p outcome =>
        ordinaryRamSpan (by decide) (mapped alt member pa a g p outcome)⟩
  · have noHalves := simd_noHalves (acc := acc) split
    by_cases qty : inQuantity16 va n
    · exact memSet2_quantity_data_normal_or_fault_regs scope store memory noHalves value width qty little
        (fun alt member pa a g p outcome =>
          ordinaryRamSpan (by omega) (whole split qty alt member pa a g p outcome)) (entry s rfl)
    · obtain ⟨lanes, backed⟩ := bytes split qty
      obtain ⟨nonByte, misaligned⟩ := simd_byteCross width qty
      refine memSet2_dataByteCross_normal_or_fault_regs scope lanes store memory noHalves value nonByte
        false misaligned qty little ?_ entry
      intro i hi aligned t regs stable alt member pa a g p outcome
      obtain ⟨mapped, noAlias⟩ := backed i hi aligned t regs stable alt member pa a g p outcome
      obtain ⟨ordinary, bound⟩ := ordinaryRamSpan (n := 1) (by decide) (fun j hj => by
        have zero : j = 0 := by omega
        simpa only [zero, Nat.add_zero] using mapped)
      exact ⟨by simpa only [Nat.add_zero] using ordinary 0 (by decide), bound, noAlias⟩

theorem simdStore_normal_or_fault {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (size : VectorTransferSize) (value : BitVec (size.bytes * 8))
    (backing : SimdStoreReleaseScope s va size.bytes acc)
    (simd : acc.acctype = .AccessType_ASIMD) (store : StoreAcc acc)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ final, Mem_set va size.bytes acc value s = .ok () final) ∨
      ∃ final, Mem_set va size.bytes acc value s = .error (.User (.Error_ExceptionTaken ())) final := by
  rcases simdStore_normal_or_fault_regs size value backing simd store entry with ⟨final, completed, _⟩ | fault
  · exact Or.inl ⟨final, completed⟩
  · exact Or.inr fault


private theorem simdFp_prefix_regs {form : Form} {s t : State} (ready : UserReady form s)
    (enabled : AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t) :
    t.regs = (loadDecodeState form [] s).regs := by
  have cfg : ReadyBtiStep.ExecutionConfig (loadDecodeState form [] s).regs :=
    ReadyBtiStep.preparedConfig ready _ _
  exact checkFPEnabled_regs _ _ cfg.el0 cfg.noAArch32Above cfg.aa64el0 enabled

private theorem simdFp_stack_at {form : Form} (s : State) (rn : BitVec 5)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    ∀ t, AArch64_CheckFPEnabled () (loadDecodeState form [] s) = .ok () t →
      LoadStackEntry rn (simdMemoryBaseState 4460 4461 t) := by
  intro t enabled _ _
  let checked := spCheckState (simdMemoryBaseState 4460 4461 t)
  have regs : checked.regs = (loadDecodeState form [] s).regs := by
    simp only [checked, spCheckState, skipState_regs, IsaWitness.Std.Regime.bump_regs,
      simdMemoryBaseState_regs]
    exact simdFp_prefix_regs ready enabled
  obtain ⟨user, halted, quiet, _, profile⟩ := decodedLoadEntryInputs [] s checked regs ready off encoding matched
  exact spAlignmentFault_taken_of_matches checked user halted quiet profile

private theorem simdLoad_descriptor (rn : BitVec 5) (t : State) :
    let acc := simdMemoryAccess 4460 4461 .MemOp_LOAD (rn.toNat != 31) t
    acc.acctype = .AccessType_ASIMD ∧ DataLoadAcc acc ∧ (acc.acqsc || acc.acqpc || acc.relsc) = false := by
  exact ⟨rfl, ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem simdStore_descriptor (rn : BitVec 5) (t : State) :
    let acc := simdMemoryAccess 4460 4461 .MemOp_STORE (rn.toNat != 31) t
    acc.acctype = .AccessType_ASIMD ∧ StoreAcc acc := by
  refine ⟨rfl, ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The GB10 unsigned-immediate SIMD/FP load uses its actual FP, SP, BTI and data-abort edges. -/
theorem gb10_ldrVectorU_noME {real : Type} [SailReal real] (x : Ldr.Fields) (s : State)
    (ready : UserReady Ldr.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Ldr.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      SimdReadReleaseBacking before (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_LOAD (x.rn.toNat != 31) t)) :
    NoME (__DecodeExecute (real := real) .__A64 (Ldr.encode x)) s := by
  refine ldrVectorU_noME x s ready off (gb10_fpAccessEdge_atPrefix [] s ready off encoding matched)
    (gb10_takenBtiEdge_of_matches [] s ready off encoding matched)
    (simdFp_stack_at s x.rn ready off encoding matched) ?_
  intro size t address before selected enabled base
  obtain ⟨simd, data, unordered⟩ := simdLoad_descriptor x.rn t
  have regs := (base.regs.trans (simdMemoryBaseState_regs 4460 4461 t)).trans (simdFp_prefix_regs ready enabled)
  obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
  exact simdRead_normal_or_fault size (backing size t address before selected enabled base) simd data unordered
    (simdDataAbortEntry simd user halted quiet enc profile)

/-- The GB10 unsigned-immediate SIMD/FP store uses its actual FP, SP, BTI and data-abort edges. -/
theorem gb10_strVectorU_noME {real : Type} [SailReal real] (x : Str.Fields) (s : State)
    (ready : UserReady Str.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : ∀ size t address before, transferSize x.high x.size = some size →
      AArch64_CheckFPEnabled () (loadDecodeState Str.form [] s) = .ok () t →
      SimdMemoryAddress x.rn (simdMemoryBaseState 4460 4461 t) address before →
      SimdStoreReleaseScope before (address + offset size x.imm) size.bytes
        (simdMemoryAccess 4460 4461 .MemOp_STORE (x.rn.toNat != 31) t)) :
    NoME (__DecodeExecute (real := real) .__A64 (Str.encode x)) s := by
  refine strVectorU_noME x s ready off (gb10_fpAccessEdge_atPrefix [] s ready off encoding matched)
    (gb10_takenBtiEdge_of_matches [] s ready off encoding matched)
    (simdFp_stack_at s x.rn ready off encoding matched) ?_
  intro size t address before selected enabled base
  obtain ⟨simd, store⟩ := simdStore_descriptor x.rn t
  have regs := (base.regs.trans (simdMemoryBaseState_regs 4460 4461 t)).trans (simdFp_prefix_regs ready enabled)
  obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs [] s before regs ready off encoding matched
  exact simdStore_normal_or_fault size _ (backing size t address before selected enabled base) simd store
    (simdDataAbortEntry simd user halted quiet enc profile)

end IsaWitness.Chip.GB10

end
