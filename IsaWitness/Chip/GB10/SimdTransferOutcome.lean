/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
public import IsaWitness.Chip.GB10.SimdFpMemoryLiveness
import all IsaWitness.Chip.GB10.SimdFpMemoryLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
public import IsaWitness.Chip.GB10.FpEntryLiveness
public import IsaWitness.Chip.GB10.ReleaseReadBacking

import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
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

theorem simdRead_normal_or_fault_regs_with_terminal {terminal : State → Prop} {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (size : VectorTransferSize) (backing : SimdReadReleaseBacking s va size.bytes acc)
    (simd : acc.acctype = .AccessType_ASIMD) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    (∃ value final, Mem_read va size.bytes acc s = .ok value final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_read va size.bytes acc s = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
  generalize widthEq : size.bytes = n at backing ⊢
  have width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := widthEq ▸ simd_width size
  obtain ⟨c, scope, memory, little, whole, halves, bytes⟩ := backing
  have wrap : ((∃ v t, Mem_read__2 va n acc false false s = .ok v t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_read__2 va n acc false false s = .error (.User (.Error_ExceptionTaken ())) t ∧ terminal t) →
      (∃ v t, Mem_read va n acc s = .ok v t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) t ∧ terminal t := by
    have sizeOK : (n == 1 || n == 2 || n == 4 || n == 8 || n == 16) = true := by
      rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
    unfold Mem_read
    rintro (⟨value, t, completed, regs⟩ | ⟨t, fault, endReady⟩)
    · refine Or.inl ⟨value, t, ?_, regs⟩
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind,
        Functor.map, EStateM.map, completed, Sail.BitVec.castWidth_eq]
    · refine Or.inr ⟨t, ?_, endReady⟩
      simp only [sizeOK, ArmFull.assert, PreSail.assert, ite_true, pure_bind, Functor.map, EStateM.map, fault]
  by_cases split : n = 16 ∧ va.toNat % 8 = 0
  · obtain ⟨rfl, aligned⟩ := split
    obtain ⟨first, second⟩ := halves ⟨rfl, aligned⟩
    apply wrap
    refine memRead2_simdHalves_normal_or_fault_regs_with_terminal scope data memory false aligned simd little unordered ?_ ?_ entry
    · intro alt member pa a g p outcome
      exact releaseRead_backedConditions (by decide) (first alt member pa a g p outcome)
    · intro low t post
      obtain ⟨current, backed⟩ := second low t post
      exact ⟨current, fun alt member pa a g p outcome =>
        releaseRead_backedConditions (by decide) (backed alt member pa a g p outcome)⟩
  · have noHalves := simd_noHalves (acc := acc) split
    by_cases qty : inQuantity16 va n
    · exact memRead_quantity_data_normal_or_fault_regs_with_terminal scope noHalves width data unordered qty memory little
        (fun alt member pa a g p outcome =>
          releaseRead_backedConditions (by omega) (whole split qty alt member pa a g p outcome)) (entry s rfl)
    · obtain ⟨lanes, backed⟩ := bytes split qty
      obtain ⟨nonByte, misaligned⟩ := simd_byteCross width qty
      apply wrap
      refine memRead2_dataByteCross_normal_or_fault_regs_with_terminal scope lanes noHalves data memory unordered nonByte
        false misaligned qty ?_ (fun _ _ t regs _ => entry t regs)
      intro i hi aligned t regs stable alt member pa a g p outcome
      exact releaseRead_backedConditions (by decide) (backed i hi aligned t regs stable alt member pa a g p outcome)


theorem simdStore_normal_or_fault_regs_with_terminal {terminal : State → Prop} {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (size : VectorTransferSize) (value : BitVec (size.bytes * 8))
    (backing : SimdStoreReleaseScope s va size.bytes acc)
    (simd : acc.acctype = .AccessType_ASIMD) (store : StoreAcc acc)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith terminal t acc) :
    (∃ final, Mem_set va size.bytes acc value s = .ok () final ∧ final.regs = s.regs) ∨
      ∃ final, Mem_set va size.bytes acc value s = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
  generalize widthEq : size.bytes = n at value backing ⊢
  have width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16 := widthEq ▸ simd_width size
  obtain ⟨c, scope, memory, little, whole, halves, bytes⟩ := backing
  unfold Mem_set
  simp only [Sail.BitVec.castWidth_eq]
  by_cases split : n = 16 ∧ va.toNat % 8 = 0
  · obtain ⟨rfl, aligned⟩ := split
    obtain ⟨first, second⟩ := halves ⟨rfl, aligned⟩
    refine memSet2_simdHalves_normal_or_fault_regs_with_terminal scope store memory false aligned simd little value ?_ ?_ entry
    · intro alt member pa a g p outcome
      exact ordinaryRamSpan (by decide) (first alt member pa a g p outcome)
    · intro low t post
      obtain ⟨current, mapped⟩ := second low t post
      exact ⟨current, fun alt member pa a g p outcome =>
        ordinaryRamSpan (by decide) (mapped alt member pa a g p outcome)⟩
  · have noHalves := simd_noHalves (acc := acc) split
    by_cases qty : inQuantity16 va n
    · exact memSet2_quantity_data_normal_or_fault_regs_with_terminal scope store memory noHalves value width qty little
        (fun alt member pa a g p outcome =>
          ordinaryRamSpan (by omega) (whole split qty alt member pa a g p outcome)) (entry s rfl)
    · obtain ⟨lanes, backed⟩ := bytes split qty
      obtain ⟨nonByte, misaligned⟩ := simd_byteCross width qty
      refine memSet2_dataByteCross_normal_or_fault_regs_with_terminal scope lanes store memory noHalves value nonByte
        false misaligned qty little ?_ entry
      intro i hi aligned t regs stable alt member pa a g p outcome
      obtain ⟨mapped, noAlias⟩ := backed i hi aligned t regs stable alt member pa a g p outcome
      obtain ⟨ordinary, bound⟩ := ordinaryRamSpan (n := 1) (by decide) (fun j hj => by
        have zero : j = 0 := by omega
        simpa only [zero, Nat.add_zero] using mapped)
      exact ⟨by simpa only [Nat.add_zero] using ordinary 0 (by decide), bound, noAlias⟩


end IsaWitness.Chip.GB10
end
