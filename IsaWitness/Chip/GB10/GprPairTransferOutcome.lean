/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.GprPairLiveness
public import IsaWitness.Chip.GB10.GprMemoryOutcome
public import IsaWitness.Std.UserView.Decode.Memory.Internal.PairTerminal
import all IsaWitness.Chip.GB10.GprPairLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PlainMemoryOutcome
import all IsaWitness.Chip.GB10.ReleaseReadBacking
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairQuantity
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.LdstKit IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.Exception

namespace IsaWitness.Chip.GB10
set_option autoImplicit false

theorem pairRead_transferOutcome {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (scope : GprPairReadReleaseBacking s va n acc) (data : DataLoadAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (width : n = 8 ∨ n = 16)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    Register.SPESampleInFlight.get s.regs = false ∧ MemoryTransferOutcome (Mem_read__2 va n acc true false) s CycleEpilogueReady := by
  obtain ⟨c, path, memory, little, whole, halves, bytes⟩ := scope
  have entry (t : State) (regs : t.regs = s.regs) :=
    gb10_dataAbortEntry_ready (acc := acc) (by rw [gpr]; rfl) (cycleExecReady_sameRegs regs phase)
      (regs.symm ▸ encoding) (regs.symm ▸ matched)
  refine ⟨path.noSPE, ?_⟩
  by_cases qty : inQuantity16 va n
  · exact memRead2_pair_quantity_normal_or_fault_with_terminal path data gpr unordered memory width qty little
      (fun alt member pa attrs ng gp outcome =>
        releaseRead_backedConditions (by omega) (whole qty alt member pa attrs ng gp outcome)) (entry s rfl)
  · cases aligned : isAligned va (n / 2)
    · obtain ⟨lanes, backing⟩ := bytes qty aligned
      have modelAlign : IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = false :=
        (pairAlign width).trans aligned
      refine memRead2_dataByteCross_normal_or_fault_regs_with_terminal path lanes (by rw [gpr]; rfl) data memory unordered (by omega)
        true modelAlign qty ?_ (fun _ _ t regs _ => entry t regs)
      intro i hi branch t regs stable alt member pa attrs ng gp outcome
      exact releaseRead_backedConditions (by decide) (backing i hi branch t regs stable alt member pa attrs ng gp outcome)
    · have positive : 0 < readHalf n := by rw [readHalf_eq]; omega
      obtain ⟨secondScope, first, second⟩ := halves qty aligned
      refine memRead2_pairAlignedCross_normal_or_fault_with_terminal path data memory width aligned qty gpr little
        (fun alt member pa attrs ng gp outcome => releaseRead_backedConditions positive (first alt member pa attrs ng gp outcome))
        ?_ entry
      intro value t post
      obtain ⟨regs, reads, present⟩ := readPost_scopeFrame gpr post
      exact ⟨inScope_transport secondScope regs (reads _ _) present,
        fun alt member pa attrs ng gp outcome =>
          releaseRead_backedConditions positive (second value t post alt member pa attrs ng gp outcome)⟩

theorem pairStore_transferOutcome {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    (scope : GprPairStoreReleaseScope s va n acc) (store : StoreAcc acc) (gpr : acc.acctype = .AccessType_GPR)
    (value : BitVec (n * 8)) (width : n = 8 ∨ n = 16)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    Register.SPESampleInFlight.get s.regs = false ∧ MemoryTransferOutcome (Mem_set__2 va n acc true false value) s CycleEpilogueReady := by
  obtain ⟨c, path, memory, little, whole, halves, bytes⟩ := scope
  have entry (t : State) (regs : t.regs = s.regs) :=
    gb10_dataAbortEntry_ready (acc := acc) (by rw [gpr]; rfl) (cycleExecReady_sameRegs regs phase)
      (regs.symm ▸ encoding) (regs.symm ▸ matched)
  refine ⟨path.noSPE, ?_⟩
  have result :
      (∃ t, Mem_set__2 va n acc true false value s = .ok () t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_set__2 va n acc true false value s = .error (.User (.Error_ExceptionTaken ())) t ∧
        CycleEpilogueReady t := by
    by_cases qty : inQuantity16 va n
    · exact memSet2_pair_quantity_normal_or_fault_with_terminal path store gpr memory value width qty little
        (fun alt member pa attrs ng gp outcome =>
          ordinaryRamSpan (by omega) (whole qty alt member pa attrs ng gp outcome)) (entry s rfl)
    · cases aligned : isAligned va (n / 2)
      · obtain ⟨lanes, backing⟩ := bytes qty aligned
        have modelAlign : IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = false :=
          (pairAlign width).trans aligned
        refine memSet2_dataByteCross_normal_or_fault_regs_with_terminal path lanes store memory (by rw [gpr]; rfl) value (by omega)
          true modelAlign qty little ?_ entry
        intro i hi branch t regs stable alt member pa attrs ng gp outcome
        obtain ⟨ram, away⟩ := backing i hi branch t regs stable alt member pa attrs ng gp outcome
        obtain ⟨ordinary, bound⟩ := ordinaryRamSpan (pa := pa) (n := 1) (by decide)
          (fun k hk => by
            have zero : k = 0 := by omega
            simpa only [zero, Nat.add_zero] using ram)
        exact ⟨by simpa only [Nat.add_zero] using ordinary 0 (by decide), bound, away⟩
      · have positive : 0 < readHalf n := by rw [readHalf_eq]; omega
        obtain ⟨secondScope, first, second⟩ := halves qty aligned
        refine memSet2_pairAlignedCross_normal_or_fault_with_terminal path store memory gpr value width aligned qty little
          (fun alt member pa attrs ng gp outcome => ordinaryRamSpan positive (first alt member pa attrs ng gp outcome).1)
          ?_ entry
        intro low t post
        obtain ⟨regs, reads, present⟩ := storePost_scopeFrame gpr true low post _ _
          (fun alt member pa attrs ng gp outcome => (first alt member pa attrs ng gp outcome).2)
        exact ⟨inScope_transport secondScope regs reads present,
          fun alt member pa attrs ng gp outcome =>
            ordinaryRamSpan positive (second low t post alt member pa attrs ng gp outcome)⟩
  rcases result with ⟨t, written, regs⟩ | taken
  · exact .inl ⟨(), t, written, regs⟩
  · exact .inr taken


end IsaWitness.Chip.GB10
end
