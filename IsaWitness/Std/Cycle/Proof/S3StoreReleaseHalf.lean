/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3StoreOrdered
import all IsaWitness.Std.Cycle.Proof.S3StoreOrdered
public import IsaWitness.Std.Cycle.Proof.S3StoreCall
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalves
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryCrossTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Arch.Memory.Internal.MemReadPair
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Mem.Store IsaWitness.Std.Regime

namespace IsaWitness.Std.Translate.Proof
set_option autoImplicit false

/-- One SIMD release half. The alignment flag belongs to the whole access.
Both an abort before writing and a completed half with PairPost are allowed. -/
public theorem releaseHalf {W : Footprint} (hW : Cycle.Proof.WriteFpOK W) {sX s : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (h : Cycle.Proof.ExecInvW W sX s) {va : BitVec 64} {acc : AccessDescriptor}
    {c : Cfg} (scope : InScope s va acc c) (rel : acc.relsc = true) (memory : MemPremises s)
    (simd : acc.acctype = .AccessType_ASIMD) (aligned : Bool) (value : BitVec 64)
    (quantity : inQuantity16 va 8)
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56) :
    (∃ v t, AArch64_MemSingle_set__1 va 8 acc aligned false value s = .ok v t ∧
      PairPost s (translate c (memOf s) (accessOf acc aligned) va) c.ee 8 value t) ∨
    ∃ t, AArch64_MemSingle_set__1 va 8 acc aligned false value s = .error (.User (.Error_ExceptionTaken ())) t ∧
      Cycle.Proof.ReadAbortDone W sX t := by
  have noFetch : (accessOf acc aligned).fetch = false := by unfold accessOf; rw [simd]; rfl
  have notIfetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [simd]; rfl
  have width : (8 : Nat) = 1 ∨ 8 = 2 ∨ 8 = 4 ∨ 8 = 8 ∨ 8 = 16 := by decide
  rcases dataTranslation_cases c (memOf s) (accessOf acc aligned) va noFetch with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have good : ∀ selected ∈ (translate c (memOf s) (accessOf acc aligned) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < 8, isMMIO (pa + i) = false) ∧ pa + 8 ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member
      subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    have ord : (acc.exclusive || acc.atomicop || acc.acqsc || acc.acqpc || acc.relsc) = true := by
      rw [rel]; exact Bool.or_true _
    rcases storeOrderedChunk_mem hW ha64 aligned value scope (.inr simd) memory width quantity good ord h with
      ⟨v, t, ok, selected, member, pa, a, ng, gp, ran, regs, mem, _, _, other⟩ | fault
    · exact .inl ⟨v, t, ok, selected, member, pa, a, ng, gp, ran, regs, mem, other⟩
    · exact .inr fault
  · exact Or.inr (memSingleSet_fault_taken_with_terminal (Cycle.Proof.ReadAbortDone W sX) s va 8 acc aligned false
      value width quantity memory.lse2 memory.noMTE2
      (translateData_fault_taken_mem scope (.inr simd) aligned faults
        (Cycle.Proof.readAbort_entry hW ha64 h aligned scope notIfetch)))

end IsaWitness.Std.Translate.Proof
