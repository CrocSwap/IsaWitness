/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.QueryProjection
public import IsaWitness.Std.Cycle.Proof.WriteStraddle
public import IsaWitness.Std.Cycle.Proof.WriteOrderedCross
public import IsaWitness.Std.Cycle.Proof.WriteErrorCross
public import IsaWitness.Std.Cycle.Proof.S3PartTaken
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveTransferTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.PairTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdHalvesTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryStoreTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadCross
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StoreCross
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import IsaWitness.Std.Arch.Memory.Internal.StoreUnaligned
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem write_projection {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (hi : ExecInvP W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {v : BitVec (n * 8)}
    (pre : MemWritePremise u va n acc v) :
    RunOK2 (ExecInvP W sX) (fun t => projRegs t = projRegs sX)
      (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      (Mem_set va n acc v u) := by
  have hw := (execInv_iff.1 (execInvW_iff.1 hi.1).1).1
  have entry (d : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) :=
    abort_projection_terminal hw (acc := acc) (by rcases d with e | e <;> rw [e] <;> rfl)
  have strong := memWrite_runOK2_of_premise hW ha64 hB hi.1 pre
  have result :
      (∃ t, Mem_set va n acc v u = .ok () t ∧ t.regs = u.regs) ∨
      (∃ t, Mem_set va n acc v u = .error (.User (.Error_ExceptionTaken ())) t ∧
        CycleEpilogueReady t ∧ projRegs t = projRegs u) := by
    rcases pre with
      ⟨c, hSc, hSt, hM, hNH, hWth, hQ, hL, hRam, hT⟩ |
      ⟨c, hSc, hD, hNH, hEx, hAt, hRcw, hWr, hM, hWth, hOrd, hL, hLn, hWh, hBy⟩ |
      ⟨c, hSc, hG, hEx, hRcw, hWr, hM, hL, hWth, hBk⟩ |
      ⟨c, hSc, hScs, hSt, hM, hNH, hWth, hMis, hCr, hL, hRam⟩ |
      ⟨rfl, c, hSc, hSt, hM, hAl, hAs, hL, hF, hS⟩ |
      ⟨c, hSc, hFault, hTy, hNH, hEx, hAt, hRcw, hWr, hRd, hM, hWth, hL, hCr⟩
    · unfold Mem_set
      exact memSet2_quantity_data_normal_or_fault_regs_with_terminal hSc hSt hM hNH _ hWth hQ hL hRam
        (entry hSt.gpr u rfl)
    · exact orderedWriteWith hSc hD hNH hEx hAt hRcw hM v hWth hOrd hL hLn hWh hBy (entry hD)
    · exact exclusiveMemStore_normal_or_fault_with_terminal hSc hG hEx hRcw hM v hL hWth hBk (entry (.inl hG))
    · unfold Mem_set
      exact writeCrossWith hSc hScs hSt hM hNH _ hWth false hMis hCr hL hRam (entry hSt.gpr)
    · unfold Mem_set
      exact memSet2_simdHalves_normal_or_fault_regs_with_terminal hSc hSt hM false hAl hAs hL _ hF hS (entry hSt.gpr)
    · exact .inr (writeStraddleWith hSc hFault hTy hNH hEx hAt hRcw hM v hWth hWr hRd hL hCr (entry hTy))
  rcases result with ⟨t, ok, hr⟩ | ⟨t, bad, ep, proj⟩
  · rw [ok] at strong ⊢
    exact (runOK2_ok () t).2 ⟨strong, by rw [hr]; exact hi.2⟩
  · rw [bad]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
      by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP hi)⟩⟩

theorem writePair_projection {W : Footprint} (hW : WriteFpOK W) {sX u : State}
    (ha64 : sX.regs.PSTATE.nRW = 0#1) (hB : DataMemoryBacked sX) (hi : ExecInvP W sX u)
    {va : BitVec 64} {n : Nat} {acc : AccessDescriptor} {pair : Bool} {v : BitVec (n * 8)}
    (pre : MemWritePPremise u va n acc pair v) :
    RunOK2 (ExecInvP W sX) (fun t => projRegs t = projRegs sX)
      (fun t => t.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady t ∧ projRegs t = projRegs sX)
      (Mem_set__1 va n acc pair v u) := by
  have hw := (execInv_iff.1 (execInvW_iff.1 hi.1).1).1
  have entry (d : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_ASIMD) :=
    abort_projection_terminal hw (acc := acc) (by rcases d with e | e <;> rw [e] <;> rfl)
  have strong := memWriteP_runOK2_of_premise hW ha64 hB hi.1 pre
  have result :
      (∃ t, Mem_set__1 va n acc pair v u = .ok () t ∧ t.regs = u.regs) ∨
      (∃ t, Mem_set__1 va n acc pair v u = .error (.User (.Error_ExceptionTaken ())) t ∧
        CycleEpilogueReady t ∧ projRegs t = projRegs u) := by
    rcases pre with
      ⟨rfl, c, hSc, hSt, hM, hNH, hWth, hQ, hL, hRam, hT⟩ |
      ⟨rfl, c, hSc, hSt, hG, hM, hWth, hQ, hL, hRam, hT⟩ |
      ⟨rfl, c, hSc, hG, hEx, hRcw, hWr, hM, hL, hWth, hBk⟩ |
      ⟨rfl, c, hSc, hSt, hG, hM, hWth, hAl, hCr, hL, hF, hS⟩ |
      ⟨rfl, c, hSc, hScs, hSt, hM, hNH, hWth, hMis, hCr, hL, hRam⟩ |
      ⟨rfl, c, hSc, hFault, hSt, hM, hNH, hWth, hMis, hCr, hL⟩
    · unfold Mem_set__1
      exact memSet2_quantity_data_normal_or_fault_regs_with_terminal hSc hSt hM hNH _ hWth hQ hL hRam
        (entry hSt.gpr u rfl)
    · unfold Mem_set__1
      exact memSet2_pair_quantity_normal_or_fault_with_terminal hSc hSt hG hM _ hWth hQ hL hRam
        (entry hSt.gpr u rfl)
    · exact exclusiveMemStore_normal_or_fault_with_terminal hSc hG hEx hRcw hM v hL hWth hBk (entry (.inl hG))
    · unfold Mem_set__1
      exact memSet2_pairAlignedCross_normal_or_fault_with_terminal hSc hSt hM hG _ hWth hAl hCr hL hF hS (entry hSt.gpr)
    · unfold Mem_set__1
      exact writeCrossWith hSc hScs hSt hM hNH _ hWth _ hMis hCr hL hRam (entry hSt.gpr)
    · unfold Mem_set__1
      exact .inr (writeFirstFault hSc hFault hSt.gpr hNH hM _ hWth hCr hL true hMis
        (fun t frame => unalignedFaults_run hSc hSt hM frame.1) (entry hSt.gpr))
  rcases result with ⟨t, ok, hr⟩ | ⟨t, bad, ep, proj⟩
  · rw [ok] at strong ⊢
    exact (runOK2_ok () t).2 ⟨strong, by rw [hr]; exact hi.2⟩
  · rw [bad]
    exact (runOK2_user _ _).2 ⟨by unfold AllowedExc; simp [IsExceptionTaken],
      by simp only [IsExceptionTaken, ite_true]; exact fun _ => ⟨ep, proj.trans (projRegs_of_execInvP hi)⟩⟩

end
end IsaWitness.Std.Cycle.Proof
