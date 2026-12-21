/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Run
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal
import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.MemReadCross
public import IsaWitness.Release.Export.UserSplitFault

public import IsaWitness.Release.Export.UserSplitLeaves
public import IsaWitness.ModelIface.Step.Export.UserEightRead

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Mem.Store
namespace IsaWitness.Release.Instruction.Lanes.Split
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000
open Base
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate.Proof
open IsaWitness.Release.Instruction.Syndrome

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.UserEntryVlow.Facts]
  [IsaWitness.ModelIface.Arch.UserEntryFlags.Facts]
  [IsaWitness.ModelIface.Step.S3DataAbort.Facts]

theorem high_read {u : State} (r : u.regs = start.regs) (m : u.mem = initial.mem) :
    ∃ t, Mem_read 0x1000#64 8 simd u = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs start := by
  have sc : InScope u 0x1000#64 simd cHigh :=
    IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchTransport.Facts.inScope_same_regs_mem
      (hMF := inferInstance) cleared_scope r m
  have memory := IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.MemReadCross.memPremises_regs
    IsaWitness.ModelIface.Step.Leak.L3A.Mapped.memory rfl r
  have align : IsAligned__1 0x1000#64 (8 : Nat) = true := by decide +kernel
  have im : memOf u = memOf initial := by unfold memOf; rw [m]
  have terminal := abort_ready_terminal ready frame (acc := simd) rfl u r
  have tr := IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal.translateData_fault_taken_with_terminal (n := 8) sc (.inr rfl)
    (IsAligned__1 0x1000#64 (8 : Nat)) (by rw [align,im]; exact cleared_fault) terminal
  obtain ⟨t,err,done⟩ := IsaWitness.ModelIface.Step.Export.InstructionFacts.Decode.Memory.MemoryLoadTerminal.memRead2_data_quantity_fault_taken_with_terminal (n := 8)
    (va := 0x1000#64) (acc := simd) memory (by decide) rfl false (by
      intro st _
      simp only [Bool.false_eq_true, ↓reduceIte, align, Bool.not_true]
      exact IsaWitness.ModelIface.Arch.Export.InstructionFacts.Translate.Run.pure ⟨rfl, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩)
    (by unfold inQuantity16; decide +kernel) tr
  exact ⟨t,Leak.read_eight_error err,done⟩

end IsaWitness.Release.Instruction.Lanes.Split
