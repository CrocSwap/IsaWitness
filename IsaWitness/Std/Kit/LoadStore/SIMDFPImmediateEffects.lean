/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDFPImmediateEffects.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFPImmediateEffects.Defs
public import IsaWitness.Std.Kit.LoadStore.SIMDFPImmediate
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairReads
public import IsaWitness.Std.Kit.LoadStore.SIMDFPPairEffects

@[expose] public section

/-! Footprints for signed-immediate vector transfers and optional base writeback. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

theorem signedVector_reads (mode : VectorImmediateMode) (size : VectorTransferSize) (load : Bool)
    (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64) :
    (signedVectorProg mode size load rn rt offset).Reads vectorMemoryReads := by
  refine checkFpen_reads vector_access (.bump (.bump (vector_descriptor_reads _ _ _ _ ?_)))
  intro acc
  apply vectorBase_reads
  intro base
  have tail := vectorExit_reads mode.addressing rn (base + offset)
  cases load
  · exact .peek (readVectorState rt size.bits) (fun _ => .call (by intros; rfl) (fun _ => tail))
  · exact .call (by intros; rfl) (fun v => Prog.thenProg_reads (vectorWrite_reads rt v) tail)

theorem signedVector_effects (mode : VectorImmediateMode) (size : VectorTransferSize) (load : Bool)
    (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64) :
    ImmediateEffects mode load (signedVectorProg mode size load rn rt offset) := by
  have fp : CallKind.fpAccessTrap ∈ vectorCalls load := by cases load <;> decide
  have sp : CallKind.spAlignmentFault ∈ vectorCalls load := by cases load <;> decide
  have draw : 769 ∈ vectorChoices load := by cases load <;> decide
  unfold signedVectorProg vectorImmediatePrefix vectorMemoryBaseProg accASIMDProg
  refine ProgramEffects.checkFpen fp (.bump (.bump (.choose draw (fun seed => ?_))))
  have rest (acc : AccessDescriptor) : ImmediateEffects mode load (baseProg rn fun base =>
      let address := mode.addressing.accessAddress base offset
      let tail := vectorPairExit mode.addressing rn (base + offset)
      if load then loadVectorThen size rt address acc tail else storeVectorThen size rt address acc tail) := by
    apply vectorBase_effects sp
    intro base
    have tail : ImmediateEffects mode load (vectorPairExit mode.addressing rn (base + offset)) :=
      vectorExit_effects mode.addressing load rn (base + offset)
    cases load
    · exact .peek (fun _ => .call (fun _ => (by decide : CallKind.write ∈ vectorCalls false)) (fun _ => tail))
    · have z : Loc.z rt ∈ pairWrites mode.addressing true := List.mem_append_left _ (by simp [vectorWrites])
      have write (v : BitVec size.bits) : ImmediateEffects mode true (SimdReg.writeV rt (fun _ => v)) :=
        SimdReg.writeV_effects _ _ z (by decide)
      exact .call (fun _ => (by decide : CallKind.read ∈ vectorCalls true)) (fun v =>
        ⟨Prog.thenProg_writes (write v).writes tail.writes, Prog.thenProg_calls (write v).calls tail.calls,
          Prog.thenProg_choiceSites (write v).choices tail.choices⟩)
  have peek := ProgramEffects.peek
    (read := accASIMD0 (if load then .MemOp_LOAD else .MemOp_STORE) false (mode.tag rn) seed) rest
  exact ⟨.skip peek.writes, .skip peek.calls, .skip peek.choices⟩


end IsaWitness.Std.LdstKit
