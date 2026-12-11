/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.LoadStore.SIMDFPOrdered.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFPOrdered.Defs
public import IsaWitness.Std.Kit.LoadStore.SIMDStructureEffects
public import IsaWitness.Std.Kit.Memory.Internal.AccDescASIMDAcqRel

public section

/-! SIMD/FP ordered loads and stores keep Sail's acquire-PC and release-SC descriptor flags. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.MemStep IsaWitness.Std.SimdAccess IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

private theorem orderedVector_exact (size : VectorTransferSize) (load : Bool) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) :
    execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered size.bits (structureOp load)
      rn.toNat offset false rt.val (rn.toNat != 31) false = orderedVectorModel size load rn rt offset := by
  cases load <;> cases size <;>
    simp (config := {decide := true}) only [execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered,
      orderedVectorModel, vectorMemoryBaseModel, vectorBaseModel, structureOp, loadVectorModel,
      createAccDescASIMDAcqRel_eq, VectorTransferSize.bits, VectorTransferSize.bytes,
      VectorTransferSize.scale, Nat.reducePow, Nat.reduceMul, map_eq_pure_bind, bind_assoc, pure_bind, bind_pure,
      Sail.BitVec.castWidth_eq, beq_iff_eq, ArmFull.assert, PreSail.assert, Bool.true_eq, Bool.false_eq_true,
      Bool.not_false, ↓reduceIte] <;> rfl

theorem orderedVector_run (size : VectorTransferSize) (load : Bool) (rn : BitVec 5) (rt : Fin 32) (offset : BitVec 64)
    (s : State) (ready : MemReady s) :
    execute_aarch64_instrs_memory_single_simdfp_immediate_signed_offset_ordered size.bits (structureOp load)
      rn.toNat offset false rt.val (rn.toNat != 31) false s = (orderedVectorProg size load rn rt offset).run s := by
  rw [orderedVector_exact, orderedVectorProg, ← checkAdvSimd_run _ s ready.el0 ready.noAArch32Above ready.aa64el0]
  unfold orderedVectorModel CheckFPAdvSIMDEnabled64
  cases enabled : AArch64_CheckFPAdvSIMDEnabled () s with
  | error err t => simp only [Bind.bind, EStateM.bind, enabled]
  | ok done t =>
    cases done
    have kept := checkAdvSimd_regs s t ready.el0 ready.noAArch32Above ready.aa64el0 enabled
    have rtReady : MemReady t := by
      constructor <;> rw [kept]
      · exact ready.el0
      · exact ready.nRW
      · exact ready.noAArch32Above
      · exact ready.aa64el0
      · exact ready.securityEncoding
      · exact ready.implementationParameters
    simp only [Bind.bind, EStateM.bind, enabled]
    apply vectorMemoryBase_run size _ _ _ _ _ _ _ _ t rtReady
    intro acc base u same
    cases load with
    | false => exact storeVector_run size rt _ acc u
    | true =>
      apply loadVector_runWith
      intro v out h
      have cfg : ReadyBtiStep.ExecutionConfig u.regs := by
        rw [same, kept]
        exact ⟨ready.el0, ready.nRW, ready.aa64el0, ready.noAArch32Above, ready.implementationParameters⟩
      exact read_ok_execConfig (.mem (.read (base + offset) size.bytes acc)) (Or.inl rfl) u v out h cfg

theorem orderedVector_reads (size : VectorTransferSize) (load : Bool) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) : (orderedVectorProg size load rn rt offset).Reads vectorMemoryReads := by
  refine checkAdvSimd_reads vector_access (.bump (.bump (vector_descriptor_reads _ _ _ _ ?_)))
  intro acc
  apply vectorBase_reads
  intro base
  cases load
  · exact storeVector_reads size rt (base + offset) (markASIMDAcqRel (structureOp false) acc)
  · exact loadVector_reads size rt (base + offset) (markASIMDAcqRel (structureOp true) acc)

theorem orderedVector_effects (size : VectorTransferSize) (load : Bool) (rn : BitVec 5) (rt : Fin 32)
    (offset : BitVec 64) : StructureEffects load (orderedVectorProg size load rn rt offset) := by
  have sp : CallKind.spAlignmentFault ∈ structureCalls load := by cases load <;> decide
  have draw : 769 ∈ structureChoices load := by cases load <;> decide
  unfold orderedVectorProg vectorMemoryBaseProg accASIMDProg
  refine vectorMemoryAdvSimd_effects load (.bump (.bump (.choose draw (fun seed => ?_))))
  have tail (acc : AccessDescriptor) : StructureEffects load (baseProg rn fun base =>
      if load then loadVector size rt (base + offset) (markASIMDAcqRel (structureOp load) acc)
      else storeVector size rt (base + offset) (markASIMDAcqRel (structureOp load) acc)) := by
    apply vectorBase_effects sp
    intro base
    cases load
    · exact .peek (fun _ => .call (fun _ => (by decide : CallKind.write ∈ structureCalls false))
        (fun _ => .test (.setRegs (fun _ h => List.mem_append_left _ h) .done) .done))
    · have hrt : Loc.z rt ∈ vectorWrites true := by simp [vectorWrites]
      have spe : StructureEffects true speSIMDFPTail :=
        .test (.setRegs (fun _ h => List.mem_append_left _ h) .done) .done
      refine .call (fun _ => (by decide : CallKind.read ∈ structureCalls true)) fun v => ?_
      have write : StructureEffects true (SimdReg.writeV rt (fun _ => v)) :=
        SimdReg.writeV_effects _ _ hrt (by decide)
      exact ⟨Prog.thenProg_writes write.writes spe.writes, Prog.thenProg_calls write.calls spe.calls,
        Prog.thenProg_choiceSites write.choices spe.choices⟩
  have peek := ProgramEffects.peek (read := accASIMD0 (structureOp load) false (rn.toNat != 31) seed) tail
  exact ⟨.skip peek.writes, .skip peek.calls, .skip peek.choices⟩


end IsaWitness.Std.LdstKit
