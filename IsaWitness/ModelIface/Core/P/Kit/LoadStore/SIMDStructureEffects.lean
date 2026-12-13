/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDStructureEffects.Defs
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDStructureEffects.Defs
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDStructure
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPReads
public import IsaWitness.ModelIface.Core.P.Kit.LoadStore.SIMDFPEffects

@[expose] public noncomputable section

/-! Read and behavioral footprints of all ordered element actions in a SIMD structure transfer. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.ScalarFP (ProgramEffects)
set_option autoImplicit false

namespace IsaWitness.Std.LdstKit

theorem structureTransfers_property (P : Prog → Prop) (sz : StructureSize) (shape : StructureShape)
    (load : Bool) (base : BitVec 64) (acc : AccessDescriptor) (rt : Fin 32) (offset : BitVec 64)
    (k : BitVec 64 → Prog)
    (element : ∀ e a next, (∀ v, P (next v)) → P (elementProg sz load base acc e a next))
    (finish : ∀ v, P (k v)) : P (structureTransfers sz shape load base acc rt offset k) := by
  unfold structureTransfers
  apply RangeTransfer.program_property P _ _ _ _ _ finish
  intro r a rest stop
  unfold structureElements
  apply RangeTransfer.program_property P _ _ _ _ _ stop
  intro e b inner more
  unfold structureRegisters
  apply RangeTransfer.program_property P _ _ _ _
  · intro i cursor next cont
    exact element e cursor next cont
  · intro cursor
    exact more cursor.1

theorem structure_reads (sz : StructureSize) (shape : StructureShape) (load : Bool) (rn : BitVec 5)
    (rt : Fin 32) :
    (structureProg sz shape load rn rt).Reads vectorMemoryReads := by
  apply checkAdvSimd_reads vector_access
  apply BtiStep.bumps_reads
  apply vector_descriptor_reads
  intro acc
  apply vectorBase_reads
  intro base
  apply structureTransfers_property (fun p => p.Reads vectorMemoryReads)
  · intro e a next tail
    cases load
    · exact .peek (readVectorState a.2 sz.bits) fun _ =>
        .call (by intros; rfl) fun _ => tail _
    · exact .peek (readVectorState a.2 sz.bits) fun current =>
        .call (by intros; rfl) fun v =>
          Prog.thenProg_reads (vectorWrite_reads a.2 (structureElemPut sz e current v)) (tail _)
  · exact fun _ => speSIMDFPTail_reads

theorem vectorMemoryAdvSimd_effects (load : Bool) {ws : List Loc} {p : Prog} (tail : ProgramEffects
    ws (structureCalls load) (structureChoices load) p) :
    ProgramEffects ws (structureCalls load) (structureChoices load) (checkAdvSimd p) := by
  have fp : CallKind.fpAccessTrap ∈ structureCalls load := by cases load <;> decide
  have site1 : 721 ∈ structureChoices load := by cases load <;> decide
  have site2 : 137 ∈ structureChoices load := by cases load <;> decide
  have site3 : 6 ∈ structureChoices load := by cases load <;> decide
  have trap (el : BitVec 2) : ProgramEffects ws (structureCalls load) (structureChoices load)
      (enterStreamingTrap el) :=
    .choose site1 (fun _ => .choose site2 (fun _ => .choose site3 (fun _ =>
      .call (fun _ => List.mem_cons_self) (fun _ => .done))))
  have blocked : ProgramEffects ws (structureCalls load) (structureChoices load) streamingTrap := by
    unfold streamingTrap
    apply ProgramEffects.askEL2
    intro enabled
    cases enabled
    · exact trap EL1
    · exact .test (trap EL2) (trap EL1)
  unfold checkAdvSimd checkStreaming
  apply ProgramEffects.checkFpen fp
  apply ProgramEffects.test _ tail
  apply ProgramEffects.askFullA64
  intro enabled
  cases enabled
  · exact blocked
  · exact tail

theorem structure_effects (sz : StructureSize) (shape : StructureShape) (load : Bool) (rn : BitVec
    5) (rt : Fin 32) :
    StructureEffects load (structureProg sz shape load rn rt) := by
  have descriptor : 769 ∈ structureChoices load := by cases load <;> decide
  have alignment : CallKind.spAlignmentFault ∈ structureCalls load := by cases load <;> decide
  apply vectorMemoryAdvSimd_effects
  apply ProgramEffects.bumps
  unfold accASIMDProg
  apply ProgramEffects.choose descriptor
  intro seed
  have body (acc : AccessDescriptor) : StructureEffects load (baseProg rn fun base =>
      structureTransfers sz shape load base acc rt 0#64 fun _ => speSIMDFPTail) := by
    apply vectorBase_effects alignment
    intro base
    apply structureTransfers_property (StructureEffects load)
    · intro e a next tail
      cases load
      · exact .peek fun _ => .call (fun _ => (by decide : CallKind.write ∈ structureCalls false))
          (fun _ => tail _)
      · refine .peek (fun current =>
          .call (fun _ => (by decide : CallKind.read ∈ structureCalls true))
          (fun v => ?_))
        have z : Loc.z a.2 ∈ vectorWrites true := by simp [vectorWrites]
        have write : StructureEffects true (SimdReg.writeV a.2 fun _ =>
            structureElemPut sz e current v) :=
          SimdReg.writeV_effects _ _ z (by decide)
        exact ⟨Prog.thenProg_writes write.writes (tail _).writes,
          Prog.thenProg_calls write.calls (tail _).calls, Prog.thenProg_choiceSites write.choices
              (tail _).choices⟩
    · intro _
      exact .test (.setRegs (fun _ h => List.mem_append_left _ h) .done) .done
  have peek := ProgramEffects.peek (read := accASIMD0 (structureOp load) false (rn.toNat != 31)
      seed) body
  exact ⟨.skip peek.writes, .skip peek.calls, .skip peek.choices⟩


end IsaWitness.Std.LdstKit
