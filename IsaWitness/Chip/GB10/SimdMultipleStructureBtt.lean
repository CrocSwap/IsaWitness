/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseMemoryExecuteBtt
public import IsaWitness.Chip.GB10.SimdStructureLiveness
import all IsaWitness.Chip.GB10.SimdStructureLiveness
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ScalarImmediateMemoryBtt
import all IsaWitness.Std.Forms.SimdStructure.Decode
import all IsaWitness.Std.Forms.SimdStructure.MultiplePostDecode
public import IsaWitness.Std.Forms.SimdStructure.Decode
public import IsaWitness.Std.Forms.SimdStructure.MultiplePostDecode
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdStructureNoME
public import IsaWitness.Chip.GB10.SimdFpMemoryLiveness

import IsaWitness.Std.Model.Regime
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdStructureNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdFpMemoryNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Chip.GB10.SimdFpMemoryLiveness
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Std.Kit.Memory.Internal.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc

public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdStructureBttCatalogue

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
namespace IsaWitness.Chip.GB10

open IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
open IsaWitness.Std.Exception IsaWitness.Std.Translate.Proof

open IsaWitness.Std.UserView.Btt IsaWitness.Std.Forms.SimdStructure
set_option maxHeartbeats 1400000
theorem gb10SimdMultipleStructureLanes {form : Form} (sites : List Nat) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (load : Bool) (rn : BitVec 5) (post : Option (BitVec 5)) (sz : StructureSize) (format : Option StructureShape)
    (backing : MultipleStructureRelease form sites s load rn post sz format) :
    ∀ shape t base before, format = some shape →
      AArch64_CheckFPAdvSIMDEnabled () (loadDecodeState form sites s) = .ok () t →
      SimdMemoryAddress rn (structureAccessBaseState [4362, 4363, 4364] t) base before →
      let acc := structureAccessDescriptor [4362, 4363, 4364] load (structureTag rn post) t
      let count := shape.repeats * (sz.elements * shape.registers)
      ∀ i < count, ∀ e rt state, StructureAccessReachable load sz base count acc before state →
        StructureLaneOutcome sz load (base + structureLaneOffset sz i) acc e rt state
          (StructureAccessReachable load sz base count acc before) := by
  intro shape t base before valid enabled selected
  let acc := structureAccessDescriptor [4362, 4363, 4364] load (structureTag rn post) t
  let count := shape.repeats * (sz.elements * shape.registers)
  have simd : acc.acctype = .AccessType_ASIMD := rfl
  have reader : load = true → DataLoadAcc acc ∧ (acc.acqsc || acc.acqpc || acc.relsc) = false := by
    rintro rfl
    exact ⟨⟨.inr rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
  have writer : load = false → StoreAcc acc := by
    rintro rfl
    exact ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have regs := (selected.regs.trans (structureAccessBaseState_regs _ t)).trans (structurePrefix_regs sites ready enabled)
  obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs sites s before regs ready off encoding matched
  exact structureLane_of_release (backing shape t base before valid enabled selected) simd reader writer
    user halted quiet enc profile

private theorem gb10_multipleStructure_btt {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit} {sites : List Nat}
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex sites) (x : F) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (load : Bool) (rn : BitVec 5) (post : Option (BitVec 5)) (sz : StructureSize) (format : Option StructureShape)
    (rt : Fin 32)
    (source : BttKeep (model x))
    (program : ∀ t, MemStep.MemReady t → model x t = (checkedMultipleStructureProgram load sz format rn post rt).run t)
    (backing : MultipleStructureRelease form sites s load rn post sz format) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have bti := gb10_takenBtiEdge_of_matches sites s ready step.off encoding matched
  refine btt_of_bti_source x s ready step (dispatch real x _ s (BtiStep.ready_see form s ready)) ?_ source bti
  dsimp only
  intro _
  suffices both : NoME (model x) (loadDecodeState form sites s) ∧ NoSee (model x (loadDecodeState form sites s)) from both.2
  let decoded := loadDecodeState form sites s
  refine outcomes_of_eq (program decoded (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))) ?_
  unfold checkedMultipleStructureProgram
  cases width : format with
  | none => exact undefinedProgram_noME decoded
  | some shape =>
    apply structureBase_noME _ load rn _ _ decoded (ReadyBtiStep.preparedConfig ready _ _)
      (gb10_advSimdAccessEdge_atPrefix sites s ready step.off encoding matched)
      (structureStack_at sites [4362, 4363, 4364] s rn ready step.off encoding matched)
    intro t base before enabled selected
    let acc := structureAccessDescriptor [4362, 4363, 4364] load (structureTag rn post) t
    let count := shape.repeats * (sz.elements * shape.registers)
    exact structureTransfers_noME sz shape load base acc rt (structureExitProg rn post base) before
      (StructureAccessReachable load sz base count acc before) (fun _ initial _ _ _ => initial)
      (gb10SimdMultipleStructureLanes sites s ready step.off encoding matched load rn post sz format backing
        shape t base before width enabled selected)
      (fun _ _ reached mem preserved => structureReachable_vector reached mem preserved)
      (fun addr state _ => structureExit_returns rn post base addr state)

open IsaWitness.Std.Forms.SimdStructure

open Ld1 in
theorem gb10_ld1Structure_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : MultipleStructureRelease form [7] s true x.rn none (memorySize x.q x.size) (operands x)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine gb10_multipleStructure_btt decode_eq x s ready step encoding matched true x.rn none
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ ?_ backing
  · unfold model
    first | unfold multipleModel | skip
    split
    · exact of_frame _ (fun _ => rfl)
    · first
      | rw [← frozenStructure_eq _ _ _ _ _ 0]
      | rw [← frozenStructurePost_eq]
      exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_vector_multiple_no_wb _ _ _ _ _ _ _ _ _ _ _ _
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, multipleProg, checkedMultipleStructureProgram, h] <;> rfl


open Ld2 in
theorem gb10_ld2Structure_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : MultipleStructureRelease form [7] s true x.rn none (memorySize x.q x.size) (operands x)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine gb10_multipleStructure_btt decode_eq x s ready step encoding matched true x.rn none
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ ?_ backing
  · unfold model
    first | unfold multipleModel | skip
    split
    · exact of_frame _ (fun _ => rfl)
    · first
      | rw [← frozenStructure_eq _ _ _ _ _ 0]
      | rw [← frozenStructurePost_eq]
      exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_vector_multiple_no_wb _ _ _ _ _ _ _ _ _ _ _ _
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, multipleProg, checkedMultipleStructureProgram, h] <;> rfl


open St1 in
theorem gb10_st1Structure_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : MultipleStructureRelease form [7] s false x.rn none (memorySize x.q x.size) (operands x)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine gb10_multipleStructure_btt decode_eq x s ready step encoding matched false x.rn none
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ ?_ backing
  · unfold model
    first | unfold multipleModel | skip
    split
    · exact of_frame _ (fun _ => rfl)
    · first
      | rw [← frozenStructure_eq _ _ _ _ _ 0]
      | rw [← frozenStructurePost_eq]
      exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_vector_multiple_no_wb _ _ _ _ _ _ _ _ _ _ _ _
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, multipleProg, checkedMultipleStructureProgram, h] <;> rfl


open Ld1MultiplePost in
theorem gb10_ld1StructurePost_btt {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : MultipleStructureRelease form [] s true x.rn (some x.rm) (memorySize x.q x.size) (operands x)) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine gb10_multipleStructure_btt decode_eq x s ready step encoding matched true x.rn (some x.rm)
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ ?_ backing
  · unfold model
    first | unfold multipleModel | skip
    split
    · exact of_frame _ (fun _ => rfl)
    · first
      | rw [← frozenStructure_eq _ _ _ _ _ 0]
      | rw [← frozenStructurePost_eq]
      exact BttAuto.ArmFull.Functions.execute_aarch64_instrs_memory_vector_multiple_no_wb _ _ _ _ _ _ _ _ _ _ _ _
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, checkedMultipleStructureProgram, h] <;> rfl

end IsaWitness.Chip.GB10

end
