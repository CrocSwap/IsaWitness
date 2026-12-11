/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SimdSingleOutcome
public import IsaWitness.Std.UserView.Decode.Memory.Internal.StructureBodyOutcome
import all IsaWitness.Std.UserView.Decode.Memory.Internal.StructureBodyOutcome
import all IsaWitness.Chip.GB10.SimdSingleOutcome
public import IsaWitness.Chip.GB10.SimdStructureSingleLiveness
import all IsaWitness.Chip.GB10.SimdStructureSingleLiveness
import all IsaWitness.Chip.GB10.SimdStructureLiveness
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdStructureNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdStructureSingleNoME
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureForms
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc
import all IsaWitness.Std.Kit.Memory.Internal.AccDescASIMD
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.SimdAccess
open IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000

open Forms.SimdStructure Regime IsaWitness.Std.Mem.Store Exception
private theorem structureFpPrefix_outcome (p : Prog) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (access : DecoderOutcome (AArch64_CheckFPAdvSIMDEnabled ()) s)
    (ordinary : ∀ t, AArch64_CheckFPAdvSIMDEnabled () s = .ok () t → CycleExecReady t → DecoderOutcome p.run t) :
    DecoderOutcome (checkAdvSimd p).run s := by
  have eq := checkAdvSimd_run p s cfg.el0 cfg.noAArch32Above cfg.aa64el0
  cases check : AArch64_CheckFPAdvSIMDEnabled () s with
  | error e t =>
    exact decoderOutcome_of_eq (by rw [← eq]; simp only [EStateM.bind, check]) access
  | ok v t =>
    cases v
    have phase := access.2.2
    rw [check] at phase
    exact decoderOutcome_of_eq (by rw [← eq]; simp only [EStateM.bind, check]) (ordinary t check (cycleOutcomeReady_ok_iff.mp phase))

private theorem structureBase_ready (sites : List Nat) (load : Bool) (rn : BitVec 5) (tag : Bool)
    (k : AccessDescriptor → BitVec 64 → Prog) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (phase : CycleExecReady s) (enc : ThisInstrA64 s.regs) (chip : MatchesChipFull gb10 s.regs)
    (payload : ∀ t addr before, AArch64_CheckFPAdvSIMDEnabled () s = .ok () t →
      SimdMemoryAddress rn (structureAccessBaseState sites t) addr before →
      CycleExecReady before → ThisInstrA64 before.regs → MatchesChipFull gb10 before.regs →
      MemoryBodyOutcome CycleExecReady ((k (structureAccessDescriptor sites load tag t) addr).run before)) :
    DecoderOutcome (structureBaseProg sites load rn tag k).run s := by
  unfold structureBaseProg
  apply structureFpPrefix_outcome _ s cfg (gb10_advSimdOutcome s cfg phase enc chip)
  intro t enabled valid
  have regs := checkAdvSimd_regs s t cfg.el0 cfg.noAArch32Above cfg.aa64el0 enabled
  have base := structureAccessBaseState_regs sites t
  apply MemoryBodyOutcome.checked
  simp only [BtiStep.run_bumps, accASIMDProg_run]
  apply baseProg_memoryOutcome rn _ (structureAccessBaseState sites t)
  · intro _ _
    exact gb10_stackFault_ready (Decode.cycleExecReady_sameRegs base valid) ((base.trans regs).symm ▸ chip)
  · intro addr before selected
    have same := selected.regs.trans base
    exact payload t addr before enabled selected (Decode.cycleExecReady_sameRegs same valid)
      ((same.trans regs).symm ▸ enc) ((same.trans regs).symm ▸ chip)

private theorem simdRead_atWidth_ready {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (size : VectorTransferSize) (n : Nat) (width : size.bytes = n)
    (backing : SimdReadReleaseBacking s va n acc)
    (simd : acc.acctype = .AccessType_ASIMD) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith CycleEpilogueReady t acc) :
    (∃ v t, Mem_read va n acc s = .ok v t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t := by
  subst n
  exact simdRead_normal_or_fault_regs_with_terminal size backing simd data unordered entry

private theorem simdStore_atWidth_ready {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (size : VectorTransferSize) (n : Nat) (width : size.bytes = n) (value : BitVec (n * 8))
    (backing : SimdStoreReleaseScope s va n acc) (simd : acc.acctype = .AccessType_ASIMD) (store : StoreAcc acc)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntryWith CycleEpilogueReady t acc) :
    (∃ t, Mem_set va n acc value s = .ok () t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_set va n acc value s = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t := by
  subst n
  exact simdStore_normal_or_fault_regs_with_terminal size value backing simd store entry

private theorem structureLane_ready {sz : StructureSize} {load : Bool} {base : BitVec 64} {count : Nat}
    {acc : AccessDescriptor} {s : State} (backing : StructureReleaseBacking load sz base count acc s)
    (simd : acc.acctype = .AccessType_ASIMD)
    (reader : load = true → DataLoadAcc acc ∧ (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (writer : load = false → StoreAcc acc)
    (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (i : Nat) (inside : i < count) (e : Nat) (rt : Fin 32) (t : State)
    (reached : StructureAccessReachable load sz base count acc s t ∧ CycleExecReady t) :
    StructureLaneReady sz load (base + structureLaneOffset sz i) acc e rt t
      (fun u => StructureAccessReachable load sz base count acc s u ∧ CycleExecReady u) := by
  obtain ⟨reached, live⟩ := reached
  have step := ((cycleExecReady_iff _).1 phase).1
  obtain ⟨_, _, _, enc, profile⟩ := structureEntryInputs (structureReachable_regs reached)
    step.user (haltedAt_of_off step.off) (catchQuiet_of_off s s step.off (same_refl' s)) encoding matched
  have entry (u : State) (same : u.regs = t.regs) := gb10_dataAbortEntry_ready (acc := acc)
    (by rw [simd]; rfl) (Decode.cycleExecReady_sameRegs same live) (same.symm ▸ enc) (same.symm ▸ profile)
  let size := structureTransferWidth sz.lane
  have width : size.bytes = sz.lane.bytes := structureTransferWidth_bytes _
  have path := backing i inside t reached
  cases load
  · let value := structureElemRead sz e (SimdReg.readV rt sz.bits t.regs)
    rcases simdStore_atWidth_ready size _ width value path simd (writer rfl) entry with ⟨u, written, same⟩ | fault
    · exact .inl ⟨u, written, (fun Valid initial rd wr vector =>
        wr i inside t value u (reached Valid initial rd wr vector) rfl written same), Decode.cycleExecReady_sameRegs same live⟩
    · exact .inr fault
  · rcases simdRead_atWidth_ready size _ width path simd (reader rfl).1 (reader rfl).2 entry with
      ⟨value, u, loaded, same⟩ | fault
    · exact .inl ⟨value, u, loaded, (fun Valid initial rd wr vector =>
        rd i inside t value u (reached Valid initial rd wr vector) rfl loaded same), Decode.cycleExecReady_sameRegs same live⟩
    · exact .inr fault

private theorem gb10_multipleStructure_selected {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit} {sites : List Nat}
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex sites) (x : F) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (load : Bool) (rn : BitVec 5) (post : Option (BitVec 5)) (sz : StructureSize) (format : Option StructureShape)
    (rt : Fin 32)
    (program : ∀ t, MemStep.MemReady t → model x t = (checkedMultipleStructureProgram load sz format rn post rt).run t)
    (backing : MultipleStructureRelease form sites s load rn post sz format) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  apply simdReleaseBti_outcome_at (body := model) (sites := sites) x s ready phase encoding matched
    (dispatch real x _ s (BtiStep.ready_see form s ready))
  let decoded := loadDecodeState form sites s
  have regs : decoded.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have atCut := Decode.cycleExecReady_sameRegs regs (cycleExecReady_see s form.seeIndex phase)
  have enc : ThisInstrA64 decoded.regs := by rw [regs]; exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have chip : MatchesChipFull gb10 decoded.regs := by rw [regs]; exact matched
  apply decoderOutcome_of_eq (program decoded (MemStep.memReady_decode _ _ (MemStep.memReady_of ready)))
  unfold checkedMultipleStructureProgram
  cases width : format with
  | none => exact cycleDecodeOutcome_of_undefined rfl atCut
  | some shape =>
    apply structureBase_ready _ load rn _ _ decoded (ReadyBtiStep.preparedConfig ready _ _) atCut enc chip
    intro t base before enabled selected validPhase instr profile
    let acc := structureAccessDescriptor [4362, 4363, 4364] load (structureTag rn post) t
    let count := shape.repeats * (sz.elements * shape.registers)
    have simd : acc.acctype = .AccessType_ASIMD := rfl
    have reader : load = true → DataLoadAcc acc ∧ (acc.acqsc || acc.acqpc || acc.relsc) = false := by
      rintro rfl
      exact ⟨⟨.inr rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
    have writer : load = false → StoreAcc acc := by
      rintro rfl
      exact ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact structureTransfers_ready sz shape load base acc rt (structureExitProg rn post base) before
      (fun u => StructureAccessReachable load sz base count acc before u ∧ CycleExecReady u)
      ⟨fun _ initial _ _ _ => initial, validPhase⟩
      (structureLane_ready (backing shape t base before width enabled selected) simd reader writer validPhase instr profile)
      (fun _ _ reached carry mem kept => ⟨structureReachable_vector reached.1 mem kept, carry reached.2⟩)
      (fun addr state reached => structureExit_ready rn post base addr state reached.2)

open IsaWitness.Std.Forms.SimdStructure


open Ld1 in
theorem gb10_ld1Structure_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : MultipleStructureRelease form [7] s true x.rn none (memorySize x.q x.size) (operands x)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  refine gb10_multipleStructure_selected decode_eq x s ready phase encoding matched true x.rn none
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, multipleProg, checkedMultipleStructureProgram, h] <;> rfl


open Ld2 in
theorem gb10_ld2Structure_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : MultipleStructureRelease form [7] s true x.rn none (memorySize x.q x.size) (operands x)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  refine gb10_multipleStructure_selected decode_eq x s ready phase encoding matched true x.rn none
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, multipleProg, checkedMultipleStructureProgram, h] <;> rfl


open St1 in
theorem gb10_st1Structure_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : MultipleStructureRelease form [7] s false x.rn none (memorySize x.q x.size) (operands x)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  refine gb10_multipleStructure_selected decode_eq x s ready phase encoding matched false x.rn none
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, multipleProg, checkedMultipleStructureProgram, h] <;> rfl


open Ld1MultiplePost in
theorem gb10_ld1StructurePost_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : MultipleStructureRelease form [] s true x.rn (some x.rm) (memorySize x.q x.size) (operands x)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  refine gb10_multipleStructure_selected decode_eq x s ready phase encoding matched true x.rn (some x.rm)
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, checkedMultipleStructureProgram, h] <;> rfl


private theorem gb10_singleStructure_selected {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit} {sites : List Nat}
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex sites) (x : F) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) (load : Bool) (format : Option (SingleStructureFormat load))
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32)
    (program : ∀ t, MemStep.MemReady t → model x t = (checkedSingleStructureProgram load format rn post rt).run t)
    (backing : SingleStructureRelease form sites s load rn post format) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  apply simdReleaseBti_outcome_at (body := model) (sites := sites) x s ready phase encoding matched
    (dispatch real x _ s (BtiStep.ready_see form s ready))
  let decoded := loadDecodeState form sites s
  have regs : decoded.regs = Register.SEE.set form.seeIndex s.regs := BtiStep.bumpsState_regs _ _
  have atCut := Decode.cycleExecReady_sameRegs regs (cycleExecReady_see s form.seeIndex phase)
  have enc : ThisInstrA64 decoded.regs := by rw [regs]; exact thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)
  have chip : MatchesChipFull gb10 decoded.regs := by rw [regs]; exact matched
  apply decoderOutcome_of_eq (program decoded (MemStep.memReady_decode _ _ (MemStep.memReady_of ready)))
  unfold checkedSingleStructureProgram
  cases valid : format with
  | none => exact cycleDecodeOutcome_of_undefined rfl atCut
  | some shape =>
    unfold singleStructureProg
    apply structureBase_ready _ load rn _ _ decoded (ReadyBtiStep.preparedConfig ready _ _) atCut enc chip
    intro t base before enabled selected validPhase instr profile
    let acc := structureAccessDescriptor [4335, 4336, 4337] load (structureTag rn post) t
    have simd : acc.acctype = .AccessType_ASIMD := rfl
    have entry (u : State) (same : u.regs = before.regs) := gb10_dataAbortEntry_ready (acc := acc)
      (by rw [simd]; rfl) (Decode.cycleExecReady_sameRegs same validPhase) (same.symm ▸ instr) (same.symm ▸ profile)
    have path := backing shape t base before valid enabled selected
    refine singleStructureTransfer_ready load shape rt base acc (structureExitProg rn post base) before
      ?_ (structureExit_ready rn post base)
    let sz := singleStructureSize shape
    let size := structureTransferWidth sz.lane
    have width : size.bytes = sz.lane.bytes := structureTransferWidth_bytes _
    cases load
    · have store : StoreAcc acc := ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      let value := structureElemRead sz (singleStructureIndex shape) (SimdReg.readV rt sz.bits before.regs)
      rcases simdStore_atWidth_ready size _ width value path simd store entry with ⟨u, done, same⟩ | fault
      · exact .inl ⟨u, done, Decode.cycleExecReady_sameRegs same validPhase⟩
      · exact .inr fault
    · have data : DataLoadAcc acc := ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl⟩
      rcases simdRead_atWidth_ready size _ width path simd data rfl entry with ⟨value, u, done, same⟩ | fault
      · exact .inl ⟨value, u, done, Decode.cycleExecReady_sameRegs same validPhase⟩
      · exact .inr fault

open Ld1Lane in
theorem gb10_ld1Lane_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SingleStructureRelease form [7, 4338] s true x.rn none (operands x)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  refine gb10_singleStructure_selected decode_eq x s ready phase encoding matched true (operands x)
    x.rn none (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases valid : operands x <;> simp only [program, checkedSingleStructureProgram, valid]

open St1LanePost in
theorem gb10_st1LanePost_selected {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SingleStructureRelease form [4355] s false x.rn (some x.rm) (operands x)) :
    AvoidsSErrorAt (__DecodeExecute (real := real) .__A64 (encode x)) s ∧
      CycleOutcomeReady CycleExecReady CycleEpilogueReady
        ((__DecodeExecute (real := real) .__A64 (encode x) : SailM Unit) s) := by
  refine gb10_singleStructure_selected decode_eq x s ready phase encoding matched false (operands x)
    x.rn (some x.rm) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases valid : operands x <;> simp only [program, checkedSingleStructureProgram, valid]


end IsaWitness.Chip.GB10
end
