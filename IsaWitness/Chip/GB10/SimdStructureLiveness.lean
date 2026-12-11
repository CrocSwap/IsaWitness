/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.SimdAccess
set_option autoImplicit false
namespace IsaWitness.Chip.GB10

open IsaWitness.Std.UserView.Decode IsaWitness.Std.Mem IsaWitness.Std.Mem.Store
open IsaWitness.Std.Exception IsaWitness.Std.Translate.Proof

/-- Every state obtained by the structure's successful lane accesses and vector updates. -/
def StructureAccessReachable (load : Bool) (sz : StructureSize) (base : BitVec 64) (count : Nat)
    (acc : AccessDescriptor) (s t : State) : Prop :=
  ∀ Valid : State → Prop, Valid s →
    (∀ i < count, ∀ before lane after, Valid before → load = true →
      Mem_read (base + structureLaneOffset sz i) sz.lane.bytes acc before = .ok lane after →
      after.regs = before.regs → Valid after) →
    (∀ i < count, ∀ before value after, Valid before → load = false →
      Mem_set (base + structureLaneOffset sz i) sz.lane.bytes acc value before = .ok () after →
      after.regs = before.regs → Valid after) →
    (∀ before after, Valid before → after.mem = before.mem →
      withoutVectorRegs after.regs = withoutVectorRegs before.regs → Valid after) →
    Valid t

/-- GB10 RAM scope for the bounded lane visits from the actual base state. -/
def StructureReleaseBacking (load : Bool) (sz : StructureSize) (base : BitVec 64)
    (count : Nat) (acc : AccessDescriptor) (s : State) : Prop :=
  ∀ i < count, ∀ t, StructureAccessReachable load sz base count acc s t →
    let va := base + structureLaneOffset sz i
    if load then SimdReadReleaseBacking t va sz.lane.bytes acc else SimdStoreReleaseScope t va sz.lane.bytes acc

private theorem structureReachable_regs {load : Bool} {sz : StructureSize} {base : BitVec 64} {count : Nat}
    {acc : AccessDescriptor} {s t : State} (reached : StructureAccessReachable load sz base count acc s t) :
    withoutVectorRegs t.regs = withoutVectorRegs s.regs :=
  reached (fun u => withoutVectorRegs u.regs = withoutVectorRegs s.regs) rfl (fun _ _ _ _ _ valid _ _ same => (congrArg withoutVectorRegs same).trans valid)
    (fun _ _ _ _ _ valid _ _ same => (congrArg withoutVectorRegs same).trans valid)
    (fun _ _ valid _ same => same.trans valid)

private theorem structureReachable_vector {load : Bool} {sz : StructureSize} {base : BitVec 64} {count : Nat}
    {acc : AccessDescriptor} {s t u : State} (reached : StructureAccessReachable load sz base count acc s t)
    (mem : u.mem = t.mem) (regs : withoutVectorRegs u.regs = withoutVectorRegs t.regs) :
    StructureAccessReachable load sz base count acc s u :=
  fun Valid initial rd wr vector => vector t u (reached Valid initial rd wr vector) mem regs

private theorem structureEntryInputs {s t : State} (common : withoutVectorRegs t.regs = withoutVectorRegs s.regs)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    Debug.UserCtx t ∧ haltedAt t.regs = false ∧ CatchQuiet t ∧ ThisInstrA64 t.regs ∧ MatchesChipFull gb10 t.regs := by
  have same : t.regs = {s.regs with _Z := t.regs._Z} := by
    simpa only [withoutVectorRegs] using congrArg (fun (r : Regs) => {r with _Z := t.regs._Z}) common
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨h0, h64, h32, hsec, hfeat, hpmu⟩ := user
    constructor <;> rw [same] <;> assumption
  · rw [same]
    exact halted
  · unfold CatchQuiet at *
    rw [same]
    exact quiet
  · apply thisInstrA64_iff.2
    rw [same]
    exact (thisInstrA64_iff (r := s.regs)).1 encoding
  · rw [same]
    exact matched

private def structureTransferWidth (lane : StructureLaneSize) : VectorTransferSize :=
  match lane with
  | .byte => .byte
  | .half => .half
  | .word => .single
  | .double => .double

private theorem structureTransferWidth_bytes (lane : StructureLaneSize) :
    (structureTransferWidth lane).bytes = lane.bytes := by cases lane <;> rfl

private theorem simdRead_atWidth {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (size : VectorTransferSize) (n : Nat) (width : size.bytes = n)
    (backing : SimdReadReleaseBacking s va n acc)
    (simd : acc.acctype = .AccessType_ASIMD) (data : DataLoadAcc acc)
    (unordered : (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ v t, Mem_read va n acc s = .ok v t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_read va n acc s = .error (.User (.Error_ExceptionTaken ())) t := by
  subst n
  exact simdRead_normal_or_fault_regs size backing simd data unordered entry

private theorem simdStore_atWidth {s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (size : VectorTransferSize) (n : Nat) (width : size.bytes = n) (value : BitVec (n * 8))
    (backing : SimdStoreReleaseScope s va n acc) (simd : acc.acctype = .AccessType_ASIMD) (store : StoreAcc acc)
    (entry : ∀ t, t.regs = s.regs → DataAbortEntry t acc) :
    (∃ t, Mem_set va n acc value s = .ok () t ∧ t.regs = s.regs) ∨
      ∃ t, Mem_set va n acc value s = .error (.User (.Error_ExceptionTaken ())) t := by
  subst n
  exact simdStore_normal_or_fault_regs size value backing simd store entry

private theorem structureLane_of_release {sz : StructureSize} {load : Bool} {base : BitVec 64} {count : Nat}
    {acc : AccessDescriptor} {s : State} (backing : StructureReleaseBacking load sz base count acc s)
    (simd : acc.acctype = .AccessType_ASIMD)
    (reader : load = true → DataLoadAcc acc ∧ (acc.acqsc || acc.acqpc || acc.relsc) = false)
    (writer : load = false → StoreAcc acc)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (i : Nat) (inside : i < count) (e : Nat) (rt : Fin 32) (t : State)
    (reached : StructureAccessReachable load sz base count acc s t) :
    StructureLaneOutcome sz load (base + structureLaneOffset sz i) acc e rt t
      (StructureAccessReachable load sz base count acc s) := by
  obtain ⟨ctx, stopped, quietAfter, enc, profile⟩ :=
    structureEntryInputs (structureReachable_regs reached) user halted quiet encoding matched
  have entry := simdDataAbortEntry simd ctx stopped quietAfter enc profile
  let size := structureTransferWidth sz.lane
  have width : size.bytes = sz.lane.bytes := structureTransferWidth_bytes _
  have path := backing i inside t reached
  cases load
  · let value := structureElemRead sz e (SimdReg.readV rt sz.bits t.regs)
    rcases simdStore_atWidth size _ width value path simd (writer rfl) entry with ⟨u, written, same⟩ | fault
    · exact .inl ⟨u, written, fun Valid initial rd wr vector =>
        wr i inside t value u (reached Valid initial rd wr vector) rfl written same⟩
    · exact .inr fault
  · rcases simdRead_atWidth size _ width path simd (reader rfl).1 (reader rfl).2 entry with
      ⟨value, u, loaded, same⟩ | fault
    · exact .inl ⟨value, u, loaded, fun Valid initial rd wr vector =>
        rd i inside t value u (reached Valid initial rd wr vector) rfl loaded same⟩
    · exact .inr fault


private theorem structurePrefix_regs {form : Form} {s t : State} (sites : List Nat) (ready : UserReady form s)
    (enabled : AArch64_CheckFPAdvSIMDEnabled () (loadDecodeState form sites s) = .ok () t) :
    t.regs = (loadDecodeState form sites s).regs := by
  have cfg : ReadyBtiStep.ExecutionConfig (loadDecodeState form sites s).regs :=
    ReadyBtiStep.preparedConfig ready _ _
  exact checkAdvSimd_regs _ _ cfg.el0 cfg.noAArch32Above cfg.aa64el0 enabled

private theorem structureStack_at {form : Form} (sites drawSites : List Nat) (s : State) (rn : BitVec 5)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    ∀ t, AArch64_CheckFPAdvSIMDEnabled () (loadDecodeState form sites s) = .ok () t →
      LoadStackEntry rn (structureAccessBaseState drawSites t) := by
  intro t enabled _ _
  let checked := spCheckState (structureAccessBaseState drawSites t)
  have regs : checked.regs = (loadDecodeState form sites s).regs := by
    simp only [checked, spCheckState, skipState_regs, bump_regs, structureAccessBaseState_regs]
    exact structurePrefix_regs sites ready enabled
  obtain ⟨user, halted, quiet, _, profile⟩ := decodedLoadEntryInputs sites s checked regs ready off encoding matched
  exact spAlignmentFault_taken_of_matches checked user halted quiet profile

/-- The memory backing for a valid decoded multiple-structure shape. -/
def MultipleStructureRelease (form : Form) (sites : List Nat) (s : State) (load : Bool)
    (rn : BitVec 5) (post : Option (BitVec 5)) (sz : StructureSize) (format : Option StructureShape) : Prop :=
  ∀ shape enabled base before, format = some shape →
    AArch64_CheckFPAdvSIMDEnabled () (loadDecodeState form sites s) = .ok () enabled →
    SimdMemoryAddress rn (structureAccessBaseState [4362, 4363, 4364] enabled) base before →
    StructureReleaseBacking load sz base (shape.repeats * (sz.elements * shape.registers))
      (structureAccessDescriptor [4362, 4363, 4364] load (structureTag rn post) enabled) before

private def checkedMultipleStructureProgram (load : Bool) (sz : StructureSize) (shape : Option StructureShape)
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) : Prog :=
  match shape with
  | none => .raise (fun _ => .Error_Undefined ())
  | some format => structureBaseProg [4362, 4363, 4364] load rn (structureTag rn post) (fun acc base =>
      structureTransfers sz format load base acc rt 0#64 (structureExitProg rn post base))

private theorem gb10_multipleStructure_noME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit} {sites : List Nat}
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex sites) (x : F) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (load : Bool) (rn : BitVec 5) (post : Option (BitVec 5)) (sz : StructureSize) (format : Option StructureShape)
    (rt : Fin 32)
    (program : ∀ t, MemStep.MemReady t → model x t = (checkedMultipleStructureProgram load sz format rn post rt).run t)
    (backing : MultipleStructureRelease form sites s load rn post sz format) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have bti := gb10_takenBtiEdge_of_matches sites s ready off encoding matched
  refine noME_a64_bti dispatch x s ready off ?_ ((takenBtiEdge_iff _).1 bti)
  let decoded := loadDecodeState form sites s
  refine outcomes_of_eq (program decoded (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))) ?_
  unfold checkedMultipleStructureProgram
  cases width : format with
  | none => exact undefinedProgram_noME decoded
  | some shape =>
    apply structureBase_noME _ load rn _ _ decoded (ReadyBtiStep.preparedConfig ready _ _)
      (gb10_advSimdAccessEdge_atPrefix sites s ready off encoding matched)
      (structureStack_at sites [4362, 4363, 4364] s rn ready off encoding matched)
    intro t base before enabled selected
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
    exact structureTransfers_noME sz shape load base acc rt (structureExitProg rn post base) before
      (StructureAccessReachable load sz base count acc before) (fun _ initial _ _ _ => initial)
      (structureLane_of_release (backing shape t base before width enabled selected) simd reader writer
        user halted quiet enc profile)
      (fun _ _ reached mem preserved => structureReachable_vector reached mem preserved)
      (fun addr state _ => structureExit_returns rn post base addr state)

open IsaWitness.Std.Forms.SimdStructure


open Ld1 in
theorem gb10_ld1Structure_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : MultipleStructureRelease form [7] s true x.rn none (memorySize x.q x.size) (operands x)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine gb10_multipleStructure_noME decode_eq x s ready off encoding matched true x.rn none
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, multipleProg, checkedMultipleStructureProgram, h] <;> rfl


open Ld2 in
theorem gb10_ld2Structure_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : MultipleStructureRelease form [7] s true x.rn none (memorySize x.q x.size) (operands x)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine gb10_multipleStructure_noME decode_eq x s ready off encoding matched true x.rn none
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, multipleProg, checkedMultipleStructureProgram, h] <;> rfl


open St1 in
theorem gb10_st1Structure_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : MultipleStructureRelease form [7] s false x.rn none (memorySize x.q x.size) (operands x)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine gb10_multipleStructure_noME decode_eq x s ready off encoding matched false x.rn none
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, multipleProg, checkedMultipleStructureProgram, h] <;> rfl


open Ld1MultiplePost in
theorem gb10_ld1StructurePost_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : MultipleStructureRelease form [] s true x.rn (some x.rm) (memorySize x.q x.size) (operands x)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine gb10_multipleStructure_noME decode_eq x s ready off encoding matched true x.rn (some x.rm)
    (memorySize x.q x.size) (operands x) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases h : operands x <;> simp only [program, checkedMultipleStructureProgram, h] <;> rfl

end IsaWitness.Chip.GB10

end
