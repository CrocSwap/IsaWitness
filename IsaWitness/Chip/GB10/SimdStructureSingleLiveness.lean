/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Forms.SimdStructure.SingleStructureForms
public import IsaWitness.Std.UserView.Decode.Memory.Internal.SimdStructureSingleNoME
public import IsaWitness.Chip.GB10.SimdStructureLiveness

import all IsaWitness.Std.Forms.SimdStructure.SingleStructureForms
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdStructureSingleNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.SimdStructureNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LdrNoME
import all IsaWitness.Chip.GB10.SimdStructureLiveness
import all IsaWitness.Chip.GB10.SimdFpMemoryLiveness
import all IsaWitness.Chip.GB10.GprLoadLiveness
import all IsaWitness.Std.Kit.Memory.Internal.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Internal.AccDesc

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.UserView
set_option autoImplicit false
namespace IsaWitness.Chip.GB10
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.Exception IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView.Decode IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.SimdStructure

/-- GB10 RAM backing of the selected single lane or replicate access. -/
def SingleStructureRelease (form : Form) (sites : List Nat) (s : State) (load : Bool)
    (rn : BitVec 5) (post : Option (BitVec 5)) (format : Option (SingleStructureFormat load)) : Prop :=
  ∀ shape enabled base before, format = some shape →
    AArch64_CheckFPAdvSIMDEnabled () (loadDecodeState form sites s) = .ok () enabled →
    SimdMemoryAddress rn (structureAccessBaseState [4335, 4336, 4337] enabled) base before →
    let acc := structureAccessDescriptor [4335, 4336, 4337] load (structureTag rn post) enabled
    let n := (singleStructureSize shape).lane.bytes
    if load then SimdReadReleaseBacking before base n acc else SimdStoreReleaseScope before base n acc

private def checkedSingleStructureProgram (load : Bool) (format : Option (SingleStructureFormat load))
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32) : Prog :=
  match format with
  | none => .raise (fun _ => .Error_Undefined ())
  | some shape => singleStructureProg load shape rn post rt

private theorem gb10_singleStructure_noME {F real : Type} [SailReal real] {form : Form}
    {encode : F → BitVec 32} {model : F → SailM Unit} {sites : List Nat}
    (dispatch : BtiStep.DecodeEq encode model form.seeIndex sites) (x : F) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) (load : Bool) (format : Option (SingleStructureFormat load))
    (rn : BitVec 5) (post : Option (BitVec 5)) (rt : Fin 32)
    (program : ∀ t, MemStep.MemReady t → model x t = (checkedSingleStructureProgram load format rn post rt).run t)
    (backing : SingleStructureRelease form sites s load rn post format) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  have bti := gb10_takenBtiEdge_of_matches sites s ready off encoding matched
  refine noME_a64_bti dispatch x s ready off ?_ ((takenBtiEdge_iff _).1 bti)
  let decoded := loadDecodeState form sites s
  refine outcomes_of_eq (program decoded (MemStep.memReady_decode _ _ (MemStep.memReady_of ready))) ?_
  unfold checkedSingleStructureProgram
  cases valid : format with
  | none => exact undefinedProgram_noME decoded
  | some shape =>
    unfold singleStructureProg
    apply structureBase_noME _ load rn _ _ decoded (ReadyBtiStep.preparedConfig ready _ _)
      (gb10_advSimdAccessEdge_atPrefix sites s ready off encoding matched)
      (structureStack_at sites [4335, 4336, 4337] s rn ready off encoding matched)
    intro t base before enabled selected
    let acc := structureAccessDescriptor [4335, 4336, 4337] load (structureTag rn post) t
    have simd : acc.acctype = .AccessType_ASIMD := rfl
    have regs := (selected.regs.trans (structureAccessBaseState_regs _ t)).trans (structurePrefix_regs sites ready enabled)
    obtain ⟨user, halted, quiet, enc, profile⟩ := decodedLoadEntryInputs sites s before regs ready off encoding matched
    have entry := simdDataAbortEntry simd user halted quiet enc profile
    have path := backing shape t base before valid enabled selected
    refine singleStructureTransfer_noME load shape rt base acc (structureExitProg rn post base) before
      ?_ (structureExit_returns rn post base)
    let sz := singleStructureSize shape
    let size := structureTransferWidth sz.lane
    have width : size.bytes = sz.lane.bytes := structureTransferWidth_bytes _
    cases load
    · have store : StoreAcc acc := ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      let value := structureElemRead sz (singleStructureIndex shape) (SimdReg.readV rt sz.bits before.regs)
      rcases simdStore_atWidth size _ width value path simd store entry with ⟨u, done, _⟩ | fault
      · exact .inl ⟨u, done, trivial⟩
      · exact .inr fault
    · have data : DataLoadAcc acc := ⟨.inr rfl, rfl, rfl, rfl, rfl, rfl⟩
      rcases simdRead_atWidth size _ width path simd data rfl entry with ⟨value, u, done, _⟩ | fault
      · exact .inl ⟨value, u, done, trivial⟩
      · exact .inr fault

open Ld1Lane in
theorem gb10_ld1Lane_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SingleStructureRelease form [7, 4338] s true x.rn none (operands x)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine gb10_singleStructure_noME decode_eq x s ready off encoding matched true (operands x)
    x.rn none (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases valid : operands x <;> simp only [program, checkedSingleStructureProgram, valid]

open St1LanePost in
theorem gb10_st1LanePost_noME {real : Type} [SailReal real] (x : Fields) (s : State)
    (ready : UserReady form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs)
    (backing : SingleStructureRelease form [4355] s false x.rn (some x.rm) (operands x)) :
    NoME (__DecodeExecute (real := real) .__A64 (encode x)) s := by
  refine gb10_singleStructure_noME decode_eq x s ready off encoding matched false (operands x)
    x.rn (some x.rm) (target x.rt) ?_ backing
  intro t mem
  rw [program_run x t mem]
  cases valid : operands x <;> simp only [program, checkedSingleStructureProgram, valid]

end IsaWitness.Chip.GB10

end
