/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Decode.LdstSegments
public import IsaWitness.Std.Forms.SimdStructure.Decode
public import IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN
public import IsaWitness.Std.Kit.BtiEffects
public import IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
public import IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Common
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Common

@[expose] public section

/-! Remaining SIMD single-lane and replicate structure transfer forms. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.LdstKit
open IsaWitness.Std.Decode IsaWitness.Std.Decode.SimdRouting IsaWitness.Std.Decode.LdstSegments
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.Std.Forms.SimdStructure
namespace Ld3LanePost

private theorem field_q (x : Fields) :
    (encode x).extractLsb' 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) :
    (encode x).extractLsb' 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_scale (x : Fields) :
    (encode x).extractLsb' 14 2 = x.scale := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_s (x : Fields) :
    (encode x).extractLsb' 12 1 = x.s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) :
    (encode x).extractLsb' 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) :
    (encode x).extractLsb' 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rt (x : Fields) :
    (encode x).extractLsb' 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xbfe02000#32 = 0xdc02000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_inj : Function.Injective encode := by
  intro x y h
  have h_q := field_q x
  rw [h, field_q] at h_q
  have h_rm := field_rm x
  rw [h, field_rm] at h_rm
  have h_scale := field_scale x
  rw [h, field_scale] at h_scale
  have h_s := field_s x
  rw [h, field_s] at h_s
  have h_size := field_size x
  rw [h, field_size] at h_size
  have h_rn := field_rn x
  rw [h, field_rn] at h_rn
  have h_rt := field_rt x
  rw [h, field_rt] at h_rt
  cases x; cases y; simp_all

theorem encode_onto (word : BitVec 32) (h : word &&& form.mask = form.value) :
    ∃ x, encode x = word := by
  refine ⟨⟨word.extractLsb' 30 1, word.extractLsb' 16 5, word.extractLsb' 14 2, word.extractLsb' 12 1, word.extractLsb' 10 2, word.extractLsb' 5 5, word.extractLsb' 0 5⟩, ?_⟩
  replace h : word &&& 0xbfe02000#32 = 0xdc02000#32 := h
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := congrArg (fun w : BitVec 32 => w.getLsbD i) h
  simp only [encode, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and] at hb ⊢
  iterate 32 (rcases i with _ | i; · simp_all (config := {decide := true}))
  omega

theorem binding (x : Fields) : Binding (encode x) 493 (decode_ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc x.rt x.rn x.size x.s (x.scale +++ 1#1) x.rm 0#1 1#1 x.q) := by
  constructor
  intro real _ pc s ready
  have pinned : encode x &&& 0xBFE02000#32 = 0x0DC02000#32 := encode_mask x
  let segments := blocks pc (encode x)
  have segmentIndex : 1 < segments.length := by
    change 1 < 9
    decide
  let arm := List.get segments[1] ⟨11, by change 11 < 32; decide⟩
  have winner : segments[1].find? (fun entry => entry.route.see == 493) = some arm := by
    rfl
  have certificate : certifiedSegment catalog 1 0xBFE02000#32 0x0DC02000#32 none 493 = true := by
    decide +kernel
  have lower : FromFloor none (Register.SEE.get s.regs) := by
    intro _ impossible
    cases impossible
  have exactCall := decodeCertified (real := real) pc s 1 segmentIndex none 493 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) lower (of_decide_eq_true ready) certificate winner
  have packed13 : (encode x).extractLsb' 13 3 = (x.scale +++ 1#1) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
    omega
  have fixed21 : (encode x).extractLsb' 21 1 = 0#1 :=
    sliceOfMask (lo := 21) (len := 1) pinned (by decide)
  have fixed22 : (encode x).extractLsb' 22 1 = 1#1 :=
    sliceOfMask (lo := 22) (len := 1) pinned (by decide)
  rw [exactCall]
  change decode_ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc (Sail.BitVec.slice (encode x) 0 5) (Sail.BitVec.slice (encode x) 5 5) (Sail.BitVec.slice (encode x) 10 2) (Sail.BitVec.slice (encode x) 12 1) (Sail.BitVec.slice (encode x) 13 3) (Sail.BitVec.slice (encode x) 16 5) (Sail.BitVec.slice (encode x) 21 1) (Sail.BitVec.slice (encode x) 22 1) (Sail.BitVec.slice (encode x) 30 1) { s with regs := Register.SEE.set 493 s.regs } = _
  simp only [Sail.BitVec.slice, field_rt, field_rn, field_size, field_s, packed13, field_rm, fixed21, fixed22, field_q]

private noncomputable def rawModel (exec : RawSingleExec) (x : Fields) (unused index : Int) : SailM Unit :=
  let off : Option (BitVec 5) := (some x.rm)
  let quad := x.q == 1#1
  let m := off.elim unused (fun rm => (rm.toNat : Int))
  match operands x with
  | none => sailThrow (.Error_Undefined ())
  | some (.lane width lane) =>
    exec (StructureSize.bits ⟨quad, width⟩) width.bits lane.val m (structureOp true) x.rn.toNat
      false false 3 x.rt.toNat (structureTag x.rn off) off.isSome
  | some (.replicate sz) =>
    exec sz.bits sz.lane.bits index m .MemOp_LOAD x.rn.toNat false true 3 x.rt.toNat
      (structureTag x.rn off) off.isSome

private theorem decodeShape (exec : RawSingleExec) (x : Fields) :
    sourceDecodePost exec 4347 "sail-inputs/15-instrs64.sail:23509.48-23509.49" x.rt x.rn x.size x.s (opcode x) x.rm 0#1 1#1 x.q =
      (do let index ← undefined_int_at (← occLabel 4347) ()
          __ArmCertEndOfDecode (); rawModel exec x 0 index : SailM Unit) := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨q, rm, scale, s, size, rn, rt⟩
  rcases Regime.bit2_cases scale with rfl | rfl | rfl | rfl <;>
    rcases Regime.bit1_cases s with rfl | rfl <;>
    rcases Regime.bit2_cases size with rfl | rfl | rfl | rfl <;>
    rcases Regime.bit1_cases q with rfl | rfl <;>
    simp (config := {decide := true}) only [sourceDecodePost, opcode, operands,
      rawModel, singleStructureFormat, structureOp, structureTag, Option.isSome_none, Option.isSome_some,
      Option.elim, StructureSize.bits, StructureLaneSize.bits, StructureLaneSize.bytes, ArmFull.assert,
      PreSail.assert, bind_assoc, pure_bind, Bool.true_eq, Bool.false_eq_true, Bool.false_or,
      Bool.true_or, ↓reduceIte, nat, tagRN, elementWidth0, elementWidth1, elementWidth2, elementWidth3,
      scale00, scale01, scale02, scale03, scale10, scale11, scale12, scale13,
      dite_true, dite_false] <;> rfl

private theorem raw_eq (x : Fields) (unused index : Int) :
    rawModel execute_aarch64_instrs_memory_vector_single_no_wb x unused index = model x := by
  cases shape : operands x with
  | none => simp only [rawModel, model, shape]
  | some sh =>
    rw [show rawModel execute_aarch64_instrs_memory_vector_single_no_wb x unused index =
      singleRawNModel 3 (x.q == 1#1) true sh x.rn (some x.rm) (target x.rt) unused index by
        cases sh <;> simp only [rawModel, singleRawNModel, shape] <;> rfl,
      singleRawN_eq 3 (by decide)]
    simp only [model, shape]

private theorem decodeFields (x : Fields) :
    decode_ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc x.rt x.rn x.size x.s (opcode x) x.rm 0#1 1#1 x.q =
      (do let _ ← undefined_int_at (← occLabel 4347) ()
          __ArmCertEndOfDecode (); model x : SailM Unit) := by
  change sourceDecodePost execute_aarch64_instrs_memory_vector_single_no_wb 4347 "sail-inputs/15-instrs64.sail:23509.48-23509.49" x.rt x.rn x.size x.s (opcode x) x.rm 0#1 1#1 x.q = _
  rw [decodeShape]
  simp only [raw_eq]

theorem decode_eq : BtiStep.DecodeEq encode model 493 [4347] := by
  intro real _ x pc s ready
  rw [(binding x).dispatch real pc s ready]
  let marked : State := { s with regs := Register.SEE.set 493 s.regs }
  have h := congrFun (decodeFields x) marked
  
  simpa only [__UNKNOWN_integer, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, occLabel_run,
    PreSail.undefined_int_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure,
    EStateM.pure, bind, EStateM.bind, marked , opcode] using h

theorem program_run (x : Fields) (s : State) (ready : MemStep.MemReady s) :
    model x s = (program x).run s := by
  cases sh : operands x with
  | none => simp only [model, program, sh]; rfl
  | some shape =>
    simp only [model, program, sh]
    exact singleStructureN_run 3 true shape x.rn (some x.rm) (target x.rt) s ready

def exec : BtiStep.ExecSpec Fields where
  prog := program
  reads := vectorMemoryReads
  bti_reads := vector_bti
  prog_reads x := by
    cases sh : operands x with
    | none =>
      simp only [program, sh]
      exact .raise (by intros; rfl)
    | some shape =>
      simp only [program, sh]
      exact singleStructureN_reads 3 true shape x.rn (some x.rm) (target x.rt)

noncomputable def spec : FormSpec form :=
  BtiStep.spec exec [4347] encode encode_mask encode_inj
    (fun w h _ => encode_onto w h) (by decide) rfl

theorem step : StepTheorem spec := MemStep.spec_step decode_eq program_run

theorem program_effects (x : Fields) : StructureEffectsAt true true (program x) := by
  cases sh : operands x with
  | none => simp only [program, sh]; exact .raise _
  | some shape =>
    simp only [program, sh]
    exact singleStructureN_effects 3 true shape x.rn (some x.rm) (target x.rt)

noncomputable def effects : FormEffects spec :=
  BtiStep.effects exec [4347] encode (structureWrites true true)
    (fun x => (program_effects x).writes)
    (structureCalls true) (fun x => (program_effects x).calls)
    (structureChoices true) (fun x => (program_effects x).choices)
     true (fun h => Bool.noConfusion h)

noncomputable def witness : FormWitness form := ⟨spec, step, effects⟩

#isaw_lint spec

end Ld3LanePost

end IsaWitness.Std.Forms.SimdStructure
