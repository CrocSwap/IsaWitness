/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleDecode

/-! # `FormsStep` SIMD single-structure lane post-index forms (D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstSegments IsaWitness.ModelIface.Decode.LdstRouting
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultKit
open IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleKit
open IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleDecode
open IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts
open IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts
open IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructure.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts
open IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts
open IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts
open IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0
open IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1
open IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleLanePost

variable
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Facts]
  [IsaWitness.ModelIface.ModelFacts.Base.Regs.SP.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.RangeTransfer.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Sequence.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFP.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDFPPairFrames.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructure.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.SIMDStructureLane.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.MemStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]

namespace Ld1LanePost

abbrev form : Form :=
  Form.ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 110#9 +++ x.rm +++ x.scale +++ 0#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 1 true x.rt x.rn (some x.rm) (operands x)

def program (x : Fields) : Prog :=
  singleProgN 1 true x.rt x.rn (some x.rm) (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_s (x : Fields) : fld (encode x) 12 1 = x.s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (x.scale +++ 0#1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_R (x : Fields) : fld (encode x) 21 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE02000#32 = 0x0DC00000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
      x.rt x.rn x.size x.s (x.scale +++ 0#1) x.rm 0#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [4339] s) :=
  decodeSinglePost_eq 4339 "sail-inputs/15-instrs64.sail:22949.48-22949.49"
    x.rt x.rn x.size x.s x.scale
    0#1 x.rm 0#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [4339] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨3, by change 3 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 485) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 485 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 485 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 5) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_rm, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [4339] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 1 true x.rt x.rn (some x.rm) (operands x) s ready)

end Ld1LanePost

namespace Ld2LanePost

abbrev form : Form :=
  Form.ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 111#9 +++ x.rm +++ x.scale +++ 0#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 2 true x.rt x.rn (some x.rm) (operands x)

def program (x : Fields) : Prog :=
  singleProgN 2 true x.rt x.rn (some x.rm) (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_s (x : Fields) : fld (encode x) 12 1 = x.s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (x.scale +++ 0#1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_R (x : Fields) : fld (encode x) 21 1 = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE02000#32 = 0x0DE00000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
      x.rt x.rn x.size x.s (x.scale +++ 0#1) x.rm 1#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [4343] s) :=
  decodeSinglePost_eq 4343 "sail-inputs/15-instrs64.sail:23229.48-23229.49"
    x.rt x.rn x.size x.s x.scale
    0#1 x.rm 1#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [4343] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨7, by change 7 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 489) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 489 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 489 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 5) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_rm, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [4343] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 2 true x.rt x.rn (some x.rm) (operands x) s ready)

end Ld2LanePost

namespace Ld3LanePost

abbrev form : Form :=
  Form.ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 110#9 +++ x.rm +++ x.scale +++ 1#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 3 true x.rt x.rn (some x.rm) (operands x)

def program (x : Fields) : Prog :=
  singleProgN 3 true x.rt x.rn (some x.rm) (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_s (x : Fields) : fld (encode x) 12 1 = x.s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (x.scale +++ 1#1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_R (x : Fields) : fld (encode x) 21 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE02000#32 = 0x0DC02000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
      x.rt x.rn x.size x.s (x.scale +++ 1#1) x.rm 0#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [4347] s) :=
  decodeSinglePost_eq 4347 "sail-inputs/15-instrs64.sail:23509.48-23509.49"
    x.rt x.rn x.size x.s x.scale
    1#1 x.rm 0#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [4347] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨11, by change 11 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 493) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 493 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 493 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 5) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_rm, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [4347] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 3 true x.rt x.rn (some x.rm) (operands x) s ready)

end Ld3LanePost

namespace Ld4LanePost

abbrev form : Form :=
  Form.ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 111#9 +++ x.rm +++ x.scale +++ 1#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 4 true x.rt x.rn (some x.rm) (operands x)

def program (x : Fields) : Prog :=
  singleProgN 4 true x.rt x.rn (some x.rm) (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_s (x : Fields) : fld (encode x) 12 1 = x.s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (x.scale +++ 1#1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_R (x : Fields) : fld (encode x) 21 1 = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE02000#32 = 0x0DE02000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
      x.rt x.rn x.size x.s (x.scale +++ 1#1) x.rm 1#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [4351] s) :=
  decodeSinglePost_eq 4351 "sail-inputs/15-instrs64.sail:23789.48-23789.49"
    x.rt x.rn x.size x.s x.scale
    1#1 x.rm 1#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [4351] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨15, by change 15 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 497) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 497 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 497 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 5) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_rm, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [4351] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 4 true x.rt x.rn (some x.rm) (operands x) s ready)

end Ld4LanePost

namespace St1LanePost

abbrev form : Form :=
  Form.st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 108#9 +++ x.rm +++ x.scale +++ 0#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat false) :=
  singleStructureFormat false x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 1 false x.rt x.rn (some x.rm) (operands x)

def program (x : Fields) : Prog :=
  singleProgN 1 false x.rt x.rn (some x.rm) (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_s (x : Fields) : fld (encode x) 12 1 = x.s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (x.scale +++ 0#1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_R (x : Fields) : fld (encode x) 21 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE02000#32 = 0x0D800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
      x.rt x.rn x.size x.s (x.scale +++ 0#1) x.rm 0#1 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [4355] s) :=
  decodeSinglePost_eq 4355 "sail-inputs/15-instrs64.sail:24069.48-24069.49"
    x.rt x.rn x.size x.s x.scale
    0#1 x.rm 0#1 0#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [4355] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨19, by change 19 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 501) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 501 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 501 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_st1_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 5) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_rm, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [4355] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 1 false x.rt x.rn (some x.rm) (operands x) s ready)

end St1LanePost

namespace St2LanePost

abbrev form : Form :=
  Form.st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 109#9 +++ x.rm +++ x.scale +++ 0#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat false) :=
  singleStructureFormat false x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 2 false x.rt x.rn (some x.rm) (operands x)

def program (x : Fields) : Prog :=
  singleProgN 2 false x.rt x.rn (some x.rm) (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_s (x : Fields) : fld (encode x) 12 1 = x.s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (x.scale +++ 0#1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_R (x : Fields) : fld (encode x) 21 1 = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE02000#32 = 0x0DA00000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
      x.rt x.rn x.size x.s (x.scale +++ 0#1) x.rm 1#1 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [4357] s) :=
  decodeSinglePost_eq 4357 "sail-inputs/15-instrs64.sail:24209.48-24209.49"
    x.rt x.rn x.size x.s x.scale
    0#1 x.rm 1#1 0#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [4357] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨21, by change 21 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 503) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 503 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 503 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_st2_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 5) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_rm, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [4357] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 2 false x.rt x.rn (some x.rm) (operands x) s ready)

end St2LanePost

namespace St3LanePost

abbrev form : Form :=
  Form.st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 108#9 +++ x.rm +++ x.scale +++ 1#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat false) :=
  singleStructureFormat false x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 3 false x.rt x.rn (some x.rm) (operands x)

def program (x : Fields) : Prog :=
  singleProgN 3 false x.rt x.rn (some x.rm) (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_s (x : Fields) : fld (encode x) 12 1 = x.s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (x.scale +++ 1#1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_R (x : Fields) : fld (encode x) 21 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE02000#32 = 0x0D802000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
      x.rt x.rn x.size x.s (x.scale +++ 1#1) x.rm 0#1 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [4359] s) :=
  decodeSinglePost_eq 4359 "sail-inputs/15-instrs64.sail:24349.48-24349.49"
    x.rt x.rn x.size x.s x.scale
    1#1 x.rm 0#1 0#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [4359] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨23, by change 23 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 505) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 505 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 505 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_st3_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 5) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_rm, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [4359] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 3 false x.rt x.rn (some x.rm) (operands x) s ready)

end St3LanePost

namespace St4LanePost

abbrev form : Form :=
  Form.st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 109#9 +++ x.rm +++ x.scale +++ 1#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat false) :=
  singleStructureFormat false x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 4 false x.rt x.rn (some x.rm) (operands x)

def program (x : Fields) : Prog :=
  singleProgN 4 false x.rt x.rn (some x.rm) (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_s (x : Fields) : fld (encode x) 12 1 = x.s := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (x.scale +++ 1#1) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 3 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_R (x : Fields) : fld (encode x) 21 1 = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE02000#32 = 0x0DA02000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
      x.rt x.rn x.size x.s (x.scale +++ 1#1) x.rm 1#1 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [4361] s) :=
  decodeSinglePost_eq 4361 "sail-inputs/15-instrs64.sail:24489.48-24489.49"
    x.rt x.rn x.size x.s x.scale
    1#1 x.rm 1#1 0#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [4361] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨25, by change 25 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 507) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 507 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 507 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_st4_advsimd_sngl_aarch64_instrs_memory_vector_single_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 5) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_rm, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [4361] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 4 false x.rt x.rn (some x.rm) (operands x) s ready)

end St4LanePost

end IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleLanePost
