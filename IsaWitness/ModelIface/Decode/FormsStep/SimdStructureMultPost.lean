/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultPostKit

/-! # `FormsStep` SIMD multiple-structure post-index forms (D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstSegments IsaWitness.ModelIface.Decode.LdstRouting
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
open IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultPostKit
open IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultKit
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
open IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts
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

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultPost

variable
  [IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts]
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
  [IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
  [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]

private theorem toIndex (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by
  simp

private theorem tagRN (r : BitVec 5) : ((r.toNat : Int) != 31) = (r.toNat != 31) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne]
  omega


namespace Ld1MultiplePost

abbrev form : Form :=
  Form.ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  opHigh : BitVec 2
  opLow : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 102#9 +++ x.rm +++ x.opHigh +++ 1#1 +++ x.opLow +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat (x.opHigh +++ 1#1 +++ x.opLow) x.size x.q

def model (x : Fields) : SailM Unit :=
  multiplePostModel x.rt x.rn x.rm x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multiplePostProg x.rt x.rn x.rm x.size x.q (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 12 4 = (x.opHigh +++ 1#1 +++ x.opLow) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE02000#32 = 0x0CC02000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
      x.rt x.rn x.size (x.opHigh +++ 1#1 +++ x.opLow) x.rm 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s :=
  decodePostLoad_eq x.rt x.rn x.size (x.opHigh +++ 1#1 +++ x.opLow) x.rm x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨27, by change 27 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 509) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 509 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 509 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 16 5) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_rm, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [] :=
  bti_eod_run decode_eq
    (fun x s ready => multiplePost_run x.rt x.rn x.rm x.size x.q (operands x) s ready)

end Ld1MultiplePost

namespace Ld2MultiplePost

abbrev form : Form :=
  Form.ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 102#9 +++ x.rm +++ 8#4 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat 8#4 x.size x.q

def model (x : Fields) : SailM Unit :=
  multiplePostModel x.rt x.rn x.rm x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multiplePostProg x.rt x.rn x.rm x.size x.q (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 12 4 = 8#4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE0F000#32 = 0x0CC08000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
      x.rt x.rn x.size 8#4 x.rm 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s :=
  decodePostLoad_eq x.rt x.rn x.size 8#4 x.rm x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨29, by change 29 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 511) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 511 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 511 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 16 5) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_rm, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [] :=
  bti_eod_run decode_eq
    (fun x s ready => multiplePost_run x.rt x.rn x.rm x.size x.q (operands x) s ready)

end Ld2MultiplePost

namespace Ld3MultiplePost

abbrev form : Form :=
  Form.ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 102#9 +++ x.rm +++ 4#4 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat 4#4 x.size x.q

def model (x : Fields) : SailM Unit :=
  multiplePostModel x.rt x.rn x.rm x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multiplePostProg x.rt x.rn x.rm x.size x.q (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 12 4 = 4#4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE0F000#32 = 0x0CC04000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
      x.rt x.rn x.size 4#4 x.rm 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s :=
  decodePostLoad_eq x.rt x.rn x.size 4#4 x.rm x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨31, by change 31 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 513) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 513 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 513 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 16 5) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_rm, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [] :=
  bti_eod_run decode_eq
    (fun x s ready => multiplePost_run x.rt x.rn x.rm x.size x.q (operands x) s ready)

end Ld3MultiplePost

namespace Ld4MultiplePost

abbrev form : Form :=
  Form.ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 102#9 +++ x.rm +++ 0#4 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat 0#4 x.size x.q

def model (x : Fields) : SailM Unit :=
  multiplePostModel x.rt x.rn x.rm x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multiplePostProg x.rt x.rn x.rm x.size x.q (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 12 4 = 0#4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 1#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE0F000#32 = 0x0CC00000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
      x.rt x.rn x.size 0#4 x.rm 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s :=
  decodePostLoad_eq x.rt x.rn x.size 0#4 x.rm x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 2 < segs.length := by change 2 < 9; decide
  let arm := List.get segs[2] ⟨1, by change 1 < 34; decide⟩
  have hwin : segs[2].find? (fun entry => entry.route.see == 515) = some arm := rfl
  have hcert : certifiedSegment catalog 2 form.mask form.value none 515 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 2 hseg none 515 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 16 5) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_rm, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [] :=
  bti_eod_run decode_eq
    (fun x s ready => multiplePost_run x.rt x.rn x.rm x.size x.q (operands x) s ready)

end Ld4MultiplePost

namespace St1MultiplePost

abbrev form : Form :=
  Form.st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  opHigh : BitVec 2
  opLow : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 100#9 +++ x.rm +++ x.opHigh +++ 1#1 +++ x.opLow +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat (x.opHigh +++ 1#1 +++ x.opLow) x.size x.q

def model (x : Fields) : SailM Unit :=
  multiplePostStoreModel x.rt x.rn x.rm x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multiplePostStoreProg x.rt x.rn x.rm x.size x.q (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 12 4 = (x.opHigh +++ 1#1 +++ x.opLow) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE02000#32 = 0x0C802000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
      x.rt x.rn x.size (x.opHigh +++ 1#1 +++ x.opLow) x.rm 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s :=
  decodePostStore_eq x.rt x.rn x.size (x.opHigh +++ 1#1 +++ x.opLow) x.rm x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 2 < segs.length := by change 2 < 9; decide
  let arm := List.get segs[2] ⟨3, by change 3 < 34; decide⟩
  have hwin : segs[2].find? (fun entry => entry.route.see == 517) = some arm := rfl
  have hcert : certifiedSegment catalog 2 form.mask form.value none 517 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 2 hseg none 517 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 16 5) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_rm, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [] :=
  bti_eod_run decode_eq
    (fun x s ready => multiplePostStore_run x.rt x.rn x.rm x.size x.q (operands x) s ready)

end St1MultiplePost

namespace St2MultiplePost

abbrev form : Form :=
  Form.st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 100#9 +++ x.rm +++ 8#4 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat 8#4 x.size x.q

def model (x : Fields) : SailM Unit :=
  multiplePostStoreModel x.rt x.rn x.rm x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multiplePostStoreProg x.rt x.rn x.rm x.size x.q (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 12 4 = 8#4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE0F000#32 = 0x0C808000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
      x.rt x.rn x.size 8#4 x.rm 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s :=
  decodePostStore_eq x.rt x.rn x.size 8#4 x.rm x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 2 < segs.length := by change 2 < 9; decide
  let arm := List.get segs[2] ⟨5, by change 5 < 34; decide⟩
  have hwin : segs[2].find? (fun entry => entry.route.see == 519) = some arm := rfl
  have hcert : certifiedSegment catalog 2 form.mask form.value none 519 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 2 hseg none 519 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 16 5) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_rm, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [] :=
  bti_eod_run decode_eq
    (fun x s ready => multiplePostStore_run x.rt x.rn x.rm x.size x.q (operands x) s ready)

end St2MultiplePost

namespace St3MultiplePost

abbrev form : Form :=
  Form.st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 100#9 +++ x.rm +++ 4#4 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat 4#4 x.size x.q

def model (x : Fields) : SailM Unit :=
  multiplePostStoreModel x.rt x.rn x.rm x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multiplePostStoreProg x.rt x.rn x.rm x.size x.q (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 12 4 = 4#4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE0F000#32 = 0x0C804000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
      x.rt x.rn x.size 4#4 x.rm 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s :=
  decodePostStore_eq x.rt x.rn x.size 4#4 x.rm x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 2 < segs.length := by change 2 < 9; decide
  let arm := List.get segs[2] ⟨7, by change 7 < 34; decide⟩
  have hwin : segs[2].find? (fun entry => entry.route.see == 521) = some arm := rfl
  have hcert : certifiedSegment catalog 2 form.mask form.value none 521 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 2 hseg none 521 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 16 5) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_rm, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [] :=
  bti_eod_run decode_eq
    (fun x s ready => multiplePostStore_run x.rt x.rn x.rm x.size x.q (operands x) s ready)

end St3MultiplePost

namespace St4MultiplePost

abbrev form : Form :=
  Form.st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 100#9 +++ x.rm +++ 0#4 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat 0#4 x.size x.q

def model (x : Fields) : SailM Unit :=
  multiplePostStoreModel x.rt x.rn x.rm x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multiplePostStoreProg x.rt x.rn x.rm x.size x.q (operands x)

private theorem field_rt (x : Fields) : fld (encode x) 0 5 = x.rt := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rn (x : Fields) : fld (encode x) 5 5 = x.rn := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_size (x : Fields) : fld (encode x) 10 2 = x.size := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 2 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 12 4 = 0#4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 4 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_rm (x : Fields) : fld (encode x) 16 5 = x.rm := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 5 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_L (x : Fields) : fld (encode x) 22 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_q (x : Fields) : fld (encode x) 30 1 = x.q := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

theorem encode_mask (x : Fields) : encode x &&& form.mask = form.value := by
  show encode x &&& 0xBFE0F000#32 = 0x0C800000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
      x.rt x.rn x.size 0#4 x.rm 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s :=
  decodePostStore_eq x.rt x.rn x.size 0#4 x.rm x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 2 < segs.length := by change 2 < 9; decide
  let arm := List.get segs[2] ⟨9, by change 9 < 34; decide⟩
  have hwin : segs[2].find? (fun entry => entry.route.see == 523) = some arm := rfl
  have hcert : certifiedSegment catalog 2 form.mask form.value none 523 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 2 hseg none 523 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 16 5) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_rm, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [] :=
  bti_eod_run decode_eq
    (fun x s ready => multiplePostStore_run x.rt x.rn x.rm x.size x.q (operands x) s ready)

end St4MultiplePost

end IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultPost
