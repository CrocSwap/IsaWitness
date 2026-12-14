/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleDecode

/-! # `FormsStep` SIMD single-structure lane no-writeback forms (D1005 / D1006) -/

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

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleLaneNoWb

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

namespace Ld1Lane

abbrev form : Form :=
  Form.ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb

structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 3392#14 +++ x.scale +++ 0#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 1 true x.rt x.rn none (operands x)

def program (x : Fields) : Prog :=
  singleProgN 1 true x.rt x.rn none (operands x)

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

private theorem field_o2 (x : Fields) : fld (encode x) 16 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBFFF2000#32 = 0x0D400000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
      x.rt x.rn x.size x.s (x.scale +++ 0#1) 0#1 0#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [7, 4338] s) :=
  decodeSingleNoWb_eq 4338 "sail-inputs/15-instrs64.sail:22879.48-22879.49"
    x.rt x.rn x.size x.s x.scale
    0#1 0#1 0#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [7, 4338] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨2, by change 2 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 484) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 484 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 484 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 1) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_o2, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7, 4338] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 1 true x.rt x.rn none (operands x) s ready)

end Ld1Lane

namespace Ld2Lane

abbrev form : Form :=
  Form.ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb

structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 3424#14 +++ x.scale +++ 0#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 2 true x.rt x.rn none (operands x)

def program (x : Fields) : Prog :=
  singleProgN 2 true x.rt x.rn none (operands x)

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

private theorem field_o2 (x : Fields) : fld (encode x) 16 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBFFF2000#32 = 0x0D600000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
      x.rt x.rn x.size x.s (x.scale +++ 0#1) 0#1 1#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [7, 4342] s) :=
  decodeSingleNoWb_eq 4342 "sail-inputs/15-instrs64.sail:23159.48-23159.49"
    x.rt x.rn x.size x.s x.scale
    0#1 0#1 1#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [7, 4342] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨6, by change 6 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 488) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 488 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 488 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 1) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_o2, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7, 4342] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 2 true x.rt x.rn none (operands x) s ready)

end Ld2Lane

namespace Ld3Lane

abbrev form : Form :=
  Form.ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb

structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 3392#14 +++ x.scale +++ 1#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 3 true x.rt x.rn none (operands x)

def program (x : Fields) : Prog :=
  singleProgN 3 true x.rt x.rn none (operands x)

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

private theorem field_o2 (x : Fields) : fld (encode x) 16 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBFFF2000#32 = 0x0D402000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
      x.rt x.rn x.size x.s (x.scale +++ 1#1) 0#1 0#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [7, 4346] s) :=
  decodeSingleNoWb_eq 4346 "sail-inputs/15-instrs64.sail:23439.48-23439.49"
    x.rt x.rn x.size x.s x.scale
    1#1 0#1 0#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [7, 4346] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨10, by change 10 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 492) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 492 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 492 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 1) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_o2, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7, 4346] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 3 true x.rt x.rn none (operands x) s ready)

end Ld3Lane

namespace Ld4Lane

abbrev form : Form :=
  Form.ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb

structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 3424#14 +++ x.scale +++ 1#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 4 true x.rt x.rn none (operands x)

def program (x : Fields) : Prog :=
  singleProgN 4 true x.rt x.rn none (operands x)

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

private theorem field_o2 (x : Fields) : fld (encode x) 16 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBFFF2000#32 = 0x0D602000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
      x.rt x.rn x.size x.s (x.scale +++ 1#1) 0#1 1#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [7, 4350] s) :=
  decodeSingleNoWb_eq 4350 "sail-inputs/15-instrs64.sail:23719.48-23719.49"
    x.rt x.rn x.size x.s x.scale
    1#1 0#1 1#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [7, 4350] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨14, by change 14 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 496) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 496 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 496 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 1) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_o2, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7, 4350] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 4 true x.rt x.rn none (operands x) s ready)

end Ld4Lane

namespace St1Lane

abbrev form : Form :=
  Form.st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb

structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 3328#14 +++ x.scale +++ 0#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat false) :=
  singleStructureFormat false x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 1 false x.rt x.rn none (operands x)

def program (x : Fields) : Prog :=
  singleProgN 1 false x.rt x.rn none (operands x)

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

private theorem field_o2 (x : Fields) : fld (encode x) 16 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBFFF2000#32 = 0x0D000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
      x.rt x.rn x.size x.s (x.scale +++ 0#1) 0#1 0#1 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [7, 4354] s) :=
  decodeSingleNoWb_eq 4354 "sail-inputs/15-instrs64.sail:23999.48-23999.49"
    x.rt x.rn x.size x.s x.scale
    0#1 0#1 0#1 0#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [7, 4354] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨18, by change 18 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 500) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 500 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 500 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_st1_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 1) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_o2, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7, 4354] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 1 false x.rt x.rn none (operands x) s ready)

end St1Lane

namespace St2Lane

abbrev form : Form :=
  Form.st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb

structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 3360#14 +++ x.scale +++ 0#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat false) :=
  singleStructureFormat false x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 2 false x.rt x.rn none (operands x)

def program (x : Fields) : Prog :=
  singleProgN 2 false x.rt x.rn none (operands x)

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

private theorem field_o2 (x : Fields) : fld (encode x) 16 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBFFF2000#32 = 0x0D200000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
      x.rt x.rn x.size x.s (x.scale +++ 0#1) 0#1 1#1 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [7, 4356] s) :=
  decodeSingleNoWb_eq 4356 "sail-inputs/15-instrs64.sail:24139.48-24139.49"
    x.rt x.rn x.size x.s x.scale
    0#1 0#1 1#1 0#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [7, 4356] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨20, by change 20 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 502) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 502 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 502 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_st2_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 1) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_o2, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7, 4356] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 2 false x.rt x.rn none (operands x) s ready)

end St2Lane

namespace St3Lane

abbrev form : Form :=
  Form.st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb

structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 3328#14 +++ x.scale +++ 1#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat false) :=
  singleStructureFormat false x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 3 false x.rt x.rn none (operands x)

def program (x : Fields) : Prog :=
  singleProgN 3 false x.rt x.rn none (operands x)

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

private theorem field_o2 (x : Fields) : fld (encode x) 16 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBFFF2000#32 = 0x0D002000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
      x.rt x.rn x.size x.s (x.scale +++ 1#1) 0#1 0#1 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [7, 4358] s) :=
  decodeSingleNoWb_eq 4358 "sail-inputs/15-instrs64.sail:24279.48-24279.49"
    x.rt x.rn x.size x.s x.scale
    1#1 0#1 0#1 0#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [7, 4358] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨22, by change 22 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 504) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 504 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 504 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_st3_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 1) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_o2, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7, 4358] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 3 false x.rt x.rn none (operands x) s ready)

end St3Lane

namespace St4Lane

abbrev form : Form :=
  Form.st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb

structure Fields where
  q : BitVec 1
  scale : BitVec 2
  s : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 3360#14 +++ x.scale +++ 1#1 +++ x.s +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat false) :=
  singleStructureFormat false x.scale x.size x.s x.q

def model (x : Fields) : SailM Unit :=
  singleModelN 4 false x.rt x.rn none (operands x)

def program (x : Fields) : Prog :=
  singleProgN 4 false x.rt x.rn none (operands x)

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

private theorem field_o2 (x : Fields) : fld (encode x) 16 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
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
  show encode x &&& 0xBFFF2000#32 = 0x0D202000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
      x.rt x.rn x.size x.s (x.scale +++ 1#1) 0#1 1#1 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [7, 4360] s) :=
  decodeSingleNoWb_eq 4360 "sail-inputs/15-instrs64.sail:24419.48-24419.49"
    x.rt x.rn x.size x.s x.scale
    1#1 0#1 1#1 0#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [7, 4360] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨24, by change 24 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 506) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 506 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 506 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_st4_advsimd_sngl_aarch64_instrs_memory_vector_single_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 1) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_o2, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7, 4360] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 4 false x.rt x.rn none (operands x) s ready)

end St4Lane

end IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleLaneNoWb
