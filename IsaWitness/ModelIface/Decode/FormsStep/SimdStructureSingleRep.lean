/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleDecode

/-! # `FormsStep` SIMD single-structure replicate forms (D1005 / D1006) -/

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

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleRep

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

namespace Ld1Replicate

abbrev form : Form :=
  Form.ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 54284#18 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true 3#2 x.size 0#1 x.q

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

private theorem field_s (x : Fields) : fld (encode x) 12 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (3#2 +++ 0#1) := by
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
  show encode x &&& 0xBFFFF000#32 = 0x0D40C000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb
      x.rt x.rn x.size 0#1 (3#2 +++ 0#1) 0#1 0#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [7, 4340] s) :=
  decodeSingleNoWb_eq 4340 "sail-inputs/15-instrs64.sail:23019.48-23019.49" x.rt x.rn x.size 0#1 3#2
    0#1 0#1 0#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [7, 4340] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨4, by change 4 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 486) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value (some 484) 486 = true := by
    decide +kernel
  have hlow : FromFloor (some 484) (Register.SEE.get s.regs) := fun _ hk => by
    cases hk; exact ready.seeGe _ rfl
  have hroute := decodeCertified (real := real) pc s 1 hseg (some 484) 486 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld1r_advsimd_aarch64_instrs_memory_vector_single_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 1) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_o2, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7, 4340] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 1 true x.rt x.rn none (operands x) s ready)

end Ld1Replicate

namespace Ld1ReplicatePost

abbrev form : Form :=
  Form.ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 110#9 +++ x.rm +++ 12#4 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true 3#2 x.size 0#1 x.q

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

private theorem field_s (x : Fields) : fld (encode x) 12 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (3#2 +++ 0#1) := by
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
  show encode x &&& 0xBFE0F000#32 = 0x0DC0C000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc
      x.rt x.rn x.size 0#1 (3#2 +++ 0#1) x.rm 0#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [4341] s) :=
  decodeSinglePost_eq 4341 "sail-inputs/15-instrs64.sail:23089.48-23089.49" x.rt x.rn x.size 0#1 3#2
    0#1 x.rm 0#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [4341] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨5, by change 5 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 487) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value (some 485) 487 = true := by
    decide +kernel
  have hlow : FromFloor (some 485) (Register.SEE.get s.regs) := fun _ hk => by
    cases hk; exact ready.seeGe _ rfl
  have hroute := decodeCertified (real := real) pc s 1 hseg (some 485) 487 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld1r_advsimd_aarch64_instrs_memory_vector_single_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 5) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_rm, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [4341] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 1 true x.rt x.rn (some x.rm) (operands x) s ready)

end Ld1ReplicatePost

namespace Ld2Replicate

abbrev form : Form :=
  Form.ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 54796#18 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true 3#2 x.size 0#1 x.q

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

private theorem field_s (x : Fields) : fld (encode x) 12 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (3#2 +++ 0#1) := by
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
  show encode x &&& 0xBFFFF000#32 = 0x0D60C000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb
      x.rt x.rn x.size 0#1 (3#2 +++ 0#1) 0#1 1#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [7, 4344] s) :=
  decodeSingleNoWb_eq 4344 "sail-inputs/15-instrs64.sail:23299.48-23299.49" x.rt x.rn x.size 0#1 3#2
    0#1 0#1 1#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [7, 4344] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨8, by change 8 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 490) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value (some 488) 490 = true := by
    decide +kernel
  have hlow : FromFloor (some 488) (Register.SEE.get s.regs) := fun _ hk => by
    cases hk; exact ready.seeGe _ rfl
  have hroute := decodeCertified (real := real) pc s 1 hseg (some 488) 490 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld2r_advsimd_aarch64_instrs_memory_vector_single_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 1) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_o2, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7, 4344] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 2 true x.rt x.rn none (operands x) s ready)

end Ld2Replicate

namespace Ld2ReplicatePost

abbrev form : Form :=
  Form.ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 111#9 +++ x.rm +++ 12#4 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true 3#2 x.size 0#1 x.q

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

private theorem field_s (x : Fields) : fld (encode x) 12 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (3#2 +++ 0#1) := by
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
  show encode x &&& 0xBFE0F000#32 = 0x0DE0C000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc
      x.rt x.rn x.size 0#1 (3#2 +++ 0#1) x.rm 1#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [4345] s) :=
  decodeSinglePost_eq 4345 "sail-inputs/15-instrs64.sail:23369.48-23369.49" x.rt x.rn x.size 0#1 3#2
    0#1 x.rm 1#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [4345] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨9, by change 9 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 491) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value (some 489) 491 = true := by
    decide +kernel
  have hlow : FromFloor (some 489) (Register.SEE.get s.regs) := fun _ hk => by
    cases hk; exact ready.seeGe _ rfl
  have hroute := decodeCertified (real := real) pc s 1 hseg (some 489) 491 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld2r_advsimd_aarch64_instrs_memory_vector_single_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 5) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_rm, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [4345] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 2 true x.rt x.rn (some x.rm) (operands x) s ready)

end Ld2ReplicatePost

namespace Ld3Replicate

abbrev form : Form :=
  Form.ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 54286#18 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true 3#2 x.size 0#1 x.q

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

private theorem field_s (x : Fields) : fld (encode x) 12 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (3#2 +++ 1#1) := by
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
  show encode x &&& 0xBFFFF000#32 = 0x0D40E000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb
      x.rt x.rn x.size 0#1 (3#2 +++ 1#1) 0#1 0#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [7, 4348] s) :=
  decodeSingleNoWb_eq 4348 "sail-inputs/15-instrs64.sail:23579.48-23579.49" x.rt x.rn x.size 0#1 3#2
    1#1 0#1 0#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [7, 4348] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨12, by change 12 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 494) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value (some 492) 494 = true := by
    decide +kernel
  have hlow : FromFloor (some 492) (Register.SEE.get s.regs) := fun _ hk => by
    cases hk; exact ready.seeGe _ rfl
  have hroute := decodeCertified (real := real) pc s 1 hseg (some 492) 494 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld3r_advsimd_aarch64_instrs_memory_vector_single_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 1) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_o2, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7, 4348] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 3 true x.rt x.rn none (operands x) s ready)

end Ld3Replicate

namespace Ld3ReplicatePost

abbrev form : Form :=
  Form.ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 110#9 +++ x.rm +++ 14#4 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true 3#2 x.size 0#1 x.q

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

private theorem field_s (x : Fields) : fld (encode x) 12 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (3#2 +++ 1#1) := by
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
  show encode x &&& 0xBFE0F000#32 = 0x0DC0E000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc
      x.rt x.rn x.size 0#1 (3#2 +++ 1#1) x.rm 0#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [4349] s) :=
  decodeSinglePost_eq 4349 "sail-inputs/15-instrs64.sail:23649.48-23649.49" x.rt x.rn x.size 0#1 3#2
    1#1 x.rm 0#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [4349] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨13, by change 13 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 495) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value (some 493) 495 = true := by
    decide +kernel
  have hlow : FromFloor (some 493) (Register.SEE.get s.regs) := fun _ hk => by
    cases hk; exact ready.seeGe _ rfl
  have hroute := decodeCertified (real := real) pc s 1 hseg (some 493) 495 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld3r_advsimd_aarch64_instrs_memory_vector_single_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 5) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_rm, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [4349] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 3 true x.rt x.rn (some x.rm) (operands x) s ready)

end Ld3ReplicatePost

namespace Ld4Replicate

abbrev form : Form :=
  Form.ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 54798#18 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true 3#2 x.size 0#1 x.q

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

private theorem field_s (x : Fields) : fld (encode x) 12 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (3#2 +++ 1#1) := by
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
  show encode x &&& 0xBFFFF000#32 = 0x0D60E000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb
      x.rt x.rn x.size 0#1 (3#2 +++ 1#1) 0#1 1#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [7, 4352] s) :=
  decodeSingleNoWb_eq 4352 "sail-inputs/15-instrs64.sail:23859.48-23859.49" x.rt x.rn x.size 0#1 3#2
    1#1 0#1 1#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [7, 4352] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨16, by change 16 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 498) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value (some 496) 498 = true := by
    decide +kernel
  have hlow : FromFloor (some 496) (Register.SEE.get s.regs) := fun _ hk => by
    cases hk; exact ready.seeGe _ rfl
  have hroute := decodeCertified (real := real) pc s 1 hseg (some 496) 498 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld4r_advsimd_aarch64_instrs_memory_vector_single_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 1) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_o2, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7, 4352] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 4 true x.rt x.rn none (operands x) s ready)

end Ld4Replicate

namespace Ld4ReplicatePost

abbrev form : Form :=
  Form.ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc

structure Fields where
  q : BitVec 1
  rm : BitVec 5
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 111#9 +++ x.rm +++ 14#4 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option (SingleStructureFormat true) :=
  singleStructureFormat true 3#2 x.size 0#1 x.q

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

private theorem field_s (x : Fields) : fld (encode x) 12 1 = 0#1 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [fld, BitVec.slice, encode, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  iterate 1 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem field_opc (x : Fields) : fld (encode x) 13 3 = (3#2 +++ 1#1) := by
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
  show encode x &&& 0xBFE0F000#32 = 0x0DE0E000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc
      x.rt x.rn x.size 0#1 (3#2 +++ 1#1) x.rm 1#1 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
        (BtiStep.bumpsState [4353] s) :=
  decodeSinglePost_eq 4353 "sail-inputs/15-instrs64.sail:23929.48-23929.49" x.rt x.rn x.size 0#1 3#2
    1#1 x.rm 1#1 1#1 x.q s

private theorem decode_eq : RangedBtiStep.DecodeEq encode model form [4353] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨17, by change 17 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 499) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value (some 497) 499 = true := by
    decide +kernel
  have hlow : FromFloor (some 497) (Register.SEE.get s.regs) := fun _ hk => by
    cases hk; exact ready.seeGe _ rfl
  have hroute := decodeCertified (real := real) pc s 1 hseg (some 497) 499 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow ready.seeLt hcert hwin
  rw [hroute]
  change decode_ld4r_advsimd_aarch64_instrs_memory_vector_single_post_inc
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2) (fld (encode x) 12 1)
    (fld (encode x) 13 3) (fld (encode x) 16 5) (fld (encode x) 21 1) (fld (encode x) 22 1)
    (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_s, field_opc, field_rm, field_R, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [4353] :=
  ranged_bti_eod_run decode_eq
    (fun x s ready => singleModelN_run 4 true x.rt x.rn (some x.rm) (operands x) s ready)

end Ld4ReplicatePost

end IsaWitness.ModelIface.Decode.FormsStep.SimdStructureSingleRep
