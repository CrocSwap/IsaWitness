/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultKit

/-! # `FormsStep` SIMD multiple-structure no-writeback forms (D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.BtiStep
open IsaWitness.Std.MemStep IsaWitness.Std.LdstKit
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.LdstSegments IsaWitness.ModelIface.Decode.LdstRouting
open IsaWitness.ModelIface.Decode.FormsStep.LoadStoreOrderedKit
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

namespace IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultNoWb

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


private abbrev RawStructureExec :=
  Nat → Int → Nat → Int → MemOp → Nat → Bool → Nat → Nat → Nat → Bool → Bool → SailM Unit

private noncomputable def rawStructureModel (exec : RawStructureExec) (load : Bool)
    (rt rn : BitVec 5) (size : BitVec 2) (q : BitVec 1) (shape : Option StructureShape)
    (unused : Int) : SailM Unit :=
  match shape with
  | none => sailThrow (.Error_Undefined ())
  | some shp =>
    let sz := memorySize q size
    exec sz.bits sz.elements sz.lane.bits unused (structureOp load) rn.toNat false
      shp.repeats shp.registers rt.toNat (rn.toNat != 31) false

private noncomputable def sourceDecode (exec : RawStructureExec) (Rt Rn : BitVec 5)
    (size : BitVec 2) (opcode : BitVec 4) (L Q : BitVec 1) : SailM Unit := do
  let t : Int := (BitVec.toNat Rt)
  let n : Int := (BitVec.toNat Rn)
  let m ← (( do (__UNKNOWN_integer ()) ) : SailM Int )
  let wback : Bool := false
  let nontemporal : Bool := false
  let tagchecked : Bool := (wback || (n != 31))
  let memop : MemOp :=
    if ((L == 1#1) : Bool) then MemOp.MemOp_LOAD else MemOp.MemOp_STORE
  let datasize : Int := if ((Q == 1#1) : Bool) then 128 else 64
  let esize : Int := (Int.shiftl 8 (BitVec.toNat size))
  let elements : Int :=
    (Int.ediv (Sail.Int.toNatChecked (datasize)) (Sail.Int.toNatChecked (esize)))
  let rpt : Int := 1
  let selem : Int := 1
  let (rpt, selem) ← (( do
    match opcode with
    | 0b0000 => (let rpt : Int := 1; let selem : Int := 4; (pure ((rpt, selem))))
    | 0b0010 => (let rpt : Int := 4; let selem : Int := 1; (pure ((rpt, selem))))
    | 0b0100 => (let rpt : Int := 1; let selem : Int := 3; (pure ((rpt, selem))))
    | 0b0110 => (let rpt : Int := 3; let selem : Int := 1; (pure ((rpt, selem))))
    | 0b0111 => (let rpt : Int := 1; let selem : Int := 1; (pure ((rpt, selem))))
    | 0b1000 => (let rpt : Int := 1; let selem : Int := 2; (pure ((rpt, selem))))
    | 0b1010 => (let rpt : Int := 2; let selem : Int := 1; (pure ((rpt, selem))))
    | _ => (do (__ArmCertEndOfDecode ()); sailThrow (.Error_Undefined ())) ) :
      SailM (Int × Int) )
  let selem : Int := selem
  let rpt : Int := rpt
  if ((((size +++ Q) == 0b110#3) && (selem != 1)) : Bool) then
    (do (__ArmCertEndOfDecode ()); sailThrow (.Error_Undefined ()))
  else
    (do
      (__ArmCertEndOfDecode ())
      (exec (Sail.Int.toNatChecked (datasize))
        elements (Sail.Int.toNatChecked (esize)) m memop (Sail.Int.toNatChecked (n)) nontemporal
        (Sail.Int.toNatChecked (rpt)) (Sail.Int.toNatChecked (selem)) (Sail.Int.toNatChecked (t))
        tagchecked wback))

private theorem rawMultiple_eq (load : Bool) (rt rn : BitVec 5) (size : BitVec 2) (q : BitVec 1)
    (shape : Option StructureShape) (unused : Int) :
    rawStructureModel execute_aarch64_instrs_memory_vector_multiple_no_wb load rt rn size q
        shape unused =
      multipleModel load rt rn size q shape := by
  cases shape with
  | none => rfl
  | some shp => exact frozenStructure_eq (memorySize q size) shp load rn (target rt) unused

private theorem bit4_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  have h := x.isLt
  match hx : x.toNat, h with
  | 0, _ => left; exact BitVec.eq_of_toNat_eq hx
  | 1, _ => right; left; exact BitVec.eq_of_toNat_eq hx
  | 2, _ => right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 3, _ => right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 4, _ => right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 5, _ => right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 6, _ => right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 7, _ => right; right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 8, _ =>
    right; right; right; right; right; right; right; right; left; exact BitVec.eq_of_toNat_eq hx
  | 9, _ =>
    right; right; right; right; right; right; right; right; right; left
    exact BitVec.eq_of_toNat_eq hx
  | 10, _ =>
    right; right; right; right; right; right; right; right; right; right; left
    exact BitVec.eq_of_toNat_eq hx
  | 11, _ =>
    right; right; right; right; right; right; right; right; right; right; right; left
    exact BitVec.eq_of_toNat_eq hx
  | 12, _ =>
    right; right; right; right; right; right; right; right; right; right; right; right; left
    exact BitVec.eq_of_toNat_eq hx
  | 13, _ =>
    right; right; right; right; right; right; right; right; right; right; right; right; right
    left; exact BitVec.eq_of_toNat_eq hx
  | 14, _ =>
    right; right; right; right; right; right; right; right; right; right; right; right; right
    right; left; exact BitVec.eq_of_toNat_eq hx
  | 15, _ =>
    right; right; right; right; right; right; right; right; right; right; right; right; right
    right; right; exact BitVec.eq_of_toNat_eq hx
  | _ + 16, h => omega

set_option maxHeartbeats 800000 in
private theorem sourceDecode_eq (exec : RawStructureExec) (rt rn : BitVec 5)
    (size : BitVec 2) (opcode : BitVec 4) (l q : BitVec 1) :
    sourceDecode exec rt rn size opcode l q =
      (do let unused ← __UNKNOWN_integer (); __ArmCertEndOfDecode ();
          rawStructureModel exec (l == 1#1) rt rn size q (multipleFormat opcode size q) unused :
        SailM Unit) := by
  rcases bit4_cases opcode with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit1_cases q with rfl | rfl <;>
    rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only [sourceDecode, rawStructureModel, multipleFormat,
      multipleShape, structureOp, memorySize, memoryLane, StructureSize.bits,
      StructureSize.elements, StructureLaneSize.bits, StructureLaneSize.bytes, Option.bind,
      ArmFull.assert, PreSail.assert, bind_assoc, pure_bind, Bool.true_eq, Bool.false_eq_true,
      Bool.false_or, Bool.true_or, ↓reduceIte, toIndex, tagRN] <;> rfl

private theorem decodeNoWb_eq (rt rn : BitVec 5) (size : BitVec 2) (opcode : BitVec 4)
    (l q : BitVec 1) (s : State) :
    sourceDecode execute_aarch64_instrs_memory_vector_multiple_no_wb rt rn size opcode l q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => multipleModel (l == 1#1) rt rn size q (multipleFormat opcode size q))
        (bumpState 7 s) := by
  rw [sourceDecode_eq]
  simp only [__UNKNOWN_integer, Bind.bind, EStateM.bind, occLabel_run, PreSail.undefined_int_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, rawMultiple_eq]
  rfl

namespace Ld1

abbrev form : Form :=
  Form.ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb

structure Fields where
  q : BitVec 1
  opHigh : BitVec 2
  opLow : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 3136#14 +++ x.opHigh +++ 1#1 +++ x.opLow +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat (x.opHigh +++ 1#1 +++ x.opLow) x.size x.q

def model (x : Fields) : SailM Unit :=
  multipleModel true x.rt x.rn x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multipleProg true x.rt x.rn x.size x.q (operands x)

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
  show encode x &&& 0xBFFF2000#32 = 0x0C402000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
      x.rt x.rn x.size (x.opHigh +++ 1#1 +++ x.opLow) 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (bumpState 7 s) :=
  decodeNoWb_eq x.rt x.rn x.size (x.opHigh +++ 1#1 +++ x.opLow) 1#1 x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [7] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨26, by change 26 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 508) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 508 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 508 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_ld1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7] :=
  bti_eod_run decode_eq
    (fun x s ready => multiple_run true x.rt x.rn x.size x.q (operands x) s ready)

end Ld1

namespace Ld2

abbrev form : Form :=
  Form.ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 50184#18 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat 8#4 x.size x.q

def model (x : Fields) : SailM Unit :=
  multipleModel true x.rt x.rn x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multipleProg true x.rt x.rn x.size x.q (operands x)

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
  show encode x &&& 0xBFFFF000#32 = 0x0C408000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
      x.rt x.rn x.size 8#4 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (bumpState 7 s) :=
  decodeNoWb_eq x.rt x.rn x.size 8#4 1#1 x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [7] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨28, by change 28 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 510) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 510 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 510 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_ld2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7] :=
  bti_eod_run decode_eq
    (fun x s ready => multiple_run true x.rt x.rn x.size x.q (operands x) s ready)

end Ld2

namespace Ld3

abbrev form : Form :=
  Form.ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 50180#18 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat 4#4 x.size x.q

def model (x : Fields) : SailM Unit :=
  multipleModel true x.rt x.rn x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multipleProg true x.rt x.rn x.size x.q (operands x)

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
  show encode x &&& 0xBFFFF000#32 = 0x0C404000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
      x.rt x.rn x.size 4#4 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (bumpState 7 s) :=
  decodeNoWb_eq x.rt x.rn x.size 4#4 1#1 x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [7] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 1 < segs.length := by change 1 < 9; decide
  let arm := List.get segs[1] ⟨30, by change 30 < 32; decide⟩
  have hwin : segs[1].find? (fun entry => entry.route.see == 512) = some arm := rfl
  have hcert : certifiedSegment catalog 1 form.mask form.value none 512 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 1 hseg none 512 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_ld3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7] :=
  bti_eod_run decode_eq
    (fun x s ready => multiple_run true x.rt x.rn x.size x.q (operands x) s ready)

end Ld3

namespace Ld4

abbrev form : Form :=
  Form.ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 50176#18 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat 0#4 x.size x.q

def model (x : Fields) : SailM Unit :=
  multipleModel true x.rt x.rn x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multipleProg true x.rt x.rn x.size x.q (operands x)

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
  show encode x &&& 0xBFFFF000#32 = 0x0C400000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
      x.rt x.rn x.size 0#4 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (bumpState 7 s) :=
  decodeNoWb_eq x.rt x.rn x.size 0#4 1#1 x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [7] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 2 < segs.length := by change 2 < 9; decide
  let arm := List.get segs[2] ⟨0, by change 0 < 34; decide⟩
  have hwin : segs[2].find? (fun entry => entry.route.see == 514) = some arm := rfl
  have hcert : certifiedSegment catalog 2 form.mask form.value none 514 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 2 hseg none 514 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_ld4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7] :=
  bti_eod_run decode_eq
    (fun x s ready => multiple_run true x.rt x.rn x.size x.q (operands x) s ready)

end Ld4

namespace St1

abbrev form : Form :=
  Form.st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb

structure Fields where
  q : BitVec 1
  opHigh : BitVec 2
  opLow : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 3072#14 +++ x.opHigh +++ 1#1 +++ x.opLow +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat (x.opHigh +++ 1#1 +++ x.opLow) x.size x.q

def model (x : Fields) : SailM Unit :=
  multipleModel false x.rt x.rn x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multipleProg false x.rt x.rn x.size x.q (operands x)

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
  show encode x &&& 0xBFFF2000#32 = 0x0C002000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
      x.rt x.rn x.size (x.opHigh +++ 1#1 +++ x.opLow) 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (bumpState 7 s) :=
  decodeNoWb_eq x.rt x.rn x.size (x.opHigh +++ 1#1 +++ x.opLow) 0#1 x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [7] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 2 < segs.length := by change 2 < 9; decide
  let arm := List.get segs[2] ⟨2, by change 2 < 34; decide⟩
  have hwin : segs[2].find? (fun entry => entry.route.see == 516) = some arm := rfl
  have hcert : certifiedSegment catalog 2 form.mask form.value none 516 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 2 hseg none 516 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_st1_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7] :=
  bti_eod_run decode_eq
    (fun x s ready => multiple_run false x.rt x.rn x.size x.q (operands x) s ready)

end St1

namespace St2

abbrev form : Form :=
  Form.st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 49160#18 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat 8#4 x.size x.q

def model (x : Fields) : SailM Unit :=
  multipleModel false x.rt x.rn x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multipleProg false x.rt x.rn x.size x.q (operands x)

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
  show encode x &&& 0xBFFFF000#32 = 0x0C008000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
      x.rt x.rn x.size 8#4 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (bumpState 7 s) :=
  decodeNoWb_eq x.rt x.rn x.size 8#4 0#1 x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [7] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 2 < segs.length := by change 2 < 9; decide
  let arm := List.get segs[2] ⟨4, by change 4 < 34; decide⟩
  have hwin : segs[2].find? (fun entry => entry.route.see == 518) = some arm := rfl
  have hcert : certifiedSegment catalog 2 form.mask form.value none 518 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 2 hseg none 518 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_st2_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7] :=
  bti_eod_run decode_eq
    (fun x s ready => multiple_run false x.rt x.rn x.size x.q (operands x) s ready)

end St2

namespace St3

abbrev form : Form :=
  Form.st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 49156#18 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat 4#4 x.size x.q

def model (x : Fields) : SailM Unit :=
  multipleModel false x.rt x.rn x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multipleProg false x.rt x.rn x.size x.q (operands x)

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
  show encode x &&& 0xBFFFF000#32 = 0x0C004000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
      x.rt x.rn x.size 4#4 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (bumpState 7 s) :=
  decodeNoWb_eq x.rt x.rn x.size 4#4 0#1 x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [7] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 2 < segs.length := by change 2 < 9; decide
  let arm := List.get segs[2] ⟨6, by change 6 < 34; decide⟩
  have hwin : segs[2].find? (fun entry => entry.route.see == 520) = some arm := rfl
  have hcert : certifiedSegment catalog 2 form.mask form.value none 520 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 2 hseg none 520 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_st3_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7] :=
  bti_eod_run decode_eq
    (fun x s ready => multiple_run false x.rt x.rn x.size x.q (operands x) s ready)

end St3

namespace St4

abbrev form : Form :=
  Form.st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rt : BitVec 5

def encode (x : Fields) : BitVec 32 :=
  0#1 +++ x.q +++ 49152#18 +++ x.size +++ x.rn +++ x.rt

def operands (x : Fields) : Option StructureShape :=
  multipleFormat 0#4 x.size x.q

def model (x : Fields) : SailM Unit :=
  multipleModel false x.rt x.rn x.size x.q (operands x)

def program (x : Fields) : Prog :=
  multipleProg false x.rt x.rn x.size x.q (operands x)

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
  show encode x &&& 0xBFFFF000#32 = 0x0C000000#32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [encode, BitVec.getLsbD_and, BitVec.getLsbD_append]
  iterate 32 (rcases i with _ | i; · simp (config := {decide := true}))
  omega

private theorem decodeFields (x : Fields) (s : State) :
    decode_st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
      x.rt x.rn x.size 0#4 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (bumpState 7 s) :=
  decodeNoWb_eq x.rt x.rn x.size 0#4 0#1 x.q s

private theorem decode_eq : DecodeEq encode model form.seeIndex [7] := by
  intro real _ x pc s ready
  have pinned : encode x &&& form.mask = form.value := encode_mask x
  let segs := blocks pc (encode x)
  have hseg : 2 < segs.length := by change 2 < 9; decide
  let arm := List.get segs[2] ⟨8, by change 8 < 34; decide⟩
  have hwin : segs[2].find? (fun entry => entry.route.see == 522) = some arm := rfl
  have hcert : certifiedSegment catalog 2 form.mask form.value none 522 = true := by
    decide +kernel
  have hlow : FromFloor none (Register.SEE.get s.regs) := fun _ h => by cases h
  have hroute := decodeCertified (real := real) pc s 2 hseg none 522 arm pinned
    (LdstRouting.restrictTop pinned (by decide) (by decide)) hlow
    (of_decide_eq_true ready) hcert hwin
  rw [hroute]
  change decode_st4_advsimd_mult_aarch64_instrs_memory_vector_multiple_no_wb
    (fld (encode x) 0 5) (fld (encode x) 5 5) (fld (encode x) 10 2)
    (fld (encode x) 12 4) (fld (encode x) 22 1) (fld (encode x) 30 1) _ = _
  rw [field_rt, field_rn, field_size, field_opc, field_L, field_q]
  exact decodeFields x _

theorem step : EodDecodeEq form encode (fun b x => btiProg b (program x)) [7] :=
  bti_eod_run decode_eq
    (fun x s ready => multiple_run false x.rt x.rn x.size x.q (operands x) s ready)

end St4

end IsaWitness.ModelIface.Decode.FormsStep.SimdStructureMultNoWb
