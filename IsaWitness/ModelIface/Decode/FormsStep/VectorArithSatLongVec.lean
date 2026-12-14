/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatLongKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-! # `FormsStep` for `VectorArithmetic` (`VectorArithSatLongVec`; D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatLongKernel
open SaturatingLong
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatLongVec

private theorem feature_run (f : Feature) (s : State) :
    IsFeatureImplemented f s = .ok (featureAt s.regs f) s := rfl

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]


namespace SqdmullScalar

structure Fields where
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected (x : Fields) : Option (Selected (8 <<< x.size.toNat) false) :=
  (selectScalar x.size).map (fun g => ⟨g, ⟨x.rm.toNat, x.rm.isLt⟩⟩)

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => LongMul.model c.geometry c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (LongMul.sites c.geometry) (dst x) (LongMul.value c.geometry c.source
      (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.geometry.output.legal (LongMul.model_run c.geometry c.source (dst x)
        (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd
      x.rd x.rn x.rm x.size s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [] s) := by
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have idxWidth (h : BitVec 1) :
      Sail.Int.toNatChecked (if h == 1#1 then 128 else 64) = dataSize (h == 1#1) := by
    rcases bit1_cases h with rfl | rfl <;> rfl
  rcases x with ⟨size, rm, rn, rd⟩
  have size0 : (0#2).toNat = 0 := rfl
  have size1 : (1#2).toNat = 1 := rfl
  have size2 : (2#2).toNat = 2 := rfl
  have size3 : (3#2).toNat = 3 := rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
  [decode_sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd,
        model, selected, selectScalar, selectVector,
      selectIndexScalar, selectIndexVector, size0, size1, size2, size3, Geometry.bits,
          Geometry.lanes, Geometry.high,
      LongMul.model, dst, src, idxWidth, dataSize, Option.map, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqdmullScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd
        s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd =
      Form.value
  Form.sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
  Form.sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd)
          r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rm, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rm, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
  Form.sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd)
          []))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨10, by change 10 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change
      decode_sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_sisd
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) _ = _

  rw [hsize, hrm, hrn, hrd]
  exact decodeFields ⟨size, rm, rn, rd⟩ _

end SqdmullScalar

namespace SqdmullVector

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected (x : Fields) : Option (Selected (64) false) :=
  (selectVector x.size (x.q == 1#1)).map (fun g => ⟨g, ⟨x.rm.toNat, x.rm.isLt⟩⟩)

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => LongMul.model c.geometry c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (LongMul.sites c.geometry) (dst x) (LongMul.value c.geometry c.source
      (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.geometry.output.legal (LongMul.model_run c.geometry c.source (dst x)
        (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd
      x.rd x.rn x.rm x.size x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [] s) := by
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have idxWidth (h : BitVec 1) :
      Sail.Int.toNatChecked (if h == 1#1 then 128 else 64) = dataSize (h == 1#1) := by
    rcases bit1_cases h with rfl | rfl <;> rfl
  rcases x with ⟨q, size, rm, rn, rd⟩
  have size0 : (0#2).toNat = 0 := rfl
  have size1 : (1#2).toNat = 1 := rfl
  have size2 : (2#2).toNat = 2 := rfl
  have size3 : (3#2).toNat = 3 := rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
  [decode_sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd,
        model, selected, selectScalar, selectVector,
      selectIndexScalar, selectIndexVector, size0, size1, size2, size3, Geometry.bits,
          Geometry.lanes, Geometry.high,
      LongMul.model, dst, src, idxWidth, dataSize, Option.map, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqdmullVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd
        s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd =
      Form.value
  Form.sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
  Form.sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd)
          r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rm, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rm, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
  Form.sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd)
          []))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨11, by change 11 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change
      decode_sqdmull_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_double_simd
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 30 1) _ = _

  rw [hq, hsize, hrm, hrn, hrd]
  exact decodeFields ⟨q, size, rm, rn, rd⟩ _

end SqdmullVector

namespace SqdmlalScalar

structure Fields where
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected (x : Fields) : Option (Selected (8 <<< x.size.toNat) false) :=
  (selectScalar x.size).map (fun g => ⟨g, ⟨x.rm.toNat, x.rm.isLt⟩⟩)

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => LongMulAcc.model c.geometry false c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (LongMulAcc.sites c.geometry) (dst x)
      (LongMulAcc.value c.geometry false c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.geometry.output.legal (LongMulAcc.model_run c.geometry false c.source
        (dst x) (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd
      x.rd x.rn 0#1 x.rm x.size s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [] s) := by
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have idxWidth (h : BitVec 1) :
      Sail.Int.toNatChecked (if h == 1#1 then 128 else 64) = dataSize (h == 1#1) := by
    rcases bit1_cases h with rfl | rfl <;> rfl
  rcases x with ⟨size, rm, rn, rd⟩
  have size0 : (0#2).toNat = 0 := rfl
  have size1 : (1#2).toNat = 1 := rfl
  have size2 : (2#2).toNat = 2 := rfl
  have size3 : (3#2).toNat = 3 := rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
  [decode_sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd,
        model, selected, selectScalar, selectVector,
      selectIndexScalar, selectIndexVector, size0, size1, size2, size3, Geometry.bits,
          Geometry.lanes, Geometry.high,
      LongMulAcc.model, dst, src, idxWidth, dataSize, Option.map, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqdmlalScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd =
      Form.value
          Form.sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd)
          r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rm, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rm, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
          Form.sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd)
          []))
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨32, by change 32 < 34; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 11 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd
    (fld word 0 5) (fld word 5 5) (fld word 13 1) (fld word 16 5) (fld word 22 2) _ = _
  have fixed13 : fld word 13 1 = 0#1 :=
    (sliceOfMask (lo := 13) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hrm, hrn, hrd, fixed13]
  exact decodeFields ⟨size, rm, rn, rd⟩ _

end SqdmlalScalar

namespace SqdmlalVector

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected (x : Fields) : Option (Selected (64) false) :=
  (selectVector x.size (x.q == 1#1)).map (fun g => ⟨g, ⟨x.rm.toNat, x.rm.isLt⟩⟩)

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => LongMulAcc.model c.geometry false c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (LongMulAcc.sites c.geometry) (dst x)
      (LongMulAcc.value c.geometry false c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.geometry.output.legal (LongMulAcc.model_run c.geometry false c.source
        (dst x) (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd
      x.rd x.rn 0#1 x.rm x.size x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [] s) := by
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have idxWidth (h : BitVec 1) :
      Sail.Int.toNatChecked (if h == 1#1 then 128 else 64) = dataSize (h == 1#1) := by
    rcases bit1_cases h with rfl | rfl <;> rfl
  rcases x with ⟨q, size, rm, rn, rd⟩
  have size0 : (0#2).toNat = 0 := rfl
  have size1 : (1#2).toNat = 1 := rfl
  have size2 : (2#2).toNat = 2 := rfl
  have size3 : (3#2).toNat = 3 := rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
  [decode_sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd,
        model, selected, selectScalar, selectVector,
      selectIndexScalar, selectIndexVector, size0, size1, size2, size3, Geometry.bits,
          Geometry.lanes, Geometry.high,
      LongMulAcc.model, dst, src, idxWidth, dataSize, Option.map, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqdmlalVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd =
      Form.value
          Form.sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd)
          r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rm, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rm, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
          Form.sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd)
          []))
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨33, by change 33 < 34; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 11 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqdmlal_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd
    (fld word 0 5) (fld word 5 5) (fld word 13 1) (fld word 16 5) (fld word 22 2)
        (fld word 30 1) _ = _
  have fixed13 : fld word 13 1 = 0#1 :=
    (sliceOfMask (lo := 13) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hrm, hrn, hrd, fixed13]
  exact decodeFields ⟨q, size, rm, rn, rd⟩ _

end SqdmlalVector

namespace SqdmlslScalar

structure Fields where
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected (x : Fields) : Option (Selected (8 <<< x.size.toNat) false) :=
  (selectScalar x.size).map (fun g => ⟨g, ⟨x.rm.toNat, x.rm.isLt⟩⟩)

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => LongMulAcc.model c.geometry true c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (LongMulAcc.sites c.geometry) (dst x)
      (LongMulAcc.value c.geometry true c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.geometry.output.legal (LongMulAcc.model_run c.geometry true c.source
        (dst x) (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd
      x.rd x.rn 1#1 x.rm x.size s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [] s) := by
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have idxWidth (h : BitVec 1) :
      Sail.Int.toNatChecked (if h == 1#1 then 128 else 64) = dataSize (h == 1#1) := by
    rcases bit1_cases h with rfl | rfl <;> rfl
  rcases x with ⟨size, rm, rn, rd⟩
  have size0 : (0#2).toNat = 0 := rfl
  have size1 : (1#2).toNat = 1 := rfl
  have size2 : (2#2).toNat = 2 := rfl
  have size3 : (3#2).toNat = 3 := rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
  [decode_sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd,
        model, selected, selectScalar, selectVector,
      selectIndexScalar, selectIndexVector, size0, size1, size2, size3, Geometry.bits,
          Geometry.lanes, Geometry.high,
      LongMulAcc.model, dst, src, idxWidth, dataSize, Option.map, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqdmlslScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd =
      Form.value
          Form.sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd)
          r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rm, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rm, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
          Form.sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd)
          []))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨0, by change 0 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_sisd
    (fld word 0 5) (fld word 5 5) (fld word 13 1) (fld word 16 5) (fld word 22 2) _ = _
  have fixed13 : fld word 13 1 = 1#1 :=
    (sliceOfMask (lo := 13) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hrm, hrn, hrd, fixed13]
  exact decodeFields ⟨size, rm, rn, rd⟩ _

end SqdmlslScalar

namespace SqdmlslVector

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected (x : Fields) : Option (Selected (64) false) :=
  (selectVector x.size (x.q == 1#1)).map (fun g => ⟨g, ⟨x.rm.toNat, x.rm.isLt⟩⟩)

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => LongMulAcc.model c.geometry true c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (LongMulAcc.sites c.geometry) (dst x)
      (LongMulAcc.value c.geometry true c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.geometry.output.legal (LongMulAcc.model_run c.geometry true c.source
        (dst x) (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd
      x.rd x.rn 1#1 x.rm x.size x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [] s) := by
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have idxWidth (h : BitVec 1) :
      Sail.Int.toNatChecked (if h == 1#1 then 128 else 64) = dataSize (h == 1#1) := by
    rcases bit1_cases h with rfl | rfl <;> rfl
  rcases x with ⟨q, size, rm, rn, rd⟩
  have size0 : (0#2).toNat = 0 := rfl
  have size1 : (1#2).toNat = 1 := rfl
  have size2 : (2#2).toNat = 2 := rfl
  have size3 : (3#2).toNat = 3 := rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
  [decode_sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd,
        model, selected, selectScalar, selectVector,
      selectIndexScalar, selectIndexVector, size0, size1, size2, size3, Geometry.bits,
          Geometry.lanes, Geometry.high,
      LongMulAcc.model, dst, src, idxWidth, dataSize, Option.map, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqdmlslVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd =
      Form.value
          Form.sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd)
          r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rm, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rm, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
          Form.sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd)
          []))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨1, by change 1 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqdmlsl_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_disparate_mul_dmacc_simd
    (fld word 0 5) (fld word 5 5) (fld word 13 1) (fld word 16 5) (fld word 22 2)
        (fld word 30 1) _ = _
  have fixed13 : fld word 13 1 = 1#1 :=
    (sliceOfMask (lo := 13) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hrm, hrn, hrd, fixed13]
  exact decodeFields ⟨q, size, rm, rn, rd⟩ _

end SqdmlslVector

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatLongVec
