/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatLongKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-! # `FormsStep` for `VectorArithmetic` (`VectorArithSatLongElt`; D1005 / D1006) -/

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

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatLongElt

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


namespace SqdmullIndexedScalar

structure Fields where
  size : BitVec 2
  l : BitVec 1
  m : BitVec 1
  rm : BitVec 4
  h : BitVec 1
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected (x : Fields) : Option (Selected (8 <<< x.size.toNat) true) :=
  selectIndexScalar x.size x.h x.l x.m x.rm

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => LongMulIndexed.model c.geometry c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (LongMulIndexed.sites c.geometry) (dst x)
      (LongMulIndexed.value c.geometry c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.geometry.output.legal (LongMulIndexed.model_run c.geometry c.source
        (dst x) (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd
      x.rd x.rn x.h x.rm x.m x.l x.size s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [4917,
          4918] s) := by
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have idxWidth (h : BitVec 1) :
      Sail.Int.toNatChecked (if h == 1#1 then 128 else 64) = dataSize (h == 1#1) := by
    rcases bit1_cases h with rfl | rfl <;> rfl
  rcases x with ⟨size, l, m, rm, h, rn, rd⟩
  have size0 : (0#2).toNat = 0 := rfl
  have size1 : (1#2).toNat = 1 := rfl
  have size2 : (2#2).toNat = 2 := rfl
  have size3 : (3#2).toNat = 3 := rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
        [decode_sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd,
        model, selected, selectScalar, selectVector,
      selectIndexScalar, selectIndexVector, size0, size1, size2, size3, Geometry.bits,
          Geometry.lanes, Geometry.high,
      LongMulIndexed.model, dst, src, idxWidth, dataSize, Option.map, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqdmullIndexedScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (l : BitVec 1) (m : BitVec 1) (rm : BitVec 4) (h : BitVec 1)
        (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd =
      Form.value
          Form.sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd)
    (hsize : fld word 22 2 = size)
    (hl : fld word 21 1 = l)
    (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm)
    (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd)
          r)
        [.bInt .SEE] (BtiStep.bumps [4917, 4918] (EodCases.eodW bti (prog ⟨size, l, m, rm, h, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, l, m, rm, h, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
          Form.sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd)
          [4917, 4918]))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨12, by change 12 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 4) (fld word 20 1) (fld word 21 1)
        (fld word 22 2) _ = _

  rw [hsize, hl, hm, hrm, hh, hrn, hrd]
  exact decodeFields ⟨size, l, m, rm, h, rn, rd⟩ _

end SqdmullIndexedScalar

namespace SqdmullIndexedVector

structure Fields where
  q : BitVec 1
  size : BitVec 2
  l : BitVec 1
  m : BitVec 1
  rm : BitVec 4
  h : BitVec 1
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected (x : Fields) : Option (Selected (64) true) :=
  selectIndexVector x.size (x.q == 1#1) x.h x.l x.m x.rm

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => LongMulIndexed.model c.geometry c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (LongMulIndexed.sites c.geometry) (dst x)
      (LongMulIndexed.value c.geometry c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.geometry.output.legal (LongMulIndexed.model_run c.geometry c.source
        (dst x) (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd
      x.rd x.rn x.h x.rm x.m x.l x.size x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [4919,
          4920] s) := by
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have idxWidth (h : BitVec 1) :
      Sail.Int.toNatChecked (if h == 1#1 then 128 else 64) = dataSize (h == 1#1) := by
    rcases bit1_cases h with rfl | rfl <;> rfl
  rcases x with ⟨q, size, l, m, rm, h, rn, rd⟩
  have size0 : (0#2).toNat = 0 := rfl
  have size1 : (1#2).toNat = 1 := rfl
  have size2 : (2#2).toNat = 2 := rfl
  have size3 : (3#2).toNat = 3 := rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
        [decode_sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd,
        model, selected, selectScalar, selectVector,
      selectIndexScalar, selectIndexVector, size0, size1, size2, size3, Geometry.bits,
          Geometry.lanes, Geometry.high,
      LongMulIndexed.model, dst, src, idxWidth, dataSize, Option.map, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqdmullIndexedVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l : BitVec 1) (m : BitVec 1) (rm : BitVec 4) (h : BitVec 1)
        (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd =
      Form.value
          Form.sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hl : fld word 21 1 = l)
    (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm)
    (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd)
          r)
        [.bInt .SEE] (BtiStep.bumps [4919, 4920] (EodCases.eodW bti (prog ⟨q, size, l, m, rm, h,
          rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, l, m, rm, h, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
          Form.sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd)
          [4919, 4920]))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨13, by change 13 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqdmull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_double_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 4) (fld word 20 1) (fld word 21 1)
        (fld word 22 2) (fld word 30 1) _ = _

  rw [hq, hsize, hl, hm, hrm, hh, hrn, hrd]
  exact decodeFields ⟨q, size, l, m, rm, h, rn, rd⟩ _

end SqdmullIndexedVector

namespace SqdmlalIndexedScalar

structure Fields where
  size : BitVec 2
  l : BitVec 1
  m : BitVec 1
  rm : BitVec 4
  h : BitVec 1
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected (x : Fields) : Option (Selected (8 <<< x.size.toNat) true) :=
  selectIndexScalar x.size x.h x.l x.m x.rm

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => LongMulAccIndexed.model c.geometry false c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (LongMulAccIndexed.sites c.geometry) (dst x)
      (LongMulAccIndexed.value c.geometry false c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.geometry.output.legal
        (LongMulAccIndexed.model_run c.geometry false c.source (dst x) (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd
      x.rd x.rn x.h 0#1 x.rm x.m x.l x.size s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [4876,
          4877] s) := by
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have idxWidth (h : BitVec 1) :
      Sail.Int.toNatChecked (if h == 1#1 then 128 else 64) = dataSize (h == 1#1) := by
    rcases bit1_cases h with rfl | rfl <;> rfl
  rcases x with ⟨size, l, m, rm, h, rn, rd⟩
  have size0 : (0#2).toNat = 0 := rfl
  have size1 : (1#2).toNat = 1 := rfl
  have size2 : (2#2).toNat = 2 := rfl
  have size3 : (3#2).toNat = 3 := rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
  [decode_sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd,
        model, selected, selectScalar, selectVector,
      selectIndexScalar, selectIndexVector, size0, size1, size2, size3, Geometry.bits,
          Geometry.lanes, Geometry.high,
      LongMulAccIndexed.model, dst, src, idxWidth, dataSize, Option.map, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqdmlalIndexedScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (l : BitVec 1) (m : BitVec 1) (rm : BitVec 4) (h : BitVec 1)
        (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd
        s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd
        =
      Form.value
  Form.sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd)
    (hsize : fld word 22 2 = size)
    (hl : fld word 21 1 = l)
    (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm)
    (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
  Form.sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd)
          r)
        [.bInt .SEE] (BtiStep.bumps [4876, 4877] (EodCases.eodW bti (prog ⟨size, l, m, rm, h, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, l, m, rm, h, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
  Form.sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd)
          [4876, 4877]))
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨28, by change 28 < 34; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 11 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change
      decode_sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 14 1) (fld word 16 4) (fld word 20 1)
        (fld word 21 1) (fld word 22 2) _ = _
  have fixed14 : fld word 14 1 = 0#1 :=
    (sliceOfMask (lo := 14) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hl, hm, hrm, hh, hrn, hrd, fixed14]
  exact decodeFields ⟨size, l, m, rm, h, rn, rd⟩ _

end SqdmlalIndexedScalar

namespace SqdmlalIndexedVector

structure Fields where
  q : BitVec 1
  size : BitVec 2
  l : BitVec 1
  m : BitVec 1
  rm : BitVec 4
  h : BitVec 1
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected (x : Fields) : Option (Selected (64) true) :=
  selectIndexVector x.size (x.q == 1#1) x.h x.l x.m x.rm

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => LongMulAccIndexed.model c.geometry false c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (LongMulAccIndexed.sites c.geometry) (dst x)
      (LongMulAccIndexed.value c.geometry false c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.geometry.output.legal
        (LongMulAccIndexed.model_run c.geometry false c.source (dst x) (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd
      x.rd x.rn x.h 0#1 x.rm x.m x.l x.size x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [4878,
          4879] s) := by
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have idxWidth (h : BitVec 1) :
      Sail.Int.toNatChecked (if h == 1#1 then 128 else 64) = dataSize (h == 1#1) := by
    rcases bit1_cases h with rfl | rfl <;> rfl
  rcases x with ⟨q, size, l, m, rm, h, rn, rd⟩
  have size0 : (0#2).toNat = 0 := rfl
  have size1 : (1#2).toNat = 1 := rfl
  have size2 : (2#2).toNat = 2 := rfl
  have size3 : (3#2).toNat = 3 := rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
  [decode_sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd,
        model, selected, selectScalar, selectVector,
      selectIndexScalar, selectIndexVector, size0, size1, size2, size3, Geometry.bits,
          Geometry.lanes, Geometry.high,
      LongMulAccIndexed.model, dst, src, idxWidth, dataSize, Option.map, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqdmlalIndexedVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l : BitVec 1) (m : BitVec 1) (rm : BitVec 4) (h : BitVec 1)
        (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd
        s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd
        =
      Form.value
  Form.sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hl : fld word 21 1 = l)
    (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm)
    (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
  Form.sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd)
          r)
        [.bInt .SEE] (BtiStep.bumps [4878, 4879] (EodCases.eodW bti (prog ⟨q, size, l, m, rm, h,
          rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, l, m, rm, h, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
  Form.sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd)
          [4878, 4879]))
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨29, by change 29 < 34; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 11 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change
      decode_sqdmlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 14 1) (fld word 16 4) (fld word 20 1)
        (fld word 21 1) (fld word 22 2) (fld word 30 1) _ = _
  have fixed14 : fld word 14 1 = 0#1 :=
    (sliceOfMask (lo := 14) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hl, hm, hrm, hh, hrn, hrd, fixed14]
  exact decodeFields ⟨q, size, l, m, rm, h, rn, rd⟩ _

end SqdmlalIndexedVector

namespace SqdmlslIndexedScalar

structure Fields where
  size : BitVec 2
  l : BitVec 1
  m : BitVec 1
  rm : BitVec 4
  h : BitVec 1
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected (x : Fields) : Option (Selected (8 <<< x.size.toNat) true) :=
  selectIndexScalar x.size x.h x.l x.m x.rm

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => LongMulAccIndexed.model c.geometry true c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (LongMulAccIndexed.sites c.geometry) (dst x)
      (LongMulAccIndexed.value c.geometry true c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.geometry.output.legal
        (LongMulAccIndexed.model_run c.geometry true c.source (dst x) (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd
      x.rd x.rn x.h 1#1 x.rm x.m x.l x.size s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [4880,
          4881] s) := by
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have idxWidth (h : BitVec 1) :
      Sail.Int.toNatChecked (if h == 1#1 then 128 else 64) = dataSize (h == 1#1) := by
    rcases bit1_cases h with rfl | rfl <;> rfl
  rcases x with ⟨size, l, m, rm, h, rn, rd⟩
  have size0 : (0#2).toNat = 0 := rfl
  have size1 : (1#2).toNat = 1 := rfl
  have size2 : (2#2).toNat = 2 := rfl
  have size3 : (3#2).toNat = 3 := rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
  [decode_sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd,
        model, selected, selectScalar, selectVector,
      selectIndexScalar, selectIndexVector, size0, size1, size2, size3, Geometry.bits,
          Geometry.lanes, Geometry.high,
      LongMulAccIndexed.model, dst, src, idxWidth, dataSize, Option.map, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqdmlslIndexedScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (l : BitVec 1) (m : BitVec 1) (rm : BitVec 4) (h : BitVec 1)
        (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd
        s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd
        =
      Form.value
  Form.sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd)
    (hsize : fld word 22 2 = size)
    (hl : fld word 21 1 = l)
    (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm)
    (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
  Form.sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd)
          r)
        [.bInt .SEE] (BtiStep.bumps [4880, 4881] (EodCases.eodW bti (prog ⟨size, l, m, rm, h, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, l, m, rm, h, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
  Form.sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd)
          [4880, 4881]))
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨30, by change 30 < 34; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 11 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change
      decode_sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 14 1) (fld word 16 4) (fld word 20 1)
        (fld word 21 1) (fld word 22 2) _ = _
  have fixed14 : fld word 14 1 = 1#1 :=
    (sliceOfMask (lo := 14) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hl, hm, hrm, hh, hrn, hrd, fixed14]
  exact decodeFields ⟨size, l, m, rm, h, rn, rd⟩ _

end SqdmlslIndexedScalar

namespace SqdmlslIndexedVector

structure Fields where
  q : BitVec 1
  size : BitVec 2
  l : BitVec 1
  m : BitVec 1
  rm : BitVec 4
  h : BitVec 1
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected (x : Fields) : Option (Selected (64) true) :=
  selectIndexVector x.size (x.q == 1#1) x.h x.l x.m x.rm

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => LongMulAccIndexed.model c.geometry true c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (LongMulAccIndexed.sites c.geometry) (dst x)
      (LongMulAccIndexed.value c.geometry true c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.geometry.output.legal
        (LongMulAccIndexed.model_run c.geometry true c.source (dst x) (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd
      x.rd x.rn x.h 1#1 x.rm x.m x.l x.size x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [4882,
          4883] s) := by
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have idxWidth (h : BitVec 1) :
      Sail.Int.toNatChecked (if h == 1#1 then 128 else 64) = dataSize (h == 1#1) := by
    rcases bit1_cases h with rfl | rfl <;> rfl
  rcases x with ⟨q, size, l, m, rm, h, rn, rd⟩
  have size0 : (0#2).toNat = 0 := rfl
  have size1 : (1#2).toNat = 1 := rfl
  have size2 : (2#2).toNat = 2 := rfl
  have size3 : (3#2).toNat = 3 := rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
  [decode_sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd,
        model, selected, selectScalar, selectVector,
      selectIndexScalar, selectIndexVector, size0, size1, size2, size3, Geometry.bits,
          Geometry.lanes, Geometry.high,
      LongMulAccIndexed.model, dst, src, idxWidth, dataSize, Option.map, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqdmlslIndexedVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l : BitVec 1) (m : BitVec 1) (rm : BitVec 4) (h : BitVec 1)
        (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd
        s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd
        =
      Form.value
  Form.sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hl : fld word 21 1 = l)
    (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm)
    (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
  Form.sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd)
          r)
        [.bInt .SEE] (BtiStep.bumps [4882, 4883] (EodCases.eodW bti (prog ⟨q, size, l, m, rm, h,
          rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, l, m, rm, h, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
  Form.sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd)
          [4882, 4883]))
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨31, by change 31 < 34; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 11 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change
      decode_sqdmlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_double_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 14 1) (fld word 16 4) (fld word 20 1)
        (fld word 21 1) (fld word 22 2) (fld word 30 1) _ = _
  have fixed14 : fld word 14 1 = 1#1 :=
    (sliceOfMask (lo := 14) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hl, hm, hrm, hh, hrn, hrd, fixed14]
  exact decodeFields ⟨q, size, l, m, rm, h, rn, rd⟩ _

end SqdmlslIndexedVector

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatLongElt
