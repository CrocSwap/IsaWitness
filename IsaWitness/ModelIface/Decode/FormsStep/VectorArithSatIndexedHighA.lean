/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-! # `FormsStep` for `VectorArithmetic` (`VectorArithSatIndexedHighA`; D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighKernel
open SaturatingIndex
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighA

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


namespace SqdmulhElementScalar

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

def selected (x : Fields) : Option (Selection (8 <<< x.size.toNat)) :=
  selectScalar x.size x.h x.l x.m x.rm

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => IndexedMulHigh.model c.layout false c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (IndexedMulHigh.sites c.layout) (dst x)
      (IndexedMulHigh.value c.layout false c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.layout.legal (IndexedMulHigh.model_run c.layout false c.source (dst x)
        (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd
      x.rd x.rn x.h 0#1 x.rm x.m x.l x.size s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [4900,
          4901] s) := by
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
        [decode_sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd,
        model, selected, selectScalar, selectVector,
      VectorArithMulEltKernel.IndexedMultiplyAccumulate.select,
      size0, size1, size2, size3, LaneShape.scalar,
          LaneShape.vector, IndexedMulHigh.model, dst, src,
      Layout.bits, Layout.lanes, Layout.pairs, idxWidth, dataSize, Option.map,
      BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqdmulhElementScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (l : BitVec 1) (m : BitVec 1) (rm : BitVec 4) (h : BitVec 1)
        (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd =
      Form.value
          Form.sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd)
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
          Form.sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [4900, 4901] (EodCases.eodW bti (prog ⟨size, l, m, rm, h, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, l, m, rm, h, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
          Form.sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd)
          [4900, 4901]))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨6, by change 6 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 12 1) (fld word 16 4) (fld word 20 1)
        (fld word 21 1) (fld word 22 2) _ = _
  have fixed12 : fld word 12 1 = 0#1 :=
    (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hl, hm, hrm, hh, hrn, hrd, fixed12]
  exact decodeFields ⟨size, l, m, rm, h, rn, rd⟩ _

end SqdmulhElementScalar

namespace SqdmulhElementVector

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

def selected (x : Fields) : Option (Selection (dataSize (x.q == 1#1))) :=
  selectVector (x.q == 1#1) x.size x.h x.l x.m x.rm

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => IndexedMulHigh.model c.layout false c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (IndexedMulHigh.sites c.layout) (dst x)
      (IndexedMulHigh.value c.layout false c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.layout.legal (IndexedMulHigh.model_run c.layout false c.source (dst x)
        (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd
      x.rd x.rn x.h 0#1 x.rm x.m x.l x.size x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [4902,
          4903] s) := by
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
        [decode_sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd,
        model, selected, selectScalar, selectVector,
      VectorArithMulEltKernel.IndexedMultiplyAccumulate.select,
      size0, size1, size2, size3, LaneShape.scalar,
          LaneShape.vector, IndexedMulHigh.model, dst, src,
      Layout.bits, Layout.lanes, Layout.pairs, idxWidth, dataSize, Option.map,
      BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqdmulhElementVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l : BitVec 1) (m : BitVec 1) (rm : BitVec 4) (h : BitVec 1)
        (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd =
      Form.value
          Form.sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd)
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
          Form.sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd) r)
        [.bInt .SEE] (BtiStep.bumps [4902, 4903] (EodCases.eodW bti (prog ⟨q, size, l, m, rm, h,
          rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, l, m, rm, h, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
          Form.sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd)
          [4902, 4903]))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨7, by change 7 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 12 1) (fld word 16 4) (fld word 20 1)
        (fld word 21 1) (fld word 22 2) (fld word 30 1) _ = _
  have fixed12 : fld word 12 1 = 0#1 :=
    (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hl, hm, hrm, hh, hrn, hrd, fixed12]
  exact decodeFields ⟨q, size, l, m, rm, h, rn, rd⟩ _

end SqdmulhElementVector

namespace SqrdmulhElementScalar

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

def selected (x : Fields) : Option (Selection (8 <<< x.size.toNat)) :=
  selectScalar x.size x.h x.l x.m x.rm

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => IndexedMulHigh.model c.layout true c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (IndexedMulHigh.sites c.layout) (dst x)
      (IndexedMulHigh.value c.layout true c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.layout.legal (IndexedMulHigh.model_run c.layout true c.source (dst x)
        (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd
      x.rd x.rn x.h 1#1 x.rm x.m x.l x.size s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [4904,
          4905] s) := by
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
        [decode_sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd,
        model, selected, selectScalar, selectVector,
      VectorArithMulEltKernel.IndexedMultiplyAccumulate.select,
      size0, size1, size2, size3, LaneShape.scalar,
          LaneShape.vector, IndexedMulHigh.model, dst, src,
      Layout.bits, Layout.lanes, Layout.pairs, idxWidth, dataSize, Option.map,
      BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqrdmulhElementScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (l : BitVec 1) (m : BitVec 1) (rm : BitVec 4) (h : BitVec 1)
        (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd =
      Form.value
          Form.sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd)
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
          Form.sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd)
          r)
        [.bInt .SEE] (BtiStep.bumps [4904, 4905] (EodCases.eodW bti (prog ⟨size, l, m, rm, h, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, l, m, rm, h, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
          Form.sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd)
          [4904, 4905]))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨8, by change 8 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 12 1) (fld word 16 4) (fld word 20 1)
        (fld word 21 1) (fld word 22 2) _ = _
  have fixed12 : fld word 12 1 = 1#1 :=
    (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hl, hm, hrm, hh, hrn, hrd, fixed12]
  exact decodeFields ⟨size, l, m, rm, h, rn, rd⟩ _

end SqrdmulhElementScalar

namespace SqrdmulhElementVector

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

def selected (x : Fields) : Option (Selection (dataSize (x.q == 1#1))) :=
  selectVector (x.q == 1#1) x.size x.h x.l x.m x.rm

def model (x : Fields) : SailM Unit :=
  match selected x with
  | none => sailThrow (.Error_Undefined ())
  | some c => IndexedMulHigh.model c.layout true c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (IndexedMulHigh.sites c.layout) (dst x)
      (IndexedMulHigh.value c.layout true c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.layout.legal (IndexedMulHigh.model_run c.layout true c.source (dst x)
        (src x)) s ready

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd
      x.rd x.rn x.h 1#1 x.rm x.m x.l x.size x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) (BtiStep.bumpsState [4906,
          4907] s) := by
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
        [decode_sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd,
        model, selected, selectScalar, selectVector,
      VectorArithMulEltKernel.IndexedMultiplyAccumulate.select,
      size0, size1, size2, size3, LaneShape.scalar,
          LaneShape.vector, IndexedMulHigh.model, dst, src,
      Layout.bits, Layout.lanes, Layout.pairs, idxWidth, dataSize, Option.map,
      BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
      BtiStep.bumpsState, List.foldl_cons, List.foldl_nil]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqrdmulhElementVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l : BitVec 1) (m : BitVec 1) (rm : BitVec 4) (h : BitVec 1)
        (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd =
      Form.value
          Form.sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd)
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
          Form.sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd)
          r)
        [.bInt .SEE] (BtiStep.bumps [4906, 4907] (EodCases.eodW bti (prog ⟨q, size, l, m, rm, h,
          rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, l, m, rm, h, rn, rd⟩ _
      (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
        ready (Form.seeIndex
          Form.sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd)
          [4906, 4907]))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨9, by change 9 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqrdmulh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_high_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 12 1) (fld word 16 4) (fld word 20 1)
        (fld word 21 1) (fld word 22 2) (fld word 30 1) _ = _
  have fixed12 : fld word 12 1 = 1#1 :=
    (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hl, hm, hrm, hh, hrn, hrd, fixed12]
  exact decodeFields ⟨q, size, l, m, rm, h, rn, rd⟩ _

end SqrdmulhElementVector

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighA
