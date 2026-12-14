/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighKernel

/-! # `FormsStep` saturating indexed high multiply-accumulate forms (D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments
open IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighKernel.SaturatingIndex
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighB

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

namespace SqrdmlahElementScalar

abbrev form : Form :=
  Form.sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd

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
  | some c => IndexedMulHighAcc.model c.layout true false c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (IndexedMulHighAcc.sites c.layout) (dst x)
      (IndexedMulHighAcc.value c.layout true false c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.layout.legal
      (IndexedMulHighAcc.model_run c.layout true false c.source (dst x) (src x)) s ready

def body (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_RDM)
    (BtiStep.bumps [4932, 4933] (EodCases.eodW bti (prog x)))
    (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ())))

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd
      x.rd x.rn x.h 0#1 x.rm x.m x.l x.size s =
      if featureAt s.regs .FEAT_RDM then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
          (BtiStep.bumpsState [4932, 4933] s)
      else
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => sailThrow (.Error_Undefined ())) s := by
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
  all_goals cases hf : featureAt s.regs .FEAT_RDM
  all_goals
    simp (config := {decide := true}) only
  [decode_sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd,
       model, selected, selectScalar, selectVector,
       VectorArithMulEltKernel.IndexedMultiplyAccumulate.select,
       size0, size1, size2, size3, LaneShape.scalar, LaneShape.vector,
       IndexedMulHighAcc.model, dst, src, Layout.bits, Layout.lanes, Layout.pairs,
       idxWidth, dataSize, Option.map, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
       ↓reduceIte, nat, bind, EStateM.bind, pure, EStateM.pure, Functor.map, EStateM.map,
       occLabel_run, PreSail.undefined_range_at, PreSail.undefined_bitvector_at,
       PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
       BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, HaveQRDMLAHExt,
       feature_run, hf, Bool.not_false, Bool.not_true]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqrdmlahElementScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (l : BitVec 1) (m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady form s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask form = Form.value form)
    (hsize : fld word 22 2 = size)
    (hl : fld word 21 1 = l)
    (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm)
    (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex form) r)
        [.bInt .SEE] (body bti ⟨size, l, m, rm, h, rn, rd⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨18, by change 18 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  have fixed13 : fld word 13 1 = 0#1 :=
    (sliceOfMask (lo := 13) (len := 1) pinned (by decide)).trans (by decide)
  have hdec : (__DecodeA64 (real := real) pc word : SailM Unit) s =
      if featureAt (Register.SEE.set (Form.seeIndex form) s.regs) .FEAT_RDM then
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => model ⟨size, l, m, rm, h, rn, rd⟩)
          (BtiStep.bumpsState [4932, 4933]
            { s with regs := Register.SEE.set (Form.seeIndex form) s.regs })
      else
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => sailThrow (.Error_Undefined ()))
          { s with regs := Register.SEE.set (Form.seeIndex form) s.regs } := by
    rw [hroute]
    change
      decode_sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd
      (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 13 1) (fld word 16 4)
      (fld word 20 1) (fld word 21 1) (fld word 22 2) _ = _
    rw [hsize, hl, hm, hrm, hh, hrn, hrd, fixed13]
    exact decodeFields ⟨size, l, m, rm, h, rn, rd⟩ _
  cases hf : featureAt (Register.SEE.set (Form.seeIndex form) s.regs) .FEAT_RDM
  · have hstep := eodStep (preSites := []) (m := sailThrow (.Error_Undefined ()))
      (k := .raise (fun _ => .Error_Undefined ())) ready hbti
      (by simpa only [hf, Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState,
        List.foldl_nil] using hdec)
      rfl
    simpa only [body, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, set, MonadStateOf.set, EStateM.set, BtiStep.bumps, List.foldr_nil,
      hf, Bool.false_eq_true, ↓reduceIte] using hstep
  · have hstep := eodStep (preSites := [4932, 4933]) ready hbti
      (by simpa only [hf, ↓reduceIte] using hdec)
      (prog_run ⟨size, l, m, rm, h, rn, rd⟩ _
        (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
          ready (Form.seeIndex form) [4932, 4933]))
    simpa only [body, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, set, MonadStateOf.set, EStateM.set, hf, ↓reduceIte] using hstep

end SqrdmlahElementScalar

namespace SqrdmlahElementVector

abbrev form : Form :=
  Form.sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd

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
  | some c => IndexedMulHighAcc.model c.layout true false c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (IndexedMulHighAcc.sites c.layout) (dst x)
      (IndexedMulHighAcc.value c.layout true false c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.layout.legal
      (IndexedMulHighAcc.model_run c.layout true false c.source (dst x) (src x)) s ready

def body (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_RDM)
    (BtiStep.bumps [4934, 4935] (EodCases.eodW bti (prog x)))
    (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ())))

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd
      x.rd x.rn x.h 0#1 x.rm x.m x.l x.size x.q s =
      if featureAt s.regs .FEAT_RDM then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
          (BtiStep.bumpsState [4934, 4935] s)
      else
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => sailThrow (.Error_Undefined ())) s := by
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
  all_goals cases hf : featureAt s.regs .FEAT_RDM
  all_goals
    simp (config := {decide := true}) only
  [decode_sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd,
       model, selected, selectScalar, selectVector,
       VectorArithMulEltKernel.IndexedMultiplyAccumulate.select,
       size0, size1, size2, size3, LaneShape.scalar, LaneShape.vector,
       IndexedMulHighAcc.model, dst, src, Layout.bits, Layout.lanes, Layout.pairs,
       idxWidth, dataSize, Option.map, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
       ↓reduceIte, nat, bind, EStateM.bind, pure, EStateM.pure, Functor.map, EStateM.map,
       occLabel_run, PreSail.undefined_range_at, PreSail.undefined_bitvector_at,
       PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
       BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, HaveQRDMLAHExt,
       feature_run, hf, Bool.not_false, Bool.not_true]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqrdmlahElementVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l : BitVec 1) (m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady form s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask form = Form.value form)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hl : fld word 21 1 = l)
    (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm)
    (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex form) r)
        [.bInt .SEE] (body bti ⟨q, size, l, m, rm, h, rn, rd⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨19, by change 19 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  have fixed13 : fld word 13 1 = 0#1 :=
    (sliceOfMask (lo := 13) (len := 1) pinned (by decide)).trans (by decide)
  have hdec : (__DecodeA64 (real := real) pc word : SailM Unit) s =
      if featureAt (Register.SEE.set (Form.seeIndex form) s.regs) .FEAT_RDM then
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => model ⟨q, size, l, m, rm, h, rn, rd⟩)
          (BtiStep.bumpsState [4934, 4935]
            { s with regs := Register.SEE.set (Form.seeIndex form) s.regs })
      else
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => sailThrow (.Error_Undefined ()))
          { s with regs := Register.SEE.set (Form.seeIndex form) s.regs } := by
    rw [hroute]
    change
      decode_sqrdmlah_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd
      (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 13 1) (fld word 16 4)
      (fld word 20 1) (fld word 21 1) (fld word 22 2) (fld word 30 1) _ = _
    rw [hq, hsize, hl, hm, hrm, hh, hrn, hrd, fixed13]
    exact decodeFields ⟨q, size, l, m, rm, h, rn, rd⟩ _
  cases hf : featureAt (Register.SEE.set (Form.seeIndex form) s.regs) .FEAT_RDM
  · have hstep := eodStep (preSites := []) (m := sailThrow (.Error_Undefined ()))
      (k := .raise (fun _ => .Error_Undefined ())) ready hbti
      (by simpa only [hf, Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState,
        List.foldl_nil] using hdec)
      rfl
    simpa only [body, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, set, MonadStateOf.set, EStateM.set, BtiStep.bumps, List.foldr_nil,
      hf, Bool.false_eq_true, ↓reduceIte] using hstep
  · have hstep := eodStep (preSites := [4934, 4935]) ready hbti
      (by simpa only [hf, ↓reduceIte] using hdec)
      (prog_run ⟨q, size, l, m, rm, h, rn, rd⟩ _
        (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
          ready (Form.seeIndex form) [4934, 4935]))
    simpa only [body, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, set, MonadStateOf.set, EStateM.set, hf, ↓reduceIte] using hstep

end SqrdmlahElementVector

namespace SqrdmlshElementScalar

abbrev form : Form :=
  Form.sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd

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
  | some c => IndexedMulHighAcc.model c.layout true true c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (IndexedMulHighAcc.sites c.layout) (dst x)
      (IndexedMulHighAcc.value c.layout true true c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.layout.legal
      (IndexedMulHighAcc.model_run c.layout true true c.source (dst x) (src x)) s ready

def body (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_RDM)
    (BtiStep.bumps [4936, 4937] (EodCases.eodW bti (prog x)))
    (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ())))

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd
      x.rd x.rn x.h 1#1 x.rm x.m x.l x.size s =
      if featureAt s.regs .FEAT_RDM then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
          (BtiStep.bumpsState [4936, 4937] s)
      else
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => sailThrow (.Error_Undefined ())) s := by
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
  all_goals cases hf : featureAt s.regs .FEAT_RDM
  all_goals
    simp (config := {decide := true}) only
  [decode_sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd,
       model, selected, selectScalar, selectVector,
       VectorArithMulEltKernel.IndexedMultiplyAccumulate.select,
       size0, size1, size2, size3, LaneShape.scalar, LaneShape.vector,
       IndexedMulHighAcc.model, dst, src, Layout.bits, Layout.lanes, Layout.pairs,
       idxWidth, dataSize, Option.map, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
       ↓reduceIte, nat, bind, EStateM.bind, pure, EStateM.pure, Functor.map, EStateM.map,
       occLabel_run, PreSail.undefined_range_at, PreSail.undefined_bitvector_at,
       PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
       BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, HaveQRDMLAHExt,
       feature_run, hf, Bool.not_false, Bool.not_true]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqrdmlshElementScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (l : BitVec 1) (m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady form s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask form = Form.value form)
    (hsize : fld word 22 2 = size)
    (hl : fld word 21 1 = l)
    (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm)
    (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex form) r)
        [.bInt .SEE] (body bti ⟨size, l, m, rm, h, rn, rd⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨20, by change 20 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  have fixed13 : fld word 13 1 = 1#1 :=
    (sliceOfMask (lo := 13) (len := 1) pinned (by decide)).trans (by decide)
  have hdec : (__DecodeA64 (real := real) pc word : SailM Unit) s =
      if featureAt (Register.SEE.set (Form.seeIndex form) s.regs) .FEAT_RDM then
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => model ⟨size, l, m, rm, h, rn, rd⟩)
          (BtiStep.bumpsState [4936, 4937]
            { s with regs := Register.SEE.set (Form.seeIndex form) s.regs })
      else
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => sailThrow (.Error_Undefined ()))
          { s with regs := Register.SEE.set (Form.seeIndex form) s.regs } := by
    rw [hroute]
    change
      decode_sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_sisd
      (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 13 1) (fld word 16 4)
      (fld word 20 1) (fld word 21 1) (fld word 22 2) _ = _
    rw [hsize, hl, hm, hrm, hh, hrn, hrd, fixed13]
    exact decodeFields ⟨size, l, m, rm, h, rn, rd⟩ _
  cases hf : featureAt (Register.SEE.set (Form.seeIndex form) s.regs) .FEAT_RDM
  · have hstep := eodStep (preSites := []) (m := sailThrow (.Error_Undefined ()))
      (k := .raise (fun _ => .Error_Undefined ())) ready hbti
      (by simpa only [hf, Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState,
        List.foldl_nil] using hdec)
      rfl
    simpa only [body, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, set, MonadStateOf.set, EStateM.set, BtiStep.bumps, List.foldr_nil,
      hf, Bool.false_eq_true, ↓reduceIte] using hstep
  · have hstep := eodStep (preSites := [4936, 4937]) ready hbti
      (by simpa only [hf, ↓reduceIte] using hdec)
      (prog_run ⟨size, l, m, rm, h, rn, rd⟩ _
        (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
          ready (Form.seeIndex form) [4936, 4937]))
    simpa only [body, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, set, MonadStateOf.set, EStateM.set, hf, ↓reduceIte] using hstep

end SqrdmlshElementScalar

namespace SqrdmlshElementVector

abbrev form : Form :=
  Form.sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd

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
  | some c => IndexedMulHighAcc.model c.layout true true c.source (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some c => satProg (IndexedMulHighAcc.sites c.layout) (dst x)
      (IndexedMulHighAcc.value c.layout true true c.source (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x with
  | none => simp only [model, prog, eq]; rfl
  | some c =>
    simp only [model, prog, eq]
    exact satResult_run c.layout.legal
      (IndexedMulHighAcc.model_run c.layout true true c.source (dst x) (src x)) s ready

def body (bti : Bool) (x : Fields) : Prog :=
  .test (fun s => featureAt s.regs .FEAT_RDM)
    (BtiStep.bumps [4938, 4939] (EodCases.eodW bti (prog x)))
    (EodCases.eodW bti (.raise (fun _ => .Error_Undefined ())))

set_option maxHeartbeats 800000 in
private theorem decodeFields (x : Fields) (s : State) :
    decode_sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd
      x.rd x.rn x.h 1#1 x.rm x.m x.l x.size x.q s =
      if featureAt s.regs .FEAT_RDM then
        EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x)
          (BtiStep.bumpsState [4938, 4939] s)
      else
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => sailThrow (.Error_Undefined ())) s := by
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
  all_goals cases hf : featureAt s.regs .FEAT_RDM
  all_goals
    simp (config := {decide := true}) only
  [decode_sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd,
       model, selected, selectScalar, selectVector,
       VectorArithMulEltKernel.IndexedMultiplyAccumulate.select,
       size0, size1, size2, size3, LaneShape.scalar, LaneShape.vector,
       IndexedMulHighAcc.model, dst, src, Layout.bits, Layout.lanes, Layout.pairs,
       idxWidth, dataSize, Option.map, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq,
       ↓reduceIte, nat, bind, EStateM.bind, pure, EStateM.pure, Functor.map, EStateM.map,
       occLabel_run, PreSail.undefined_range_at, PreSail.undefined_bitvector_at,
       PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get,
       BtiStep.bumpsState, List.foldl_cons, List.foldl_nil, HaveQRDMLAHExt,
       feature_run, hf, Bool.not_false, Bool.not_true]
  all_goals first | rfl | (cases __ArmCertEndOfDecode () _ <;> rfl)

theorem step_sqrdmlshElementVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l : BitVec 1) (m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady form s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask form = Form.value form)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hl : fld word 21 1 = l)
    (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm)
    (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex form) r)
        [.bInt .SEE] (body bti ⟨q, size, l, m, rm, h, rn, rd⟩)).run s := by
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨21, by change 21 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  have fixed13 : fld word 13 1 = 1#1 :=
    (sliceOfMask (lo := 13) (len := 1) pinned (by decide)).trans (by decide)
  have hdec : (__DecodeA64 (real := real) pc word : SailM Unit) s =
      if featureAt (Register.SEE.set (Form.seeIndex form) s.regs) .FEAT_RDM then
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => model ⟨q, size, l, m, rm, h, rn, rd⟩)
          (BtiStep.bumpsState [4938, 4939]
            { s with regs := Register.SEE.set (Form.seeIndex form) s.regs })
      else
        EStateM.bind (__ArmCertEndOfDecode ())
          (fun _ => sailThrow (.Error_Undefined ()))
          { s with regs := Register.SEE.set (Form.seeIndex form) s.regs } := by
    rw [hroute]
    change
      decode_sqrdmlsh_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_high_simd
      (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 13 1) (fld word 16 4)
      (fld word 20 1) (fld word 21 1) (fld word 22 2) (fld word 30 1) _ = _
    rw [hq, hsize, hl, hm, hrm, hh, hrn, hrd, fixed13]
    exact decodeFields ⟨q, size, l, m, rm, h, rn, rd⟩ _
  cases hf : featureAt (Register.SEE.set (Form.seeIndex form) s.regs) .FEAT_RDM
  · have hstep := eodStep (preSites := []) (m := sailThrow (.Error_Undefined ()))
      (k := .raise (fun _ => .Error_Undefined ())) ready hbti
      (by simpa only [hf, Bool.false_eq_true, ↓reduceIte, BtiStep.bumpsState,
        List.foldl_nil] using hdec)
      rfl
    simpa only [body, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, set, MonadStateOf.set, EStateM.set, BtiStep.bumps, List.foldr_nil,
      hf, Bool.false_eq_true, ↓reduceIte] using hstep
  · have hstep := eodStep (preSites := [4938, 4939]) ready hbti
      (by simpa only [hf, ↓reduceIte] using hdec)
      (prog_run ⟨q, size, l, m, rm, h, rn, rd⟩ _
        (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
          ready (Form.seeIndex form) [4938, 4939]))
    simpa only [body, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get,
      EStateM.get, set, MonadStateOf.set, EStateM.set, hf, ↓reduceIte] using hstep

end SqrdmlshElementVector

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatIndexedHighB
