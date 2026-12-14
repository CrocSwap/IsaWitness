/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatKernelB
public import IsaWitness.ModelIface.Decode.FixedBits

/-! # `FormsStep` for `VectorArithmetic` saturating forms
    (`VectorArithSatShiftWrap`; D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatKernelB
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatShiftWrap

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]


namespace SshlScalar

structure Fields where
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
def rhs (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩

def geometry (x : Fields) : Option (LaneShape (8 <<< x.size.toNat)) :=
  if x.size == 3#2 then some (LaneShape.scalar x.size) else none

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => VariableShift.model g false false false (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g =>
       satProg (VariableShift.sites g false false false) (dst x)
      (VariableShift.value g false false false (src x) (rhs x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (VariableShift.model_run g false false false (dst x) (src x)
        (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd
      x.rd x.rn 0#1 0#1 x.rm x.size 0#1 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, geometry,
      model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, VariableShift.model, Layout.bits, Layout.lanes,
      Layout.pairs,
      dataSize, Option.map, dst, src, rhs, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_sshlScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =
      Form.value Form.sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rm, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd) []))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨28, by change 28 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 12 1) (fld word 16 5) (fld word 22 2)
        (fld word 29 1) _ = _
  have fixed11 : fld word 11 1 = 0#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  have fixed12 : fld word 12 1 = 0#1 :=
    (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
  have fixed29 : fld word 29 1 = 0#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hrm, hrn, hrd, fixed11, fixed12, fixed29]
  exact decodeFields ⟨size, rm, rn, rd⟩ _

end SshlScalar

namespace SshlVector

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
def rhs (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩

def geometry (x : Fields) : Option (LaneShape (dataSize (x.q == 1#1))) :=
  (Layout.fromEncoding x.size (x.q == 1#1)).map LaneShape.vector

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => VariableShift.model g false false false (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g =>
       satProg (VariableShift.sites g false false false) (dst x)
      (VariableShift.value g false false false (src x) (rhs x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (VariableShift.model_run g false false false (dst x) (src x)
        (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd
      x.rd x.rn 0#1 0#1 x.rm x.size 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨q, size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd, geometry,
      model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, VariableShift.model, Layout.bits, Layout.lanes,
      Layout.pairs,
      dataSize, Option.map, dst, src, rhs, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_sshlVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =
      Form.value Form.sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rm, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd) []))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨29, by change 29 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 12 1) (fld word 16 5) (fld word 22 2)
        (fld word 29 1) (fld word 30 1) _ = _
  have fixed11 : fld word 11 1 = 0#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  have fixed12 : fld word 12 1 = 0#1 :=
    (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
  have fixed29 : fld word 29 1 = 0#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hrm, hrn, hrd, fixed11, fixed12, fixed29]
  exact decodeFields ⟨q, size, rm, rn, rd⟩ _

end SshlVector

namespace SrshlScalar

structure Fields where
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
def rhs (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩

def geometry (x : Fields) : Option (LaneShape (8 <<< x.size.toNat)) :=
  if x.size == 3#2 then some (LaneShape.scalar x.size) else none

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => VariableShift.model g true false false (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g =>
       satProg (VariableShift.sites g true false false) (dst x)
      (VariableShift.value g true false false (src x) (rhs x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (VariableShift.model_run g true false false (dst x) (src x)
        (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd
      x.rd x.rn 0#1 1#1 x.rm x.size 0#1 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd,
      geometry, model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, VariableShift.model, Layout.bits, Layout.lanes,
      Layout.pairs,
      dataSize, Option.map, dst, src, rhs, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_srshlScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =
      Form.value Form.srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rm, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd) []))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨26, by change 26 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 12 1) (fld word 16 5) (fld word 22 2)
        (fld word 29 1) _ = _
  have fixed11 : fld word 11 1 = 0#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  have fixed12 : fld word 12 1 = 1#1 :=
    (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
  have fixed29 : fld word 29 1 = 0#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hrm, hrn, hrd, fixed11, fixed12, fixed29]
  exact decodeFields ⟨size, rm, rn, rd⟩ _

end SrshlScalar

namespace SrshlVector

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
def rhs (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩

def geometry (x : Fields) : Option (LaneShape (dataSize (x.q == 1#1))) :=
  (Layout.fromEncoding x.size (x.q == 1#1)).map LaneShape.vector

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => VariableShift.model g true false false (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g =>
       satProg (VariableShift.sites g true false false) (dst x)
      (VariableShift.value g true false false (src x) (rhs x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (VariableShift.model_run g true false false (dst x) (src x)
        (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd
      x.rd x.rn 0#1 1#1 x.rm x.size 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨q, size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd,
      geometry, model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, VariableShift.model, Layout.bits, Layout.lanes,
      Layout.pairs,
      dataSize, Option.map, dst, src, rhs, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_srshlVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =
      Form.value Form.srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rm, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd) []))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨27, by change 27 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_srshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 12 1) (fld word 16 5) (fld word 22 2)
        (fld word 29 1) (fld word 30 1) _ = _
  have fixed11 : fld word 11 1 = 0#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  have fixed12 : fld word 12 1 = 1#1 :=
    (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
  have fixed29 : fld word 29 1 = 0#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hrm, hrn, hrd, fixed11, fixed12, fixed29]
  exact decodeFields ⟨q, size, rm, rn, rd⟩ _

end SrshlVector

namespace UrshlScalar

structure Fields where
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
def rhs (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩

def geometry (x : Fields) : Option (LaneShape (8 <<< x.size.toNat)) :=
  if x.size == 3#2 then some (LaneShape.scalar x.size) else none

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => VariableShift.model g true false true (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g =>
       satProg (VariableShift.sites g true false true) (dst x)
      (VariableShift.value g true false true (src x) (rhs x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (VariableShift.model_run g true false true (dst x) (src x)
        (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd
      x.rd x.rn 0#1 1#1 x.rm x.size 1#1 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd,
      geometry, model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, VariableShift.model, Layout.bits, Layout.lanes,
      Layout.pairs,
      dataSize, Option.map, dst, src, rhs, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_urshlScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =
      Form.value Form.urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rm, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨2, by change 2 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 12 1) (fld word 16 5) (fld word 22 2)
        (fld word 29 1) _ = _
  have fixed11 : fld word 11 1 = 0#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  have fixed12 : fld word 12 1 = 1#1 :=
    (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hrm, hrn, hrd, fixed11, fixed12, fixed29]
  exact decodeFields ⟨size, rm, rn, rd⟩ _

end UrshlScalar

namespace UrshlVector

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
def rhs (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩

def geometry (x : Fields) : Option (LaneShape (dataSize (x.q == 1#1))) :=
  (Layout.fromEncoding x.size (x.q == 1#1)).map LaneShape.vector

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => VariableShift.model g true false true (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g =>
       satProg (VariableShift.sites g true false true) (dst x)
      (VariableShift.value g true false true (src x) (rhs x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (VariableShift.model_run g true false true (dst x) (src x)
        (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd
      x.rd x.rn 0#1 1#1 x.rm x.size 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨q, size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd,
      geometry, model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, VariableShift.model, Layout.bits, Layout.lanes,
      Layout.pairs,
      dataSize, Option.map, dst, src, rhs, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_urshlVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd =
      Form.value Form.urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rm, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨3, by change 3 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_urshl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 12 1) (fld word 16 5) (fld word 22 2)
        (fld word 29 1) (fld word 30 1) _ = _
  have fixed11 : fld word 11 1 = 0#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  have fixed12 : fld word 12 1 = 1#1 :=
    (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hrm, hrn, hrd, fixed11, fixed12, fixed29]
  exact decodeFields ⟨q, size, rm, rn, rd⟩ _

end UrshlVector

namespace UshlScalar

structure Fields where
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
def rhs (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩

def geometry (x : Fields) : Option (LaneShape (8 <<< x.size.toNat)) :=
  if x.size == 3#2 then some (LaneShape.scalar x.size) else none

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => VariableShift.model g false false true (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g =>
       satProg (VariableShift.sites g false false true) (dst x)
      (VariableShift.value g false false true (src x) (rhs x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (VariableShift.model_run g false false true (dst x) (src x)
        (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd
      x.rd x.rn 0#1 0#1 x.rm x.size 1#1 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd, geometry,
      model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, VariableShift.model, Layout.bits, Layout.lanes,
      Layout.pairs,
      dataSize, Option.map, dst, src, rhs, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_ushlScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd =
      Form.value Form.ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rm, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨4, by change 4 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_ushl_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_shift_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 12 1) (fld word 16 5) (fld word 22 2)
        (fld word 29 1) _ = _
  have fixed11 : fld word 11 1 = 0#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  have fixed12 : fld word 12 1 = 0#1 :=
    (sliceOfMask (lo := 12) (len := 1) pinned (by decide)).trans (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hrm, hrn, hrd, fixed11, fixed12, fixed29]
  exact decodeFields ⟨size, rm, rn, rd⟩ _

end UshlScalar

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatShiftWrap
