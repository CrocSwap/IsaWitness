/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatKernelA
public import IsaWitness.ModelIface.Decode.FixedBits

/-! # `FormsStep` for `VectorArithmetic` saturating forms (`VectorArithSatAdd`; D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatKernelA
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatAdd

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]


namespace SqaddScalar

structure Fields where
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
def rhs (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩

def geometry (x : Fields) : Option (LaneShape (8 <<< x.size.toNat)) :=
  some (LaneShape.scalar x.size)

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => SatAdd.model g false (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (SatAdd.sites g false) (dst x) (SatAdd.value g false (src x) (rhs x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (SatAdd.model_run g false (dst x) (src x) (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd
      x.rd x.rn x.rm x.size 0#1 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd,
      geometry, model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, SatAdd.model, Layout.bits, Layout.lanes, Layout.pairs,
      dataSize, Option.map, dst, src, rhs, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_sqaddScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd =
      Form.value
          Form.sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rm, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd)
          []))
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨24, by change 24 < 34; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 11 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) _ = _
  have fixed29 : fld word 29 1 = 0#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hrm, hrn, hrd, fixed29]
  exact decodeFields ⟨size, rm, rn, rd⟩ _

end SqaddScalar

namespace SqaddVector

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
  | some g => SatAdd.model g false (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (SatAdd.sites g false) (dst x) (SatAdd.value g false (src x) (rhs x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (SatAdd.model_run g false (dst x) (src x) (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd
      x.rd x.rn x.rm x.size 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨q, size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd,
      geometry, model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, SatAdd.model, Layout.bits, Layout.lanes, Layout.pairs,
      dataSize, Option.map, dst, src, rhs, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_sqaddVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd =
      Form.value
          Form.sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rm, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd)
          []))
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨25, by change 25 < 34; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 11 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1)
        (fld word 30 1) _ = _
  have fixed29 : fld word 29 1 = 0#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hrm, hrn, hrd, fixed29]
  exact decodeFields ⟨q, size, rm, rn, rd⟩ _

end SqaddVector

namespace UqaddScalar

structure Fields where
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
def rhs (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩

def geometry (x : Fields) : Option (LaneShape (8 <<< x.size.toNat)) :=
  some (LaneShape.scalar x.size)

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => SatAdd.model g true (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (SatAdd.sites g true) (dst x) (SatAdd.value g true (src x) (rhs x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (SatAdd.model_run g true (dst x) (src x) (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd
      x.rd x.rn x.rm x.size 1#1 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd,
      geometry, model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, SatAdd.model, Layout.bits, Layout.lanes, Layout.pairs,
      dataSize, Option.map, dst, src, rhs, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_uqaddScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd =
      Form.value
          Form.uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rm, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd)
          []))
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨26, by change 26 < 34; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 11 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_sisd
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1) _ = _
  have fixed29 : fld word 29 1 = 1#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hrm, hrn, hrd, fixed29]
  exact decodeFields ⟨size, rm, rn, rd⟩ _

end UqaddScalar

namespace UqaddVector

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
  | some g => SatAdd.model g true (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (SatAdd.sites g true) (dst x) (SatAdd.value g true (src x) (rhs x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (SatAdd.model_run g true (dst x) (src x) (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd
      x.rd x.rn x.rm x.size 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨q, size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd,
      geometry, model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, SatAdd.model, Layout.bits, Layout.lanes, Layout.pairs,
      dataSize, Option.map, dst, src, rhs, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_uqaddVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd =
      Form.value
          Form.uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rm, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd)
          []))
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨27, by change 27 < 34; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 11 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_uqadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_saturating_simd
    (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 22 2) (fld word 29 1)
        (fld word 30 1) _ = _
  have fixed29 : fld word 29 1 = 1#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hrm, hrn, hrd, fixed29]
  exact decodeFields ⟨q, size, rm, rn, rd⟩ _

end UqaddVector

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatAdd
