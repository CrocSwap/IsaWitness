/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatKernelB
public import IsaWitness.ModelIface.Decode.FixedBits

/-! # `FormsStep` for `VectorArithmetic` `MulHighAcc` (4 forms: SQRDMLAH/SQRDMLSH; D1005 / D1006) -/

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

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatMulHighAcc

private theorem feature_run (f : Feature) (s : State) :
    IsFeatureImplemented f s = .ok (featureAt s.regs f) s := rfl

private theorem featureAt_see (v : Int) (r : Regs) (f : Feature) :
    featureAt (Register.SEE.set v r) f = featureAt r f := rfl

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

namespace SqrdmlahScalar

structure Fields where
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
def rhs (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩

def geometry (x : Fields) : Option (LaneShape (8 <<< x.size.toNat)) :=
  if x.size == 0#2 || x.size == 3#2 then none else some (LaneShape.scalar x.size)

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => MulHighAcc.model g true false (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  .test (fun st => featureAt st.regs .FEAT_RDM)
    (match geometry x with
    | none => .raise (fun _ => .Error_Undefined ())
    | some g =>
         satProg (MulHighAcc.sites g true false) (dst x) (MulHighAcc.value g true false (dst x)
        (src x) (rhs x)))
    (.raise (fun _ => .Error_Undefined ()))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (if featureAt s.regs .FEAT_RDM then model x else sailThrow (.Error_Undefined ())) s =
      (prog x).run s := by
  cases hf : featureAt s.regs .FEAT_RDM
  · simp only [prog, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      hf, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [prog, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      hf, ↓reduceIte]
    cases eq : geometry x with
    | none => simp only [model, eq]; rfl
    | some g =>
      simp only [model, eq]
      exact satResult_run g.legal (MulHighAcc.model_run g true false (dst x) (src x)
          (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
  decode_sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      x.rd x.rn 0#1 x.rm x.size s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ =>
        if featureAt s.regs .FEAT_RDM then model x else sailThrow (.Error_Undefined ())) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals cases hf : featureAt s.regs .FEAT_RDM
  all_goals
    simp (config := { decide := true }) only [
  decode_sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
  ,
      geometry, model, Layout.fromEncoding, LaneShape.scalar, LaneShape.vector,
      MulHighAcc.model, Layout.bits, Layout.lanes, Layout.pairs, dataSize, Option.map,
      dst, src, rhs, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      nat, bind, EStateM.bind, HaveQRDMLAHExt, feature_run, hf,
      Bool.not_true, Bool.not_false] <;> rfl

theorem step_sqrdmlahScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
  Form.sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
        s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
  Form.sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
        =
      Form.value
  Form.sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
  )
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
  Form.sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
  )
          r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rm, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
  Form.sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
  )
          []))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨14, by change 14 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change
  decode_sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 5) (fld word 22 2) _ = _
  have fixed11 : fld word 11 1 = 0#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hrm, hrn, hrd, fixed11]
  exact decodeFields ⟨size, rm, rn, rd⟩ _

end SqrdmlahScalar

namespace SqrdmlahVector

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
  if x.size == 0#2 || x.size == 3#2 then none else (Layout.fromEncoding x.size (x.q ==
       1#1)).map LaneShape.vector

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => MulHighAcc.model g true false (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  .test (fun st => featureAt st.regs .FEAT_RDM)
    (match geometry x with
    | none => .raise (fun _ => .Error_Undefined ())
    | some g =>
         satProg (MulHighAcc.sites g true false) (dst x) (MulHighAcc.value g true false (dst x)
        (src x) (rhs x)))
    (.raise (fun _ => .Error_Undefined ()))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (if featureAt s.regs .FEAT_RDM then model x else sailThrow (.Error_Undefined ())) s =
      (prog x).run s := by
  cases hf : featureAt s.regs .FEAT_RDM
  · simp only [prog, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      hf, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [prog, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      hf, ↓reduceIte]
    cases eq : geometry x with
    | none => simp only [model, eq]; rfl
    | some g =>
      simp only [model, eq]
      exact satResult_run g.legal (MulHighAcc.model_run g true false (dst x) (src x)
          (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
  decode_sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      x.rd x.rn 0#1 x.rm x.size x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ =>
        if featureAt s.regs .FEAT_RDM then model x else sailThrow (.Error_Undefined ())) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨q, size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals cases hf : featureAt s.regs .FEAT_RDM
  all_goals
    simp (config := { decide := true }) only [
  decode_sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
  ,
      geometry, model, Layout.fromEncoding, LaneShape.scalar, LaneShape.vector,
      MulHighAcc.model, Layout.bits, Layout.lanes, Layout.pairs, dataSize, Option.map,
      dst, src, rhs, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      nat, bind, EStateM.bind, HaveQRDMLAHExt, feature_run, hf,
      Bool.not_true, Bool.not_false] <;> rfl

theorem step_sqrdmlahVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
  Form.sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
        s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
  Form.sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
        =
      Form.value
  Form.sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
  )
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
  Form.sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
  )
          r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rm, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
  Form.sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
  )
          []))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨15, by change 15 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change
  decode_sqrdmlah_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 5) (fld word 22 2)
        (fld word 30 1) _ = _
  have fixed11 : fld word 11 1 = 0#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hrm, hrn, hrd, fixed11]
  exact decodeFields ⟨q, size, rm, rn, rd⟩ _

end SqrdmlahVector

namespace SqrdmlshScalar

structure Fields where
  size : BitVec 2
  rm : BitVec 5
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩
def rhs (x : Fields) : Fin 32 := ⟨x.rm.toNat, x.rm.isLt⟩

def geometry (x : Fields) : Option (LaneShape (8 <<< x.size.toNat)) :=
  if x.size == 0#2 || x.size == 3#2 then none else some (LaneShape.scalar x.size)

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => MulHighAcc.model g true true (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  .test (fun st => featureAt st.regs .FEAT_RDM)
    (match geometry x with
    | none => .raise (fun _ => .Error_Undefined ())
    | some g =>
         satProg (MulHighAcc.sites g true true) (dst x) (MulHighAcc.value g true true (dst x)
        (src x) (rhs x)))
    (.raise (fun _ => .Error_Undefined ()))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (if featureAt s.regs .FEAT_RDM then model x else sailThrow (.Error_Undefined ())) s =
      (prog x).run s := by
  cases hf : featureAt s.regs .FEAT_RDM
  · simp only [prog, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      hf, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [prog, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      hf, ↓reduceIte]
    cases eq : geometry x with
    | none => simp only [model, eq]; rfl
    | some g =>
      simp only [model, eq]
      exact satResult_run g.legal (MulHighAcc.model_run g true true (dst x) (src x) (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
  decode_sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
      x.rd x.rn 1#1 x.rm x.size s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ =>
        if featureAt s.regs .FEAT_RDM then model x else sailThrow (.Error_Undefined ())) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals cases hf : featureAt s.regs .FEAT_RDM
  all_goals
    simp (config := { decide := true }) only [
  decode_sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
  ,
      geometry, model, Layout.fromEncoding, LaneShape.scalar, LaneShape.vector,
      MulHighAcc.model, Layout.bits, Layout.lanes, Layout.pairs, dataSize, Option.map,
      dst, src, rhs, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      nat, bind, EStateM.bind, HaveQRDMLAHExt, feature_run, hf,
      Bool.not_true, Bool.not_false] <;> rfl

theorem step_sqrdmlshScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
  Form.sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
        s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
  Form.sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
        =
      Form.value
  Form.sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
  )
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
  Form.sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
  )
          r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rm, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
  Form.sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
  )
          []))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨16, by change 16 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change
  decode_sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 5) (fld word 22 2) _ = _
  have fixed11 : fld word 11 1 = 1#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hrm, hrn, hrd, fixed11]
  exact decodeFields ⟨size, rm, rn, rd⟩ _

end SqrdmlshScalar

namespace SqrdmlshVector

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
  if x.size == 0#2 || x.size == 3#2 then none else (Layout.fromEncoding x.size (x.q ==
       1#1)).map LaneShape.vector

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => MulHighAcc.model g true true (dst x) (src x) (rhs x)

def prog (x : Fields) : Prog :=
  .test (fun st => featureAt st.regs .FEAT_RDM)
    (match geometry x with
    | none => .raise (fun _ => .Error_Undefined ())
    | some g =>
         satProg (MulHighAcc.sites g true true) (dst x) (MulHighAcc.value g true true (dst x)
        (src x) (rhs x)))
    (.raise (fun _ => .Error_Undefined ()))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    (if featureAt s.regs .FEAT_RDM then model x else sailThrow (.Error_Undefined ())) s =
      (prog x).run s := by
  cases hf : featureAt s.regs .FEAT_RDM
  · simp only [prog, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      hf, Bool.false_eq_true, ↓reduceIte]
    rfl
  · simp only [prog, Prog.run, bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get,
      hf, ↓reduceIte]
    cases eq : geometry x with
    | none => simp only [model, eq]; rfl
    | some g =>
      simp only [model, eq]
      exact satResult_run g.legal (MulHighAcc.model_run g true true (dst x) (src x) (rhs x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
  decode_sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
      x.rd x.rn 1#1 x.rm x.size x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ =>
        if featureAt s.regs .FEAT_RDM then model x else sailThrow (.Error_Undefined ())) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨q, size, rm, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals cases hf : featureAt s.regs .FEAT_RDM
  all_goals
    simp (config := { decide := true }) only [
  decode_sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
  ,
      geometry, model, Layout.fromEncoding, LaneShape.scalar, LaneShape.vector,
      MulHighAcc.model, Layout.bits, Layout.lanes, Layout.pairs, dataSize, Option.map,
      dst, src, rhs, BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte,
      nat, bind, EStateM.bind, HaveQRDMLAHExt, feature_run, hf,
      Bool.not_true, Bool.not_false] <;> rfl

theorem step_sqrdmlshVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm : BitVec 5) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
  Form.sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
        s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
  Form.sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
        =
      Form.value
  Form.sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
  )
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
  Form.sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
  )
          r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rm, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rm, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
  Form.sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
  )
          []))
  let segs := blocks (real := real) pc word
  have hseg : 12 < segs.length := by change 12 < 16; decide
  let arm := segs[12].get ⟨17, by change 17 < 32; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 12 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change
  decode_sqrdmlsh_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_mul_int_doubling_accum_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 5) (fld word 22 2)
        (fld word 30 1) _ = _
  have fixed11 : fld word 11 1 = 1#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hrm, hrn, hrd, fixed11]
  exact decodeFields ⟨q, size, rm, rn, rd⟩ _

end SqrdmlshVector

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatMulHighAcc
