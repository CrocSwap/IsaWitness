/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatKernelA
public import IsaWitness.ModelIface.Decode.FixedBits

/-! # `FormsStep` for `VectorArithmetic` saturating forms
    (`VectorArithSatMixedAdd`; D1005 / D1006) -/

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

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatMixedAdd

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]


namespace SuqaddScalar

structure Fields where
  size : BitVec 2
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def geometry (x : Fields) : Option (LaneShape (8 <<< x.size.toNat)) :=
  some (LaneShape.scalar x.size)

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => SatMixedAdd.model g false (dst x) (src x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g =>
       satProg (SatMixedAdd.sites g false) (dst x) (SatMixedAdd.value g false (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (SatMixedAdd.model_run g false (dst x) (src x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd
      x.rd x.rn x.size 0#1 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨size, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd,
      geometry, model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, SatMixedAdd.model, Layout.bits, Layout.lanes,
      Layout.pairs,
      dataSize, Option.map, dst, src, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_suqaddScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd =
      Form.value Form.suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd)
    (hsize : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd) []))
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨21, by change 21 < 36; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 14 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) _ = _
  have fixed29 : fld word 29 1 = 0#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hrn, hrd, fixed29]
  exact decodeFields ⟨size, rn, rd⟩ _

end SuqaddScalar

namespace SuqaddVector

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def geometry (x : Fields) : Option (LaneShape (dataSize (x.q == 1#1))) :=
  (Layout.fromEncoding x.size (x.q == 1#1)).map LaneShape.vector

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => SatMixedAdd.model g false (dst x) (src x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g =>
       satProg (SatMixedAdd.sites g false) (dst x) (SatMixedAdd.value g false (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (SatMixedAdd.model_run g false (dst x) (src x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd
      x.rd x.rn x.size 0#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨q, size, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd,
      geometry, model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, SatMixedAdd.model, Layout.bits, Layout.lanes,
      Layout.pairs,
      dataSize, Option.map, dst, src, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_suqaddVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd =
      Form.value Form.suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd) []))
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨22, by change 22 < 36; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 14 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_suqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  have fixed29 : fld word 29 1 = 0#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hrn, hrd, fixed29]
  exact decodeFields ⟨q, size, rn, rd⟩ _

end SuqaddVector

namespace UsqaddScalar

structure Fields where
  size : BitVec 2
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def geometry (x : Fields) : Option (LaneShape (8 <<< x.size.toNat)) :=
  some (LaneShape.scalar x.size)

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => SatMixedAdd.model g true (dst x) (src x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (SatMixedAdd.sites g true) (dst x) (SatMixedAdd.value g true (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (SatMixedAdd.model_run g true (dst x) (src x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd
      x.rd x.rn x.size 1#1 s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨size, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd,
      geometry, model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, SatMixedAdd.model, Layout.bits, Layout.lanes,
      Layout.pairs,
      dataSize, Option.map, dst, src, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_usqaddScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd =
      Form.value Form.usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd)
    (hsize : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨size, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨size, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd) []))
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨23, by change 23 < 36; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 14 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_sisd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) _ = _
  have fixed29 : fld word 29 1 = 1#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hsize, hrn, hrd, fixed29]
  exact decodeFields ⟨size, rn, rd⟩ _

end UsqaddScalar

namespace UsqaddVector

structure Fields where
  q : BitVec 1
  size : BitVec 2
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def geometry (x : Fields) : Option (LaneShape (dataSize (x.q == 1#1))) :=
  (Layout.fromEncoding x.size (x.q == 1#1)).map LaneShape.vector

def model (x : Fields) : SailM Unit :=
  match geometry x with
  | none => sailThrow (.Error_Undefined ())
  | some g => SatMixedAdd.model g true (dst x) (src x)

def prog (x : Fields) : Prog :=
  match geometry x with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (SatMixedAdd.sites g true) (dst x) (SatMixedAdd.value g true (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : geometry x with
  | none => simp only [model, prog, eq]; rfl
  | some g =>
    simp only [model, prog, eq]
    exact satResult_run g.legal (SatMixedAdd.model_run g true (dst x) (src x)) s ready

private theorem decodeFields (x : Fields) (s : State) :
    decode_usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd
      x.rd x.rn x.size 1#1 x.q s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => model x) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases x with ⟨q, size, rn, rd⟩
  rcases bit2_cases size with rfl | rfl | rfl | rfl
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide := true}) only [
      decode_usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd,
      geometry, model, Layout.fromEncoding,
      LaneShape.scalar, LaneShape.vector, SatMixedAdd.model, Layout.bits, Layout.lanes,
      Layout.pairs,
      dataSize, Option.map, dst, src, BitVec.reduceBEq,
      Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind] <;> rfl

theorem step_usqaddVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd =
      Form.value Form.usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd)
    (hq : fld word 30 1 = q)
    (hsize : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, size, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, size, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd) []))
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨24, by change 24 < 36; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 14 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_usqadd_advsimd_aarch64_instrs_vector_arithmetic_unary_add_saturating_simd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  have fixed29 : fld word 29 1 = 1#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, hsize, hrn, hrd, fixed29]
  exact decodeFields ⟨q, size, rn, rd⟩ _

end UsqaddVector

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatMixedAdd
