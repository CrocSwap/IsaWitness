/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-! # `FormsStep` for `VectorArithmetic` saturating narrow
    (`VectorArithSatNarrowShrnB`; 6 forms; D1005 / D1006) -/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.SimdReg IsaWitness.Std.VectorLanes
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatResult
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowShrnB

def hiSize (hi : BitVec 4) : BitVec 2 :=
  if hi.toNat < 2 then 0#2 else if hi.toNat < 4 then 1#2 else if hi.toNat < 8 then 2#2 else 3#2

def laneWidth (hi : BitVec 4) : Int :=
  if hi.toNat < 2 then 8 else if hi.toNat < 4 then 16 else if hi.toNat < 8 then 32 else 64

def amount (hi : BitVec 4) (lo : BitVec 3) : VectorArithSatNarrowKernel.Shift :=
  ⟨2 * laneWidth hi - ((hi +++ lo).toNat : Int), by
    have hb := hi.isLt
    have lb := lo.isLt
    rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt lb, Nat.shiftLeft_eq]
    simp only [laneWidth, Nat.reducePow]
    split <;> (try split) <;> (try split) <;> omega⟩

private theorem highCases (hi : BitVec 4) :
    hi = 0#4 ∨ hi = 1#4 ∨ hi = 2#4 ∨ hi = 3#4 ∨ hi = 4#4 ∨ hi = 5#4 ∨ hi = 6#4 ∨ hi = 7#4 ∨
    hi = 8#4 ∨ hi = 9#4 ∨ hi = 10#4 ∨ hi = 11#4 ∨ hi = 12#4 ∨ hi = 13#4 ∨ hi = 14#4 ∨
    hi = 15#4 := by
  have bound := hi.isLt
  have values : hi.toNat = 0 ∨ hi.toNat = 1 ∨ hi.toNat = 2 ∨ hi.toNat = 3 ∨ hi.toNat = 4 ∨
      hi.toNat = 5 ∨ hi.toNat = 6 ∨ hi.toNat = 7 ∨ hi.toNat = 8 ∨ hi.toNat = 9 ∨
      hi.toNat = 10 ∨ hi.toNat = 11 ∨ hi.toNat = 12 ∨ hi.toNat = 13 ∨ hi.toNat = 14 ∨
      hi.toNat = 15 := by omega
  simpa only [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.reduceMod, Nat.reducePow] using values

private theorem width1 : _shl_int_general 8 (HighestSetBit 1#4) = 8 := by decide +kernel
private theorem width2 : _shl_int_general 8 (HighestSetBit 2#4) = 16 := by decide +kernel
private theorem width3 : _shl_int_general 8 (HighestSetBit 3#4) = 16 := by decide +kernel
private theorem width4 : _shl_int_general 8 (HighestSetBit 4#4) = 32 := by decide +kernel
private theorem width5 : _shl_int_general 8 (HighestSetBit 5#4) = 32 := by decide +kernel
private theorem width6 : _shl_int_general 8 (HighestSetBit 6#4) = 32 := by decide +kernel
private theorem width7 : _shl_int_general 8 (HighestSetBit 7#4) = 32 := by decide +kernel

variable [IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.SimdVectorStore.Add1.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

namespace SqrshrunScalar

structure Fields where
  immh : BitVec 4
  immb : BitVec 3
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected  (hi : BitVec 4) : Option (Geometry (8 <<< (hiSize hi).toNat)) :=
  if hi == 0#4 || (hiSize hi) == 3#2 then none else some (Geometry.scalar (hiSize hi))

def modelFor  (hi : BitVec 4) (lo : BitVec 3) (d n : Fin 32) : SailM Unit :=
  match selected hi with
  | none => sailThrow (.Error_Undefined ())
  | some g => ShiftUnsigned.model g true (amount hi lo) d n

def model (x : Fields) : SailM Unit := modelFor x.immh x.immb (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x.immh with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (ShiftUnsigned.sites g true (amount x.immh x.immb)) (dst x)
      (ShiftUnsigned.value g true (amount x.immh x.immb) (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x.immh with
  | none => simp only [model, modelFor, prog, eq]; rfl
  | some g =>
    simp only [model, modelFor, prog, eq]
    exact satResult_run g.legal (ShiftUnsigned.model_run g true (amount x.immh x.immb) (dst x)
        (src x)) s ready

private theorem decodeFields (d n : BitVec 5) (hi : BitVec 4) (lo : BitVec 3) (s : State) :
    decode_sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd d n 1#1 lo hi
        s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor hi lo ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases highCases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
        [decode_sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd,
        modelFor, selected, hiSize,
      Geometry.scalar, Geometry.vector, Geometry.lanes, LaneShape.scalar, LaneShape.vector,
      Placement.part, ShiftUnsigned.model, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, amount, laneWidth, Option.map,
      BitVec.reduceBEq, ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte,
      nat, bind, EStateM.bind, pure, EStateM.pure, width1, width2, width3, width4, width5,
          width6, width7] <;> rfl



theorem step_sqrshrunScalar {real : Type} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd =
      Form.value Form.sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd)
    (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨immh, immb, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨immh, immb, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨14, by change 14 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4) _ = _
  have fixed11 : fld word 11 1 = 1#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  rw [himmh, himmb, hrn, hrd, fixed11]
  exact decodeFields rd rn immh immb _

end SqrshrunScalar

namespace SqrshrunVector

structure Fields where
  q : BitVec 1
  immh : BitVec 4
  immb : BitVec 3
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected  (hi : BitVec 4) (q : BitVec 1) : Option (Geometry (dataSize (q == 1#1))) :=
  if hi == 0#4 || (hiSize hi) == 3#2 then none else (Layout.fromEncoding (hiSize hi) false).map
      (Geometry.vector (q == 1#1))

def modelFor  (hi : BitVec 4) (lo : BitVec 3) (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match selected hi q with
  | none => sailThrow (.Error_Undefined ())
  | some g => ShiftUnsigned.model g true (amount hi lo) d n

def model (x : Fields) : SailM Unit := modelFor x.immh x.immb x.q (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x.immh x.q with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (ShiftUnsigned.sites g true (amount x.immh x.immb)) (dst x)
      (ShiftUnsigned.value g true (amount x.immh x.immb) (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x.immh x.q with
  | none => simp only [model, modelFor, prog, eq]; rfl
  | some g =>
    simp only [model, modelFor, prog, eq]
    exact satResult_run g.legal (ShiftUnsigned.model_run g true (amount x.immh x.immb) (dst x)
        (src x)) s ready

private theorem decodeFields (d n : BitVec 5) (hi : BitVec 4) (lo : BitVec 3) (q : BitVec 1)
    (hnz : hi ≠ 0#4) (s : State) :
    decode_sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd d n 1#1 lo hi
        q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor hi lo q ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases highCases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  · exact False.elim (hnz rfl)
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only
        [decode_sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd,
        modelFor, selected, hiSize,
      Geometry.scalar, Geometry.vector, Geometry.lanes, LaneShape.scalar, LaneShape.vector,
      Placement.part, ShiftUnsigned.model, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, amount, laneWidth, Option.map,
      BitVec.reduceBEq, ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte,
      nat, bind, EStateM.bind, pure, EStateM.pure, width1, width2, width3, width4, width5,
          width6, width7] <;> rfl



theorem step_sqrshrunVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
        Form.sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd =
      Form.value Form.sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd)
    (hq : fld word 30 1 = q)
    (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd)
    (himmh_nz : immh ≠ 0#4) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, immh, immb, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, immh, immb, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨15, by change 15 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_sqrshrun_advsimd_aarch64_instrs_vector_shift_right_narrow_nonuniform_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4)
        (fld word 30 1) _ = _
  have fixed11 : fld word 11 1 = 1#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, himmh, himmb, hrn, hrd, fixed11]
  exact decodeFields rd rn immh immb q himmh_nz _

end SqrshrunVector

namespace UqshrnScalar

structure Fields where
  immh : BitVec 4
  immb : BitVec 3
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected  (hi : BitVec 4) : Option (Geometry (8 <<< (hiSize hi).toNat)) :=
  if hi == 0#4 || (hiSize hi) == 3#2 then none else some (Geometry.scalar (hiSize hi))

def modelFor  (hi : BitVec 4) (lo : BitVec 3) (d n : Fin 32) : SailM Unit :=
  match selected hi with
  | none => sailThrow (.Error_Undefined ())
  | some g => Shift.model g false (amount hi lo) true d n

def model (x : Fields) : SailM Unit := modelFor x.immh x.immb (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x.immh with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (Shift.sites g false (amount x.immh x.immb) true) (dst x)
      (Shift.value g false (amount x.immh x.immb) true (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x.immh with
  | none => simp only [model, modelFor, prog, eq]; rfl
  | some g =>
    simp only [model, modelFor, prog, eq]
    exact satResult_run g.legal (Shift.model_run g false (amount x.immh x.immb) true (dst x)
        (src x)) s ready

private theorem decodeFields (d n : BitVec 5) (hi : BitVec 4) (lo : BitVec 3) (s : State) :
    decode_uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd d n 0#1 lo hi 1#1
        s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor hi lo ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases highCases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only [decode_uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd,
        modelFor, selected, hiSize,
      Geometry.scalar, Geometry.vector, Geometry.lanes, LaneShape.scalar, LaneShape.vector,
      Placement.part, Shift.model, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, amount, laneWidth, Option.map,
      BitVec.reduceBEq, ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte,
      nat, bind, EStateM.bind, pure, EStateM.pure, width1, width2, width3, width4, width5,
          width6, width7] <;> rfl



theorem step_uqshrnScalar {real : Type} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd =
      Form.value Form.uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd)
    (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨immh, immb, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨immh, immb, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨12, by change 12 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4)
        (fld word 29 1) _ = _
  have fixed11 : fld word 11 1 = 0#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [himmh, himmb, hrn, hrd, fixed11, fixed29]
  exact decodeFields rd rn immh immb _

end UqshrnScalar

namespace UqshrnVector

structure Fields where
  q : BitVec 1
  immh : BitVec 4
  immb : BitVec 3
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected  (hi : BitVec 4) (q : BitVec 1) : Option (Geometry (dataSize (q == 1#1))) :=
  if hi == 0#4 || (hiSize hi) == 3#2 then none else (Layout.fromEncoding (hiSize hi) false).map
      (Geometry.vector (q == 1#1))

def modelFor  (hi : BitVec 4) (lo : BitVec 3) (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match selected hi q with
  | none => sailThrow (.Error_Undefined ())
  | some g => Shift.model g false (amount hi lo) true d n

def model (x : Fields) : SailM Unit := modelFor x.immh x.immb x.q (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x.immh x.q with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (Shift.sites g false (amount x.immh x.immb) true) (dst x)
      (Shift.value g false (amount x.immh x.immb) true (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x.immh x.q with
  | none => simp only [model, modelFor, prog, eq]; rfl
  | some g =>
    simp only [model, modelFor, prog, eq]
    exact satResult_run g.legal (Shift.model_run g false (amount x.immh x.immb) true (dst x)
        (src x)) s ready

private theorem decodeFields (d n : BitVec 5) (hi : BitVec 4) (lo : BitVec 3) (q : BitVec 1)
    (hnz : hi ≠ 0#4) (s : State) :
    decode_uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd d n 0#1 lo hi 1#1
        q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor hi lo q ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases highCases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  · exact False.elim (hnz rfl)
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only [decode_uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd,
        modelFor, selected, hiSize,
      Geometry.scalar, Geometry.vector, Geometry.lanes, LaneShape.scalar, LaneShape.vector,
      Placement.part, Shift.model, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, amount, laneWidth, Option.map,
      BitVec.reduceBEq, ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte,
      nat, bind, EStateM.bind, pure, EStateM.pure, width1, width2, width3, width4, width5,
          width6, width7] <;> rfl

private def guard82 : Guard :=
    .both (.slice 31 1 0#1) (.both (.slice 19 11 1504#11) (.slice 10 3 5#3))
private def guard83 : Guard :=
    .both (.slice 31 1 0#1) (.both (.slice 19 10 480#10) (.slice 10 2 1#2))
private def guard84 : Guard :=
    .both (.slice 31 1 0#1) (.both (.slice 19 11 1504#11) (.slice 10 2 1#2))

theorem step_uqshrnVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd =
      Form.value Form.uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd)
    (hq : fld word 30 1 = q)
    (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd)
    (himmh_nz : immh ≠ 0#4) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex Form.uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, immh, immb, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, immh, immb, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨13, by change 13 < 37; decide⟩
  have hrej : Rejects word [guard82, guard83, guard84] := by
    intro guard present
    apply Bool.eq_false_iff.mpr
    intro accepted
    simp only [List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl
    · exfalso; apply himmh_nz; rw [← himmh]
      simp only [guard82, Guard.test, Bool.and_eq_true] at accepted
      exact sliceOfMask (lo := 19) (len := 4) (maskOfSlice (beq_iff_eq.mp accepted.2.1)) (by decide)
    · exfalso; apply himmh_nz; rw [← himmh]
      simp only [guard83, Guard.test, Bool.and_eq_true] at accepted
      exact sliceOfMask (lo := 19) (len := 4) (maskOfSlice (beq_iff_eq.mp accepted.2.1)) (by decide)
    · exfalso; apply himmh_nz; rw [← himmh]
      simp only [guard84, Guard.test, Bool.and_eq_true] at accepted
      exact sliceOfMask (lo := 19) (len := 4) (maskOfSlice (beq_iff_eq.mp accepted.2.1)) (by decide)
  have hroute := decodeCertifiedWith (real := real) pc s 13 hseg none 926 arm pinned
    (restrictTop pinned (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    _ hrej (by decide +kernel) rfl
  rw [hroute]
  change decode_uqshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4) (fld word 29 1)
        (fld word 30 1) _ = _
  have fixed11 : fld word 11 1 = 0#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, himmh, himmb, hrn, hrd, fixed11, fixed29]
  exact decodeFields rd rn immh immb q himmh_nz _

end UqshrnVector

namespace UqrshrnScalar

structure Fields where
  immh : BitVec 4
  immb : BitVec 3
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected  (hi : BitVec 4) : Option (Geometry (8 <<< (hiSize hi).toNat)) :=
  if hi == 0#4 || (hiSize hi) == 3#2 then none else some (Geometry.scalar (hiSize hi))

def modelFor  (hi : BitVec 4) (lo : BitVec 3) (d n : Fin 32) : SailM Unit :=
  match selected hi with
  | none => sailThrow (.Error_Undefined ())
  | some g => Shift.model g true (amount hi lo) true d n

def model (x : Fields) : SailM Unit := modelFor x.immh x.immb (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x.immh with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (Shift.sites g true (amount x.immh x.immb) true) (dst x)
      (Shift.value g true (amount x.immh x.immb) true (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x.immh with
  | none => simp only [model, modelFor, prog, eq]; rfl
  | some g =>
    simp only [model, modelFor, prog, eq]
    exact satResult_run g.legal (Shift.model_run g true (amount x.immh x.immb) true (dst x)
        (src x)) s ready

private theorem decodeFields (d n : BitVec 5) (hi : BitVec 4) (lo : BitVec 3) (s : State) :
    decode_uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd d n 1#1 lo hi 1#1
        s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor hi lo ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases highCases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only [decode_uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd,
        modelFor, selected, hiSize,
      Geometry.scalar, Geometry.vector, Geometry.lanes, LaneShape.scalar, LaneShape.vector,
      Placement.part, Shift.model, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, amount, laneWidth, Option.map,
      BitVec.reduceBEq, ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte,
      nat, bind, EStateM.bind, pure, EStateM.pure, width1, width2, width3, width4, width5,
          width6, width7] <;> rfl



theorem step_uqrshrnScalar {real : Type} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd =
      Form.value Form.uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd)
    (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨immh, immb, rn, rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨immh, immb, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨10, by change 10 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4)
        (fld word 29 1) _ = _
  have fixed11 : fld word 11 1 = 1#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [himmh, himmb, hrn, hrd, fixed11, fixed29]
  exact decodeFields rd rn immh immb _

end UqrshrnScalar

namespace UqrshrnVector

structure Fields where
  q : BitVec 1
  immh : BitVec 4
  immb : BitVec 3
  rn : BitVec 5
  rd : BitVec 5

def dst (x : Fields) : Fin 32 := ⟨x.rd.toNat, x.rd.isLt⟩
def src (x : Fields) : Fin 32 := ⟨x.rn.toNat, x.rn.isLt⟩

def selected  (hi : BitVec 4) (q : BitVec 1) : Option (Geometry (dataSize (q == 1#1))) :=
  if hi == 0#4 || (hiSize hi) == 3#2 then none else (Layout.fromEncoding (hiSize hi) false).map
      (Geometry.vector (q == 1#1))

def modelFor  (hi : BitVec 4) (lo : BitVec 3) (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match selected hi q with
  | none => sailThrow (.Error_Undefined ())
  | some g => Shift.model g true (amount hi lo) true d n

def model (x : Fields) : SailM Unit := modelFor x.immh x.immb x.q (dst x) (src x)

def prog (x : Fields) : Prog :=
  match selected x.immh x.q with
  | none => .raise (fun _ => .Error_Undefined ())
  | some g => satProg (Shift.sites g true (amount x.immh x.immb) true) (dst x)
      (Shift.value g true (amount x.immh x.immb) true (dst x) (src x))

private theorem prog_run (x : Fields) (s : State)
    (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    model x s = (prog x).run s := by
  cases eq : selected x.immh x.q with
  | none => simp only [model, modelFor, prog, eq]; rfl
  | some g =>
    simp only [model, modelFor, prog, eq]
    exact satResult_run g.legal (Shift.model_run g true (amount x.immh x.immb) true (dst x)
        (src x)) s ready

private theorem decodeFields (d n : BitVec 5) (hi : BitVec 4) (lo : BitVec 3) (q : BitVec 1)
    (hnz : hi ≠ 0#4) (s : State) :
    decode_uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd d n 1#1 lo hi 1#1
        q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor hi lo q ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases highCases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl
  · exact False.elim (hnz rfl)
  all_goals rcases bit1_cases q with rfl | rfl
  all_goals
    simp (config := {decide :=
        true}) only [decode_uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd,
        modelFor, selected, hiSize,
      Geometry.scalar, Geometry.vector, Geometry.lanes, LaneShape.scalar, LaneShape.vector,
      Placement.part, Shift.model, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, amount, laneWidth, Option.map,
      BitVec.reduceBEq, ArmFull.assert, PreSail.assert, Bool.false_eq_true, Bool.true_eq,
          ↓reduceIte,
      nat, bind, EStateM.bind, pure, EStateM.pure, width1, width2, width3, width4, width5,
          width6, width7] <;> rfl



theorem step_uqrshrnVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn : BitVec 5) (rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady Form.uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
        Form.uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd =
      Form.value Form.uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd)
    (hq : fld word 30 1 = q)
    (himmh : fld word 19 4 = immh)
    (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn)
    (hrd : fld word 0 5 = rd)
    (himmh_nz : immh ≠ 0#4) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set
        (Form.seeIndex
          Form.uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd) r)
        [.bInt .SEE] (BtiStep.bumps [] (EodCases.eodW bti (prog ⟨q, immh, immb, rn,
          rd⟩)))).run s := by
  refine eodStep ready hbti ?_
    (prog_run ⟨q, immh, immb, rn,
        rd⟩ _ (IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts.preparedConfig
      ready (Form.seeIndex
          Form.uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd) []))
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨11, by change 11 < 37; decide⟩
  have hroute := simdDecodePlain (real := real) pc s 13 hseg arm pinned
    (by decide) (by decide) ready (by decide +kernel) rfl
  rw [hroute]
  change decode_uqrshrn_advsimd_aarch64_instrs_vector_shift_right_narrow_uniform_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 3) (fld word 19 4) (fld word 29 1)
        (fld word 30 1) _ = _
  have fixed11 : fld word 11 1 = 1#1 :=
    (sliceOfMask (lo := 11) (len := 1) pinned (by decide)).trans (by decide)
  have fixed29 : fld word 29 1 = 1#1 :=
    (sliceOfMask (lo := 29) (len := 1) pinned (by decide)).trans (by decide)
  rw [hq, himmh, himmb, hrn, hrd, fixed11, fixed29]
  exact decodeFields rd rn immh immb q himmh_nz _

end UqrshrnVector

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithSatNarrowShrnB
