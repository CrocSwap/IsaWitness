/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` immediate right shifts (scalar, 8 forms; D934 / D937)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightScalar


def scalarShiftResult (acc rnd uns : Bool) (immh : BitVec 4) (immb : BitVec 3) (d n : Fin 32)
    (r : Regs) : BitVec 64 :=
  match scalarShape immh with
  | none => 0
  | some g => shiftRightValue g (shiftAmount immh immb) acc rnd uns d n r

def scalarShiftProg (acc rnd uns : Bool) (immh : BitVec 4) (immb : BitVec 3) (d n : Fin 32) :
    Prog :=
  if (scalarShape immh).isSome then
    VectorResult.prog [4980, 4981] d (scalarShiftResult acc rnd uns immh immb d n)
  else .raise (fun _ => .Error_Undefined ())

private noncomputable def scalarShiftModelFor (acc rnd uns : Bool) (immh : BitVec 4)
    (immb : BitVec 3) (d n : Fin 32) : SailM Unit :=
  match scalarShape immh with
  | none => sailThrow (.Error_Undefined ())
  | some g => shiftRightModel g (shiftAmount immh immb) acc rnd uns d n

private theorem scalarShiftModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (acc rnd uns : Bool) (immh : BitVec 4) (immb : BitVec 3) (d n : Fin 32) :
    scalarShiftModelFor acc rnd uns immh immb d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (scalarShiftProg acc rnd uns immh immb d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : scalarShape immh with
  | none =>
    simp only [scalarShiftModelFor, scalarShiftProg, hsh, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]; rfl
  | some g =>
    have hne : immh ≠ 0#4 := by
      intro h0; subst h0; simp [scalarShape] at hsh
    simp only [scalarShiftModelFor, scalarShiftProg, hsh, Option.isSome_some, ↓reduceIte]
    have hval : scalarShiftResult acc rnd uns immh immb d n =
        shiftRightValue g (shiftAmount immh immb) acc rnd uns d n := by
      funext r; simp only [scalarShiftResult, hsh]
    rw [hval]
    exact hVR.result_run g.legal
      (shiftRightModel_run g (shiftAmount immh immb) (shiftAmount_pos immh immb hne) acc rnd uns
        d n) _ (hRdy.preparedConfig ready form.seeIndex [])

private theorem bit4_cases (x : BitVec 4) :
    x = 0#4 ∨ x = 1#4 ∨ x = 2#4 ∨ x = 3#4 ∨ x = 4#4 ∨ x = 5#4 ∨ x = 6#4 ∨ x = 7#4 ∨
    x = 8#4 ∨ x = 9#4 ∨ x = 10#4 ∨ x = 11#4 ∨ x = 12#4 ∨ x = 13#4 ∨ x = 14#4 ∨ x = 15#4 := by
  have h : x.toNat < 16 := x.isLt
  have xs : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 ∨
      x.toNat = 4 ∨ x.toNat = 5 ∨ x.toNat = 6 ∨ x.toNat = 7 ∨
      x.toNat = 8 ∨ x.toNat = 9 ∨ x.toNat = 10 ∨ x.toNat = 11 ∨
      x.toNat = 12 ∨ x.toNat = 13 ∨ x.toNat = 14 ∨ x.toNat = 15 := by omega
  rcases xs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    · have hx : x = BitVec.ofNat 4 x.toNat := by simp
      rw [hx, h]; decide

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

theorem step_srshrScalar {real : Type} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.srshr_advsimd_aarch64_instrs_vector_shift_right_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.srshr_advsimd_aarch64_instrs_vector_shift_right_sisd
      = Form.value
      Form.srshr_advsimd_aarch64_instrs_vector_shift_right_sisd)
    (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.srshr_advsimd_aarch64_instrs_vector_shift_right_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (scalarShiftProg false true false immh immb
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (scalarShiftModelFor_run ready false true false immh immb
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨1, by change 1 < 36; decide⟩
  have hp : word &&& 0xFF80FC00#32 = 0x5F002400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 951 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 1#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_srshr_advsimd_aarch64_instrs_vector_shift_right_sisd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_srshr_advsimd_aarch64_instrs_vector_shift_right_sisd,
      scalarShiftModelFor, shiftRightModel, scalarShape, shiftAmount, laneWidth,
      Shape.bits, Shape.lanes, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_srsraScalar {real : Type} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.srsra_advsimd_aarch64_instrs_vector_shift_right_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.srsra_advsimd_aarch64_instrs_vector_shift_right_sisd
      = Form.value
      Form.srsra_advsimd_aarch64_instrs_vector_shift_right_sisd)
    (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.srsra_advsimd_aarch64_instrs_vector_shift_right_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (scalarShiftProg true true false immh immb
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (scalarShiftModelFor_run ready true true false immh immb
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨3, by change 3 < 36; decide⟩
  have hp : word &&& 0xFF80FC00#32 = 0x5F003400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 953 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 1#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_srsra_advsimd_aarch64_instrs_vector_shift_right_sisd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_srsra_advsimd_aarch64_instrs_vector_shift_right_sisd,
      scalarShiftModelFor, shiftRightModel, scalarShape, shiftAmount, laneWidth,
      Shape.bits, Shape.lanes, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_sshrScalar {real : Type} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sshr_advsimd_aarch64_instrs_vector_shift_right_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sshr_advsimd_aarch64_instrs_vector_shift_right_sisd
      = Form.value
      Form.sshr_advsimd_aarch64_instrs_vector_shift_right_sisd)
    (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sshr_advsimd_aarch64_instrs_vector_shift_right_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (scalarShiftProg false false false immh immb
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (scalarShiftModelFor_run ready false false false immh immb
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨5, by change 5 < 36; decide⟩
  have hp : word &&& 0xFF80FC00#32 = 0x5F000400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 955 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 0#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_sshr_advsimd_aarch64_instrs_vector_shift_right_sisd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_sshr_advsimd_aarch64_instrs_vector_shift_right_sisd,
      scalarShiftModelFor, shiftRightModel, scalarShape, shiftAmount, laneWidth,
      Shape.bits, Shape.lanes, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_ssraScalar {real : Type} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.ssra_advsimd_aarch64_instrs_vector_shift_right_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.ssra_advsimd_aarch64_instrs_vector_shift_right_sisd
      = Form.value
      Form.ssra_advsimd_aarch64_instrs_vector_shift_right_sisd)
    (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.ssra_advsimd_aarch64_instrs_vector_shift_right_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (scalarShiftProg true false false immh immb
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (scalarShiftModelFor_run ready true false false immh immb
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨7, by change 7 < 36; decide⟩
  have hp : word &&& 0xFF80FC00#32 = 0x5F001400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 957 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 0#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_ssra_advsimd_aarch64_instrs_vector_shift_right_sisd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_ssra_advsimd_aarch64_instrs_vector_shift_right_sisd,
      scalarShiftModelFor, shiftRightModel, scalarShape, shiftAmount, laneWidth,
      Shape.bits, Shape.lanes, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_urshrScalar {real : Type} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.urshr_advsimd_aarch64_instrs_vector_shift_right_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.urshr_advsimd_aarch64_instrs_vector_shift_right_sisd
      = Form.value
      Form.urshr_advsimd_aarch64_instrs_vector_shift_right_sisd)
    (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.urshr_advsimd_aarch64_instrs_vector_shift_right_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (scalarShiftProg false true true immh immb
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (scalarShiftModelFor_run ready false true true immh immb
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨9, by change 9 < 36; decide⟩
  have hp : word &&& 0xFF80FC00#32 = 0x7F002400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 959 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 1#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_urshr_advsimd_aarch64_instrs_vector_shift_right_sisd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_urshr_advsimd_aarch64_instrs_vector_shift_right_sisd,
      scalarShiftModelFor, shiftRightModel, scalarShape, shiftAmount, laneWidth,
      Shape.bits, Shape.lanes, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_ursraScalar {real : Type} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.ursra_advsimd_aarch64_instrs_vector_shift_right_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.ursra_advsimd_aarch64_instrs_vector_shift_right_sisd
      = Form.value
      Form.ursra_advsimd_aarch64_instrs_vector_shift_right_sisd)
    (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.ursra_advsimd_aarch64_instrs_vector_shift_right_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (scalarShiftProg true true true immh immb
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (scalarShiftModelFor_run ready true true true immh immb
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨11, by change 11 < 36; decide⟩
  have hp : word &&& 0xFF80FC00#32 = 0x7F003400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 961 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 1#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_ursra_advsimd_aarch64_instrs_vector_shift_right_sisd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_ursra_advsimd_aarch64_instrs_vector_shift_right_sisd,
      scalarShiftModelFor, shiftRightModel, scalarShape, shiftAmount, laneWidth,
      Shape.bits, Shape.lanes, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_ushrScalar {real : Type} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.ushr_advsimd_aarch64_instrs_vector_shift_right_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.ushr_advsimd_aarch64_instrs_vector_shift_right_sisd
      = Form.value
      Form.ushr_advsimd_aarch64_instrs_vector_shift_right_sisd)
    (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.ushr_advsimd_aarch64_instrs_vector_shift_right_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (scalarShiftProg false false true immh immb
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (scalarShiftModelFor_run ready false false true immh immb
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨13, by change 13 < 36; decide⟩
  have hp : word &&& 0xFF80FC00#32 = 0x7F000400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 963 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 0#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_ushr_advsimd_aarch64_instrs_vector_shift_right_sisd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_ushr_advsimd_aarch64_instrs_vector_shift_right_sisd,
      scalarShiftModelFor, shiftRightModel, scalarShape, shiftAmount, laneWidth,
      Shape.bits, Shape.lanes, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_usraScalar {real : Type} [Sail.SailReal real]
    (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.usra_advsimd_aarch64_instrs_vector_shift_right_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.usra_advsimd_aarch64_instrs_vector_shift_right_sisd
      = Form.value
      Form.usra_advsimd_aarch64_instrs_vector_shift_right_sisd)
    (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.usra_advsimd_aarch64_instrs_vector_shift_right_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (scalarShiftProg true false true immh immb
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (scalarShiftModelFor_run ready true false true immh immb
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨15, by change 15 < 36; decide⟩
  have hp : word &&& 0xFF80FC00#32 = 0x7F001400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 14 hseg none 965 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 0#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_usra_advsimd_aarch64_instrs_vector_shift_right_sisd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_usra_advsimd_aarch64_instrs_vector_shift_right_sisd,
      scalarShiftModelFor, shiftRightModel, scalarShape, shiftAmount, laneWidth,
      Shape.bits, Shape.lanes, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightScalar
