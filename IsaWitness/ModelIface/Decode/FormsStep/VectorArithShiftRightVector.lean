/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` immediate right shifts (vector, 8 forms; D934 / D937)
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

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightVector


def vectorShiftResult (acc rnd uns : Bool) (immh : BitVec 4) (immb : BitVec 3) (q : BitVec 1)
    (d n : Fin 32) (r : Regs) : BitVec (dataSize (q == 1#1)) :=
  match vectorShape immh q with
  | none => 0
  | some g => shiftRightValue g (shiftAmount immh immb) acc rnd uns d n r

def vectorShiftProg (acc rnd uns : Bool) (immh : BitVec 4) (immb : BitVec 3) (q : BitVec 1)
    (d n : Fin 32) : Prog :=
  if (vectorShape immh q).isSome then
    VectorResult.prog [4980, 4981] d (vectorShiftResult acc rnd uns immh immb q d n)
  else .raise (fun _ => .Error_Undefined ())

private noncomputable def vectorShiftModelFor (acc rnd uns : Bool) (immh : BitVec 4)
    (immb : BitVec 3) (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match vectorShape immh q with
  | none => sailThrow (.Error_Undefined ())
  | some g => shiftRightModel g (shiftAmount immh immb) acc rnd uns d n

private theorem vectorShiftModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (acc rnd uns : Bool) (immh : BitVec 4) (hne : immh ≠ 0#4) (immb : BitVec 3) (q : BitVec 1)
    (d n : Fin 32) :
    vectorShiftModelFor acc rnd uns immh immb q d n
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (vectorShiftProg acc rnd uns immh immb q d n).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : vectorShape immh q with
  | none =>
    simp only [vectorShiftModelFor, vectorShiftProg, hsh, Option.isSome_none,
      Bool.false_eq_true, ↓reduceIte]; rfl
  | some g =>
    simp only [vectorShiftModelFor, vectorShiftProg, hsh, Option.isSome_some, ↓reduceIte]
    have hval : vectorShiftResult acc rnd uns immh immb q d n =
        shiftRightValue g (shiftAmount immh immb) acc rnd uns d n := by
      funext r; simp only [vectorShiftResult, hsh]
    rw [hval]
    exact hVR.result_run g.legal
      (shiftRightModel_run g (shiftAmount immh immb) (shiftAmount_pos immh immb hne) acc rnd uns
        d n) _ (hRdy.preparedConfig ready form.seeIndex [])

private theorem width1 : _shl_int_general 8 (HighestSetBit 1#4) = 8 := by decide +kernel
private theorem width2 : _shl_int_general 8 (HighestSetBit 2#4) = 16 := by decide +kernel
private theorem width3 : _shl_int_general 8 (HighestSetBit 3#4) = 16 := by decide +kernel
private theorem width4 : _shl_int_general 8 (HighestSetBit 4#4) = 32 := by decide +kernel
private theorem width5 : _shl_int_general 8 (HighestSetBit 5#4) = 32 := by decide +kernel
private theorem width6 : _shl_int_general 8 (HighestSetBit 6#4) = 32 := by decide +kernel
private theorem width7 : _shl_int_general 8 (HighestSetBit 7#4) = 32 := by decide +kernel
private theorem width8 : _shl_int_general 8 (HighestSetBit 8#4) = 64 := by decide +kernel
private theorem width9 : _shl_int_general 8 (HighestSetBit 9#4) = 64 := by decide +kernel
private theorem width10 : _shl_int_general 8 (HighestSetBit 10#4) = 64 := by decide +kernel
private theorem width11 : _shl_int_general 8 (HighestSetBit 11#4) = 64 := by decide +kernel
private theorem width12 : _shl_int_general 8 (HighestSetBit 12#4) = 64 := by decide +kernel
private theorem width13 : _shl_int_general 8 (HighestSetBit 13#4) = 64 := by decide +kernel
private theorem width14 : _shl_int_general 8 (HighestSetBit 14#4) = 64 := by decide +kernel
private theorem width15 : _shl_int_general 8 (HighestSetBit 15#4) = 64 := by decide +kernel

private theorem bit1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have h : x.toNat < 2 := x.isLt
  have : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases this with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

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

theorem step_srshrVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.srshr_advsimd_aarch64_instrs_vector_shift_right_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.srshr_advsimd_aarch64_instrs_vector_shift_right_simd
      = Form.value
      Form.srshr_advsimd_aarch64_instrs_vector_shift_right_simd)
    (hne : immh ≠ 0#4)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.srshr_advsimd_aarch64_instrs_vector_shift_right_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (vectorShiftProg false true false immh immb q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (vectorShiftModelFor_run ready false true false immh hne immb q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨2, by change 2 < 36; decide⟩
  have hp : word &&& 0xBF80FC00#32 = 0x0F002400#32 := pinned
  have hrej : Rejects word asimdimmGuards :=
    rejects_asimdimm (by rw [← himmh] at hne; exact hne)
  have hroute := decodeCertifiedWith (real := real) pc s 14 hseg none 952 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    asimdimmGuards hrej (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 1#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_srshr_advsimd_aarch64_instrs_vector_shift_right_simd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  all_goals
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_srshr_advsimd_aarch64_instrs_vector_shift_right_simd,
      vectorShiftModelFor, shiftRightModel, vectorShape, shiftAmount, laneWidth,
      Layout.fromEncoding, Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes,
      dataSize, Option.map, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind, pure, EStateM.pure,
      width1, width2, width3, width4, width5, width6, width7, width8, width9, width10,
      width11, width12, width13, width14, width15] <;> rfl

theorem step_srsraVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.srsra_advsimd_aarch64_instrs_vector_shift_right_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.srsra_advsimd_aarch64_instrs_vector_shift_right_simd
      = Form.value
      Form.srsra_advsimd_aarch64_instrs_vector_shift_right_simd)
    (hne : immh ≠ 0#4)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.srsra_advsimd_aarch64_instrs_vector_shift_right_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (vectorShiftProg true true false immh immb q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (vectorShiftModelFor_run ready true true false immh hne immb q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨4, by change 4 < 36; decide⟩
  have hp : word &&& 0xBF80FC00#32 = 0x0F003400#32 := pinned
  have hrej : Rejects word asimdimmGuards :=
    rejects_asimdimm (by rw [← himmh] at hne; exact hne)
  have hroute := decodeCertifiedWith (real := real) pc s 14 hseg none 954 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    asimdimmGuards hrej (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 1#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_srsra_advsimd_aarch64_instrs_vector_shift_right_simd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  all_goals
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_srsra_advsimd_aarch64_instrs_vector_shift_right_simd,
      vectorShiftModelFor, shiftRightModel, vectorShape, shiftAmount, laneWidth,
      Layout.fromEncoding, Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes,
      dataSize, Option.map, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind, pure, EStateM.pure,
      width1, width2, width3, width4, width5, width6, width7, width8, width9, width10,
      width11, width12, width13, width14, width15] <;> rfl

theorem step_sshrVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sshr_advsimd_aarch64_instrs_vector_shift_right_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sshr_advsimd_aarch64_instrs_vector_shift_right_simd
      = Form.value
      Form.sshr_advsimd_aarch64_instrs_vector_shift_right_simd)
    (hne : immh ≠ 0#4)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sshr_advsimd_aarch64_instrs_vector_shift_right_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (vectorShiftProg false false false immh immb q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (vectorShiftModelFor_run ready false false false immh hne immb q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨6, by change 6 < 36; decide⟩
  have hp : word &&& 0xBF80FC00#32 = 0x0F000400#32 := pinned
  have hrej : Rejects word asimdimmGuards :=
    rejects_asimdimm (by rw [← himmh] at hne; exact hne)
  have hroute := decodeCertifiedWith (real := real) pc s 14 hseg none 956 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    asimdimmGuards hrej (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 0#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_sshr_advsimd_aarch64_instrs_vector_shift_right_simd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  all_goals
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_sshr_advsimd_aarch64_instrs_vector_shift_right_simd,
      vectorShiftModelFor, shiftRightModel, vectorShape, shiftAmount, laneWidth,
      Layout.fromEncoding, Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes,
      dataSize, Option.map, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind, pure, EStateM.pure,
      width1, width2, width3, width4, width5, width6, width7, width8, width9, width10,
      width11, width12, width13, width14, width15] <;> rfl

theorem step_ssraVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.ssra_advsimd_aarch64_instrs_vector_shift_right_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.ssra_advsimd_aarch64_instrs_vector_shift_right_simd
      = Form.value
      Form.ssra_advsimd_aarch64_instrs_vector_shift_right_simd)
    (hne : immh ≠ 0#4)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.ssra_advsimd_aarch64_instrs_vector_shift_right_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (vectorShiftProg true false false immh immb q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (vectorShiftModelFor_run ready true false false immh hne immb q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨8, by change 8 < 36; decide⟩
  have hp : word &&& 0xBF80FC00#32 = 0x0F001400#32 := pinned
  have hrej : Rejects word asimdimmGuards :=
    rejects_asimdimm (by rw [← himmh] at hne; exact hne)
  have hroute := decodeCertifiedWith (real := real) pc s 14 hseg none 958 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    asimdimmGuards hrej (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 0#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_ssra_advsimd_aarch64_instrs_vector_shift_right_simd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  all_goals
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_ssra_advsimd_aarch64_instrs_vector_shift_right_simd,
      vectorShiftModelFor, shiftRightModel, vectorShape, shiftAmount, laneWidth,
      Layout.fromEncoding, Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes,
      dataSize, Option.map, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind, pure, EStateM.pure,
      width1, width2, width3, width4, width5, width6, width7, width8, width9, width10,
      width11, width12, width13, width14, width15] <;> rfl

theorem step_urshrVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.urshr_advsimd_aarch64_instrs_vector_shift_right_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.urshr_advsimd_aarch64_instrs_vector_shift_right_simd
      = Form.value
      Form.urshr_advsimd_aarch64_instrs_vector_shift_right_simd)
    (hne : immh ≠ 0#4)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.urshr_advsimd_aarch64_instrs_vector_shift_right_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (vectorShiftProg false true true immh immb q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (vectorShiftModelFor_run ready false true true immh hne immb q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨10, by change 10 < 36; decide⟩
  have hp : word &&& 0xBF80FC00#32 = 0x2F002400#32 := pinned
  have hrej : Rejects word asimdimmGuards :=
    rejects_asimdimm (by rw [← himmh] at hne; exact hne)
  have hroute := decodeCertifiedWith (real := real) pc s 14 hseg none 960 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    asimdimmGuards hrej (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 1#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_urshr_advsimd_aarch64_instrs_vector_shift_right_simd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  all_goals
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_urshr_advsimd_aarch64_instrs_vector_shift_right_simd,
      vectorShiftModelFor, shiftRightModel, vectorShape, shiftAmount, laneWidth,
      Layout.fromEncoding, Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes,
      dataSize, Option.map, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind, pure, EStateM.pure,
      width1, width2, width3, width4, width5, width6, width7, width8, width9, width10,
      width11, width12, width13, width14, width15] <;> rfl

theorem step_ursraVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.ursra_advsimd_aarch64_instrs_vector_shift_right_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.ursra_advsimd_aarch64_instrs_vector_shift_right_simd
      = Form.value
      Form.ursra_advsimd_aarch64_instrs_vector_shift_right_simd)
    (hne : immh ≠ 0#4)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.ursra_advsimd_aarch64_instrs_vector_shift_right_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (vectorShiftProg true true true immh immb q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (vectorShiftModelFor_run ready true true true immh hne immb q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨12, by change 12 < 36; decide⟩
  have hp : word &&& 0xBF80FC00#32 = 0x2F003400#32 := pinned
  have hrej : Rejects word asimdimmGuards :=
    rejects_asimdimm (by rw [← himmh] at hne; exact hne)
  have hroute := decodeCertifiedWith (real := real) pc s 14 hseg none 962 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    asimdimmGuards hrej (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 1#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_ursra_advsimd_aarch64_instrs_vector_shift_right_simd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  all_goals
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_ursra_advsimd_aarch64_instrs_vector_shift_right_simd,
      vectorShiftModelFor, shiftRightModel, vectorShape, shiftAmount, laneWidth,
      Layout.fromEncoding, Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes,
      dataSize, Option.map, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind, pure, EStateM.pure,
      width1, width2, width3, width4, width5, width6, width7, width8, width9, width10,
      width11, width12, width13, width14, width15] <;> rfl

theorem step_ushrVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.ushr_advsimd_aarch64_instrs_vector_shift_right_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.ushr_advsimd_aarch64_instrs_vector_shift_right_simd
      = Form.value
      Form.ushr_advsimd_aarch64_instrs_vector_shift_right_simd)
    (hne : immh ≠ 0#4)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.ushr_advsimd_aarch64_instrs_vector_shift_right_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (vectorShiftProg false false true immh immb q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (vectorShiftModelFor_run ready false false true immh hne immb q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨14, by change 14 < 36; decide⟩
  have hp : word &&& 0xBF80FC00#32 = 0x2F000400#32 := pinned
  have hrej : Rejects word asimdimmGuards :=
    rejects_asimdimm (by rw [← himmh] at hne; exact hne)
  have hroute := decodeCertifiedWith (real := real) pc s 14 hseg none 964 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    asimdimmGuards hrej (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 0#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_ushr_advsimd_aarch64_instrs_vector_shift_right_simd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  all_goals
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_ushr_advsimd_aarch64_instrs_vector_shift_right_simd,
      vectorShiftModelFor, shiftRightModel, vectorShape, shiftAmount, laneWidth,
      Layout.fromEncoding, Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes,
      dataSize, Option.map, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind, pure, EStateM.pure,
      width1, width2, width3, width4, width5, width6, width7, width8, width9, width10,
      width11, width12, width13, width14, width15] <;> rfl

theorem step_usraVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (immh : BitVec 4) (immb : BitVec 3) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.usra_advsimd_aarch64_instrs_vector_shift_right_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.usra_advsimd_aarch64_instrs_vector_shift_right_simd
      = Form.value
      Form.usra_advsimd_aarch64_instrs_vector_shift_right_simd)
    (hne : immh ≠ 0#4)
    (hq : fld word 30 1 = q) (himmh : fld word 19 4 = immh) (himmb : fld word 16 3 = immb)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.usra_advsimd_aarch64_instrs_vector_shift_right_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (vectorShiftProg true false true immh immb q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (vectorShiftModelFor_run ready true false true immh hne immb q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 14 < segs.length := by change 14 < 16; decide
  let arm := segs[14].get ⟨16, by change 16 < 36; decide⟩
  have hp : word &&& 0xBF80FC00#32 = 0x2F001400#32 := pinned
  have hrej : Rejects word asimdimmGuards :=
    rejects_asimdimm (by rw [← himmh] at hne; exact hne)
  have hroute := decodeCertifiedWith (real := real) pc s 14 hseg none 966 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    asimdimmGuards hrej (by decide +kernel) rfl
  rw [hroute]
  have ho0 : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have ho1 : fld word 13 1 = 0#1 := sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_usra_advsimd_aarch64_instrs_vector_shift_right_simd
    (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 1)
    (fld word 16 3) (fld word 19 4) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, ho0, ho1, himmb, himmh, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit4_cases immh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  all_goals
    rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_usra_advsimd_aarch64_instrs_vector_shift_right_simd,
      vectorShiftModelFor, shiftRightModel, vectorShape, shiftAmount, laneWidth,
      Layout.fromEncoding, Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes,
      dataSize, Option.map, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind, pure, EStateM.pure,
      width1, width2, width3, width4, width5, width6, width7, width8, width9, width10,
      width11, width12, width13, width14, width15] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithShiftRightVector
