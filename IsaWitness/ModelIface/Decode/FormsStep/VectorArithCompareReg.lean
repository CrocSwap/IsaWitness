/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` register comparisons (12 forms, generated; D934 / D937)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareReg

def bitwiseResult (scalar andTest : Bool) (size : BitVec 2) (q : BitVec 1) (n m : Fin 32)
    (r : Regs) : BitVec (shapeWidth scalar (q == 1#1)) :=
  match shapeOf scalar (q == 1#1) size with
  | none => 0
  | some g => bitwiseShapeValue g andTest n m r

def bitwiseProg (scalar andTest : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  if (shapeOf scalar (q == 1#1) size).isSome then
    VectorResult.prog [4043, 4044, 4045, 4046] d (bitwiseResult scalar andTest size q n m)
  else .raise (fun _ => .Error_Undefined ())

def orderedResult (scalar cmpEq isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (n m : Fin 32) (r : Regs) : BitVec (shapeWidth scalar (q == 1#1)) :=
  match shapeOf scalar (q == 1#1) size with
  | none => 0
  | some g => orderedShapeValue g cmpEq isUnsigned n m r

def orderedProg (scalar cmpEq isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : Prog :=
  if (shapeOf scalar (q == 1#1) size).isSome then
    VectorResult.prog [4047, 4048, 4049, 4050] d
      (orderedResult scalar cmpEq isUnsigned size q n m)
  else .raise (fun _ => .Error_Undefined ())

private noncomputable def bitwiseModelFor (scalar andTest : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : SailM Unit :=
  match shapeOf scalar (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some g => bitwiseShapeModel g andTest d n m

private noncomputable def orderedModelFor (scalar cmpEq isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match shapeOf scalar (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some g => orderedShapeModel g cmpEq isUnsigned d n m

private theorem bitwiseModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (scalar andTest : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    bitwiseModelFor scalar andTest size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (bitwiseProg scalar andTest size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : shapeOf scalar (q == 1#1) size with
  | none =>
    simp only [bitwiseModelFor, bitwiseProg, hsh, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]; rfl
  | some g =>
    simp only [bitwiseModelFor, bitwiseProg, hsh, Option.isSome_some, ↓reduceIte]
    have hval : bitwiseResult scalar andTest size q n m = bitwiseShapeValue g andTest n m := by
      funext r; simp only [bitwiseResult, hsh]
    rw [hval]
    exact hVR.result_run g.legal (bitwiseShapeModel_run g andTest d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem orderedModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (scalar cmpEq isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    orderedModelFor scalar cmpEq isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (orderedProg scalar cmpEq isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : shapeOf scalar (q == 1#1) size with
  | none =>
    simp only [orderedModelFor, orderedProg, hsh, Option.isSome_none, Bool.false_eq_true,
      ↓reduceIte]; rfl
  | some g =>
    simp only [orderedModelFor, orderedProg, hsh, Option.isSome_some, ↓reduceIte]
    have hval : orderedResult scalar cmpEq isUnsigned size q n m =
        orderedShapeValue g cmpEq isUnsigned n m := by
      funext r; simp only [orderedResult, hsh]
    rw [hval]
    exact hVR.result_run g.legal (orderedShapeModel_run g cmpEq isUnsigned d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem bit1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  have h : x.toNat < 2 := x.isLt
  have : x.toNat = 0 ∨ x.toNat = 1 := by omega
  rcases this with h0 | h1
  · exact Or.inl (BitVec.eq_of_toNat_eq h0)
  · exact Or.inr (BitVec.eq_of_toNat_eq h1)

private theorem bit2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  have h : x.toNat < 4 := x.isLt
  have xs : x.toNat = 0 ∨ x.toNat = 1 ∨ x.toNat = 2 ∨ x.toNat = 3 := by omega
  rcases xs with h | h | h | h <;>
    · have hx : x = BitVec.ofNat 2 x.toNat := by simp
      rw [hx, h]; decide

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

theorem step_cmeqRegScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd
      = Form.value
      Form.cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd)
    (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (bitwiseProg true false size 0#1
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (bitwiseModelFor_run ready true false size 0#1
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨10, by change 10 < 41; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x7E208C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 137 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd
    (fld word 0 5) (fld word 5 5) (fld word 16 5)
    (fld word 22 2) (fld word 29 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd,
      bitwiseModelFor, bitwiseShapeModel, shapeOf, Shape.bits,
      Shape.lanes, shapeWidth, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_cmeqRegVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd
      = Form.value
      Form.cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (bitwiseProg false false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (bitwiseModelFor_run ready false false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨11, by change 11 < 41; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E208C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 138 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd
    (fld word 0 5) (fld word 5 5) (fld word 16 5)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmeq_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd,
      bitwiseModelFor, bitwiseShapeModel, shapeOf, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, Option.map, Shape.bits,
      Shape.lanes, shapeWidth, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_cmtstScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd
      = Form.value
      Form.cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd)
    (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (bitwiseProg true true size 0#1
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (bitwiseModelFor_run ready true true size 0#1
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨12, by change 12 < 41; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x5E208C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 139 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd
    (fld word 0 5) (fld word 5 5) (fld word 16 5)
    (fld word 22 2) (fld word 29 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_sisd,
      bitwiseModelFor, bitwiseShapeModel, shapeOf, Shape.bits,
      Shape.lanes, shapeWidth, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_cmtstVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd
      = Form.value
      Form.cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (bitwiseProg false true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (bitwiseModelFor_run ready false true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨13, by change 13 < 41; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E208C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 140 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd
    (fld word 0 5) (fld word 5 5) (fld word 16 5)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmtst_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_bitwise_simd,
      bitwiseModelFor, bitwiseShapeModel, shapeOf, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, Option.map, Shape.bits,
      Shape.lanes, shapeWidth, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_cmgeRegScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd
      = Form.value
      Form.cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd)
    (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (orderedProg true true false size 0#1
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (orderedModelFor_run ready true true false size 0#1
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨14, by change 14 < 41; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x5E203C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 141 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  have hop : fld word 11 1 = 1#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  change decode_cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd,
      orderedModelFor, orderedShapeModel, shapeOf, Shape.bits,
      Shape.lanes, shapeWidth, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_cmgeRegVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd
      = Form.value
      Form.cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (orderedProg false true false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (orderedModelFor_run ready false true false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨15, by change 15 < 41; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E203C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 142 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  have hop : fld word 11 1 = 1#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  change decode_cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmge_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd,
      orderedModelFor, orderedShapeModel, shapeOf, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, Option.map, Shape.bits,
      Shape.lanes, shapeWidth, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_cmgtRegScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd
      = Form.value
      Form.cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd)
    (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (orderedProg true false false size 0#1
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (orderedModelFor_run ready true false false size 0#1
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨16, by change 16 < 41; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x5E203400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 143 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  have hop : fld word 11 1 = 0#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  change decode_cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd,
      orderedModelFor, orderedShapeModel, shapeOf, Shape.bits,
      Shape.lanes, shapeWidth, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_cmgtRegVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd
      = Form.value
      Form.cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (orderedProg false false false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (orderedModelFor_run ready false false false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨17, by change 17 < 41; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E203400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 144 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  have hop : fld word 11 1 = 0#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  change decode_cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmgt_advsimd_reg_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd,
      orderedModelFor, orderedShapeModel, shapeOf, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, Option.map, Shape.bits,
      Shape.lanes, shapeWidth, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_cmhiScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd
      = Form.value
      Form.cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd)
    (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (orderedProg true false true size 0#1
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (orderedModelFor_run ready true false true size 0#1
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨18, by change 18 < 41; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x7E203400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 145 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  have hop : fld word 11 1 = 0#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  change decode_cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd,
      orderedModelFor, orderedShapeModel, shapeOf, Shape.bits,
      Shape.lanes, shapeWidth, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_cmhiVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd
      = Form.value
      Form.cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (orderedProg false false true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (orderedModelFor_run ready false false true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨19, by change 19 < 41; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E203400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 146 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  have hop : fld word 11 1 = 0#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  change decode_cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmhi_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd,
      orderedModelFor, orderedShapeModel, shapeOf, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, Option.map, Shape.bits,
      Shape.lanes, shapeWidth, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_cmhsScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd
      = Form.value
      Form.cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd)
    (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (orderedProg true true true size 0#1
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (orderedModelFor_run ready true true true size 0#1
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨20, by change 20 < 41; decide⟩
  have hp : word &&& 0xFF20FC00#32 = 0x7E203C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 147 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  have hop : fld word 11 1 = 1#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  change decode_cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_sisd,
      orderedModelFor, orderedShapeModel, shapeOf, Shape.bits,
      Shape.lanes, shapeWidth, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_cmhsVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd
      = Form.value
      Form.cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (orderedProg false true true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (orderedModelFor_run ready false true true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨21, by change 21 < 41; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E203C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 148 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  have hop : fld word 11 1 = 1#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  change decode_cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmhs_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_cmp_int_simd,
      orderedModelFor, orderedShapeModel, shapeOf, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, Option.map, Shape.bits,
      Shape.lanes, shapeWidth, BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat,
      BtiStep.bumpsState, List.foldl_nil, bind, EStateM.bind] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareReg
