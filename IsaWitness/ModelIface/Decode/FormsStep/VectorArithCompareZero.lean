/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` zero comparisons (10 forms, generated; D934 / D937)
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

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareZero

def zeroResult (scalar : Bool) (cmp : CompareOp) (size : BitVec 2) (q : BitVec 1) (n : Fin 32)
    (r : Regs) : BitVec (shapeWidth scalar (q == 1#1)) :=
  match shapeOf scalar (q == 1#1) size with
  | none => 0
  | some g => zeroShapeValue g cmp n r

def zeroProg (scalar negFam : Bool) (cmp : CompareOp) (size : BitVec 2) (q : BitVec 1)
    (d n : Fin 32) : Prog :=
  if (shapeOf scalar (q == 1#1) size).isSome then
    VectorResult.prog (zeroSites negFam) d (zeroResult scalar cmp size q n)
  else .raise (fun _ => .Error_Undefined ())

def zeroPreSites (scalar : Bool) (site : Option Nat) (size : BitVec 2) (q : BitVec 1) : List Nat :=
  match site with
  | none => []
  | some k => if (shapeOf scalar (q == 1#1) size).isSome then [k] else []

private noncomputable def zeroModelFor (scalar negFam : Bool) (cmp : CompareOp) (size : BitVec 2)
    (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  match shapeOf scalar (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some g => zeroShapeModel g negFam cmp d n

private theorem zeroModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (scalar negFam : Bool) (site : Option Nat) (cmp : CompareOp) (size : BitVec 2) (q : BitVec 1)
    (d n : Fin 32) :
    zeroModelFor scalar negFam cmp size q d n
      (BtiStep.bumpsState (zeroPreSites scalar site size q)
        { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (zeroProg scalar negFam cmp size q d n).run
      (BtiStep.bumpsState (zeroPreSites scalar site size q)
        { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : shapeOf scalar (q == 1#1) size with
  | none =>
    simp only [zeroModelFor, zeroProg, hsh, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]; rfl
  | some g =>
    simp only [zeroModelFor, zeroProg, hsh, Option.isSome_some, ↓reduceIte]
    have hval : zeroResult scalar cmp size q n = zeroShapeValue g cmp n := by
      funext r; simp only [zeroResult, hsh]
    rw [hval]
    exact hVR.result_run g.legal (zeroShapeModel_run g negFam cmp d n) _
      (hRdy.preparedConfig ready form.seeIndex (zeroPreSites scalar site size q))

private theorem drawCmpOp (site : Nat) (s : State) :
    ∃ a, ((do (undefined_CompareOp (← PreSail.occLabel site) ())) : SailM CompareOp) s =
      .ok a (bumpState site s) := ⟨_, rfl⟩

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

theorem step_cmeqZeroScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd
      = Form.value
      Form.cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd)
    (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps (zeroPreSites true (some 4035) size 0#1) (EodCases.eodW bti
          (zeroProg true false .CompareOp_EQ size 0#1 ⟨rd.toNat, rd.isLt⟩
            ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (zeroModelFor_run ready true false (some 4035) .CompareOp_EQ size 0#1
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨2, by change 2 < 41; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x5E209800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 129 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 12 1 = 1#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd
    (fld word 0 5) (fld word 5 5) (fld word 12 1)
    (fld word 22 2) (fld word 29 1) _ = _
  rw [hrd, hrn, hop, hsz, hu]
  let st := { s with regs := Register.SEE.set 129 s.regs }
  obtain ⟨_, hdraw⟩ := drawCmpOp 4035 st
  have hchoice : (match PreSail.occLabel 4035 st with
      | .ok a u => undefined_CompareOp a () u | .error e u => .error e u) =
      .ok _ (bumpState 4035 st) := hdraw
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd,
      hchoice, zeroModelFor, zeroShapeModel, zeroPreSites,
      shapeOf, Shape.bits, Shape.lanes, shapeWidth,
      Option.isSome_some, Option.isSome_none, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      bind, EStateM.bind, pure, EStateM.pure] <;> rfl

theorem step_cmeqZeroVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd
      = Form.value
      Form.cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps (zeroPreSites false (some 4036) size q) (EodCases.eodW bti
          (zeroProg false false .CompareOp_EQ size q ⟨rd.toNat, rd.isLt⟩
            ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (zeroModelFor_run ready false false (some 4036) .CompareOp_EQ size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨3, by change 3 < 41; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x0E209800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 130 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 12 1 = 1#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd
    (fld word 0 5) (fld word 5 5) (fld word 12 1)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  let st := { s with regs := Register.SEE.set 130 s.regs }
  obtain ⟨_, hdraw⟩ := drawCmpOp 4036 st
  have hchoice : (match PreSail.occLabel 4036 st with
      | .ok a u => undefined_CompareOp a () u | .error e u => .error e u) =
      .ok _ (bumpState 4036 st) := hdraw
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmeq_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd,
      hchoice, zeroModelFor, zeroShapeModel, zeroPreSites,
      shapeOf, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, Option.map, Shape.bits, Shape.lanes, shapeWidth,
      Option.isSome_some, Option.isSome_none, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      bind, EStateM.bind, pure, EStateM.pure] <;> rfl

theorem step_cmgeZeroScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd
      = Form.value
      Form.cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd)
    (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps (zeroPreSites true (some 4037) size 0#1) (EodCases.eodW bti
          (zeroProg true false .CompareOp_GE size 0#1 ⟨rd.toNat, rd.isLt⟩
            ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (zeroModelFor_run ready true false (some 4037) .CompareOp_GE size 0#1
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨4, by change 4 < 41; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x7E208800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 131 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 12 1 = 0#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd
    (fld word 0 5) (fld word 5 5) (fld word 12 1)
    (fld word 22 2) (fld word 29 1) _ = _
  rw [hrd, hrn, hop, hsz, hu]
  let st := { s with regs := Register.SEE.set 131 s.regs }
  obtain ⟨_, hdraw⟩ := drawCmpOp 4037 st
  have hchoice : (match PreSail.occLabel 4037 st with
      | .ok a u => undefined_CompareOp a () u | .error e u => .error e u) =
      .ok _ (bumpState 4037 st) := hdraw
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd,
      hchoice, zeroModelFor, zeroShapeModel, zeroPreSites,
      shapeOf, Shape.bits, Shape.lanes, shapeWidth,
      Option.isSome_some, Option.isSome_none, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      bind, EStateM.bind, pure, EStateM.pure] <;> rfl

theorem step_cmgeZeroVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd
      = Form.value
      Form.cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps (zeroPreSites false (some 4038) size q) (EodCases.eodW bti
          (zeroProg false false .CompareOp_GE size q ⟨rd.toNat, rd.isLt⟩
            ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (zeroModelFor_run ready false false (some 4038) .CompareOp_GE size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨5, by change 5 < 41; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x2E208800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 132 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 12 1 = 0#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd
    (fld word 0 5) (fld word 5 5) (fld word 12 1)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  let st := { s with regs := Register.SEE.set 132 s.regs }
  obtain ⟨_, hdraw⟩ := drawCmpOp 4038 st
  have hchoice : (match PreSail.occLabel 4038 st with
      | .ok a u => undefined_CompareOp a () u | .error e u => .error e u) =
      .ok _ (bumpState 4038 st) := hdraw
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmge_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd,
      hchoice, zeroModelFor, zeroShapeModel, zeroPreSites,
      shapeOf, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, Option.map, Shape.bits, Shape.lanes, shapeWidth,
      Option.isSome_some, Option.isSome_none, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      bind, EStateM.bind, pure, EStateM.pure] <;> rfl

theorem step_cmgtZeroScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd
      = Form.value
      Form.cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd)
    (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps (zeroPreSites true (some 4039) size 0#1) (EodCases.eodW bti
          (zeroProg true false .CompareOp_GT size 0#1 ⟨rd.toNat, rd.isLt⟩
            ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (zeroModelFor_run ready true false (some 4039) .CompareOp_GT size 0#1
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨6, by change 6 < 41; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x5E208800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 133 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 12 1 = 0#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd
    (fld word 0 5) (fld word 5 5) (fld word 12 1)
    (fld word 22 2) (fld word 29 1) _ = _
  rw [hrd, hrn, hop, hsz, hu]
  let st := { s with regs := Register.SEE.set 133 s.regs }
  obtain ⟨_, hdraw⟩ := drawCmpOp 4039 st
  have hchoice : (match PreSail.occLabel 4039 st with
      | .ok a u => undefined_CompareOp a () u | .error e u => .error e u) =
      .ok _ (bumpState 4039 st) := hdraw
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd,
      hchoice, zeroModelFor, zeroShapeModel, zeroPreSites,
      shapeOf, Shape.bits, Shape.lanes, shapeWidth,
      Option.isSome_some, Option.isSome_none, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      bind, EStateM.bind, pure, EStateM.pure] <;> rfl

theorem step_cmgtZeroVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd
      = Form.value
      Form.cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps (zeroPreSites false (some 4040) size q) (EodCases.eodW bti
          (zeroProg false false .CompareOp_GT size q ⟨rd.toNat, rd.isLt⟩
            ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (zeroModelFor_run ready false false (some 4040) .CompareOp_GT size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨7, by change 7 < 41; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x0E208800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 134 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 12 1 = 0#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd
    (fld word 0 5) (fld word 5 5) (fld word 12 1)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  let st := { s with regs := Register.SEE.set 134 s.regs }
  obtain ⟨_, hdraw⟩ := drawCmpOp 4040 st
  have hchoice : (match PreSail.occLabel 4040 st with
      | .ok a u => undefined_CompareOp a () u | .error e u => .error e u) =
      .ok _ (bumpState 4040 st) := hdraw
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmgt_advsimd_zero_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd,
      hchoice, zeroModelFor, zeroShapeModel, zeroPreSites,
      shapeOf, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, Option.map, Shape.bits, Shape.lanes, shapeWidth,
      Option.isSome_some, Option.isSome_none, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      bind, EStateM.bind, pure, EStateM.pure] <;> rfl

theorem step_cmleZeroScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd
      = Form.value
      Form.cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd)
    (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps (zeroPreSites true (some 4041) size 0#1) (EodCases.eodW bti
          (zeroProg true false .CompareOp_LE size 0#1 ⟨rd.toNat, rd.isLt⟩
            ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (zeroModelFor_run ready true false (some 4041) .CompareOp_LE size 0#1
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨8, by change 8 < 41; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x7E209800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 135 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 12 1 = 1#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd
    (fld word 0 5) (fld word 5 5) (fld word 12 1)
    (fld word 22 2) (fld word 29 1) _ = _
  rw [hrd, hrn, hop, hsz, hu]
  let st := { s with regs := Register.SEE.set 135 s.regs }
  obtain ⟨_, hdraw⟩ := drawCmpOp 4041 st
  have hchoice : (match PreSail.occLabel 4041 st with
      | .ok a u => undefined_CompareOp a () u | .error e u => .error e u) =
      .ok _ (bumpState 4041 st) := hdraw
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_sisd,
      hchoice, zeroModelFor, zeroShapeModel, zeroPreSites,
      shapeOf, Shape.bits, Shape.lanes, shapeWidth,
      Option.isSome_some, Option.isSome_none, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      bind, EStateM.bind, pure, EStateM.pure] <;> rfl

theorem step_cmleZeroVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd
      = Form.value
      Form.cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps (zeroPreSites false (some 4042) size q) (EodCases.eodW bti
          (zeroProg false false .CompareOp_LE size q ⟨rd.toNat, rd.isLt⟩
            ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (zeroModelFor_run ready false false (some 4042) .CompareOp_LE size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨9, by change 9 < 41; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x2E209800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 136 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 12 1 = 1#1 :=
    sliceOfMask (lo := 12) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd
    (fld word 0 5) (fld word 5 5) (fld word 12 1)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hsz, hu, hq]
  let st := { s with regs := Register.SEE.set 136 s.regs }
  obtain ⟨_, hdraw⟩ := drawCmpOp 4042 st
  have hchoice : (match PreSail.occLabel 4042 st with
      | .ok a u => undefined_CompareOp a () u | .error e u => .error e u) =
      .ok _ (bumpState 4042 st) := hdraw
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmle_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_bulk_simd,
      hchoice, zeroModelFor, zeroShapeModel, zeroPreSites,
      shapeOf, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, Option.map, Shape.bits, Shape.lanes, shapeWidth,
      Option.isSome_some, Option.isSome_none, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      bind, EStateM.bind, pure, EStateM.pure] <;> rfl

theorem step_cmltZeroScalar {real : Type} [Sail.SailReal real]
    (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd
      = Form.value
      Form.cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd)
    (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps (zeroPreSites true none size 0#1) (EodCases.eodW bti
          (zeroProg true true .CompareOp_LT size 0#1 ⟨rd.toNat, rd.isLt⟩
            ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (zeroModelFor_run ready true true none .CompareOp_LT size 0#1
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨22, by change 22 < 41; decide⟩
  have hp : word &&& 0xFF3FFC00#32 = 0x5E20A800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 149 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]

  change decode_cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) _ = _
  rw [hrd, hrn, hsz]

  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_sisd,
      zeroModelFor, zeroShapeModel, zeroPreSites,
      shapeOf, Shape.bits, Shape.lanes, shapeWidth,
      Option.isSome_some, Option.isSome_none, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      bind, EStateM.bind, pure, EStateM.pure] <;> rfl

theorem step_cmltZeroVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd
      = Form.value
      Form.cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps (zeroPreSites false none size q) (EodCases.eodW bti
          (zeroProg false true .CompareOp_LT size q ⟨rd.toNat, rd.isLt⟩
            ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (zeroModelFor_run ready false true none .CompareOp_LT size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 1 < segs.length := by change 1 < 16; decide
  let arm := segs[1].get ⟨23, by change 23 < 41; decide⟩
  have hp : word &&& 0xBF3FFC00#32 = 0x0E20A800#32 := pinned
  have hroute := decodeCertified (real := real) pc s 1 hseg none 150 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]

  change decode_cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd
    (fld word 0 5) (fld word 5 5) (fld word 22 2) (fld word 30 1) _ = _
  rw [hrd, hrn, hsz, hq]

  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_cmlt_advsimd_aarch64_instrs_vector_arithmetic_unary_cmp_int_lessthan_simd,
      zeroModelFor, zeroShapeModel, zeroPreSites,
      shapeOf, Layout.fromEncoding, Layout.bits,
      Layout.lanes, Layout.pairs, dataSize, Option.map, Shape.bits, Shape.lanes, shapeWidth,
      Option.isSome_some, Option.isSome_none, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil,
      bind, EStateM.bind, pure, EStateM.pure] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithCompareZero
