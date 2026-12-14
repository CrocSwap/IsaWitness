/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` extrema & abs-diff (12 forms, generated; D934 / D937)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiff

def maxMinSingleProg (minimum isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : Prog :=
  match wideningLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4821, 4822, 4823, 4824] d
      (extremaValue (.vector l) minimum isUnsigned n m)

def maxMinPairProg (minimum isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : Prog :=
  match wideningLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4825, 4826, 4827, 4828] d (pairValue l minimum isUnsigned n m)

def absDiffProg (accumulate isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : Prog :=
  match wideningLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4742, 4743, 4744] d
      (absDiffValue (.vector l) accumulate isUnsigned d n m)

private noncomputable def maxMinSingleModelFor (minimum isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match wideningLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => maxMinSingleModel (.vector l) minimum isUnsigned d n m

private noncomputable def maxMinPairModelFor (minimum isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match wideningLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => maxMinPairModel l minimum isUnsigned d n m

private noncomputable def absDiffModelFor (accumulate isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match wideningLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => absDiffModel (.vector l) accumulate isUnsigned d n m

private theorem maxMinSingleModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (minimum isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    maxMinSingleModelFor minimum isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (maxMinSingleProg minimum isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout (q == 1#1) size with
  | none => simp only [maxMinSingleModelFor, maxMinSingleProg, hsh]; rfl
  | some l =>
    simp only [maxMinSingleModelFor, maxMinSingleProg, hsh]
    exact hVR.result_run (Shape.vector l).legal
      (maxMinSingleModel_run (.vector l) minimum isUnsigned d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem maxMinPairModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (minimum isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    maxMinPairModelFor minimum isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (maxMinPairProg minimum isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout (q == 1#1) size with
  | none => simp only [maxMinPairModelFor, maxMinPairProg, hsh]; rfl
  | some l =>
    simp only [maxMinPairModelFor, maxMinPairProg, hsh]
    exact hVR.result_run (Shape.vector l).legal
      (maxMinPairModel_run l minimum isUnsigned d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem absDiffModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (accumulate isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    absDiffModelFor accumulate isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (absDiffProg accumulate isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout (q == 1#1) size with
  | none => simp only [absDiffModelFor, absDiffProg, hsh]; rfl
  | some l =>
    simp only [absDiffModelFor, absDiffProg, hsh]
    exact hVR.result_run (Shape.vector l).legal
      (absDiffModel_run (.vector l) accumulate isUnsigned d n m) _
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

theorem step_smaxVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single
      = Form.value
      Form.smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (maxMinSingleProg false false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (maxMinSingleModelFor_run ready false false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨35, by change 35 < 43; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E206400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 834 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 0#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_smax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single,
      maxMinSingleModelFor, maxMinSingleModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState,
      List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_sminVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single
      = Form.value
      Form.smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (maxMinSingleProg true false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (maxMinSingleModelFor_run ready true false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨36, by change 36 < 43; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E206C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 835 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 1#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_smin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single,
      maxMinSingleModelFor, maxMinSingleModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState,
      List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_umaxVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single
      = Form.value
      Form.umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (maxMinSingleProg false true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (maxMinSingleModelFor_run ready false true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨37, by change 37 < 43; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E206400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 836 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 0#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_umax_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single,
      maxMinSingleModelFor, maxMinSingleModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState,
      List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_uminVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single
      = Form.value
      Form.umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (maxMinSingleProg true true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (maxMinSingleModelFor_run ready true true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨38, by change 38 < 43; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E206C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 837 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 1#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_umin_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_single,
      maxMinSingleModelFor, maxMinSingleModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState,
      List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_smaxp {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair
      = Form.value
      Form.smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (maxMinPairProg false false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (maxMinPairModelFor_run ready false false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨39, by change 39 < 43; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E20A400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 838 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 0#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_smaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair,
      maxMinPairModelFor, maxMinPairModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState,
      List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_sminp {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair
      = Form.value
      Form.sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (maxMinPairProg true false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (maxMinPairModelFor_run ready true false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨40, by change 40 < 43; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E20AC00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 839 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 1#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_sminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair,
      maxMinPairModelFor, maxMinPairModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState,
      List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_umaxp {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair
      = Form.value
      Form.umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (maxMinPairProg false true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (maxMinPairModelFor_run ready false true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨41, by change 41 < 43; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E20A400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 840 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 0#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_umaxp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair,
      maxMinPairModelFor, maxMinPairModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState,
      List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_uminp {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair
      = Form.value
      Form.uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (maxMinPairProg true true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (maxMinPairModelFor_run ready true true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨42, by change 42 < 43; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E20AC00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 841 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 1#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uminp_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_max_min_pair,
      maxMinPairModelFor, maxMinPairModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState,
      List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_sabaVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff
      = Form.value
      Form.saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (absDiffProg true false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (absDiffModelFor_run ready true false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨1, by change 1 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E207C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 746 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 1#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_saba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff,
      absDiffModelFor, absDiffModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState,
      List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_sabdVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff
      = Form.value
      Form.sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (absDiffProg false false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (absDiffModelFor_run ready false false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨2, by change 2 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E207400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 747 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 0#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_sabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff,
      absDiffModelFor, absDiffModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState,
      List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_uabaVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff
      = Form.value
      Form.uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (absDiffProg true true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (absDiffModelFor_run ready true true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨3, by change 3 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E207C00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 748 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 1#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uaba_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff,
      absDiffModelFor, absDiffModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState,
      List.foldl_nil, bind, EStateM.bind] <;> rfl

theorem step_uabdVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff
      = Form.value
      Form.uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (absDiffProg false true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (absDiffModelFor_run ready false true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨4, by change 4 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E207400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 749 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 11 1 = 0#1 :=
    sliceOfMask (lo := 11) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff
    (fld word 0 5) (fld word 5 5) (fld word 11 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uabd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_diff,
      absDiffModelFor, absDiffModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize,
      BitVec.reduceBEq, ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState,
      List.foldl_nil, bind, EStateM.bind] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiff
