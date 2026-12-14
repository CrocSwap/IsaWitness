/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithDisparateKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` disparate widening (12 forms, generated; D934 / D937)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithDisparateKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithDisparate

def addLongProg (subOp isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4752, 4753, 4754, 4755] d
      (addLongValue l subOp isUnsigned (q == 1#1) n m)

def addWideProg (subOp isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4756, 4757, 4758, 4759] d
      (addWideValue l subOp isUnsigned (q == 1#1) n m)

def absDiffLongProg (accumulate isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : Prog :=
  match wideningLayout false size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4745, 4746, 4747] d
      (absDiffLongValue l accumulate isUnsigned (q == 1#1) d n m)

private noncomputable def addLongModelFor (subOp isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => addLongModel l subOp isUnsigned (q == 1#1) d n m

private noncomputable def addWideModelFor (subOp isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => addWideModel l subOp isUnsigned (q == 1#1) d n m

private noncomputable def absDiffLongModelFor (accumulate isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match wideningLayout false size with
  | none => sailThrow (.Error_Undefined ())
  | some l => absDiffLongModel l accumulate isUnsigned (q == 1#1) d n m

private theorem addLongModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (subOp isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    addLongModelFor subOp isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (addLongProg subOp isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout false size with
  | none => simp only [addLongModelFor, addLongProg, hsh]; rfl
  | some l =>
    simp only [addLongModelFor, addLongProg, hsh]
    exact hVR.result_run (Shape.vector .doubleword).legal
      (addLongModel_run l subOp isUnsigned (q == 1#1) d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem addWideModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (subOp isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    addWideModelFor subOp isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (addWideProg subOp isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout false size with
  | none => simp only [addWideModelFor, addWideProg, hsh]; rfl
  | some l =>
    simp only [addWideModelFor, addWideProg, hsh]
    exact hVR.result_run (Shape.vector .doubleword).legal
      (addWideModel_run l subOp isUnsigned (q == 1#1) d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem absDiffLongModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (accumulate isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    absDiffLongModelFor accumulate isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (absDiffLongProg accumulate isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout false size with
  | none => simp only [absDiffLongModelFor, absDiffLongProg, hsh]; rfl
  | some l =>
    simp only [absDiffLongModelFor, absDiffLongProg, hsh]
    exact hVR.result_run (Shape.vector .doubleword).legal
      (absDiffLongModel_run l accumulate isUnsigned (q == 1#1) d n m) _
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

theorem step_sabalVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff
      = Form.value
      Form.sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (absDiffLongProg true false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (absDiffLongModelFor_run ready true false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨5, by change 5 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E205000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 750 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 0#1 :=
    sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_sabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff,
      absDiffLongModelFor, absDiffLongModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_sabdlVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff
      = Form.value
      Form.sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (absDiffLongProg false false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (absDiffLongModelFor_run ready false false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨6, by change 6 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E207000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 751 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 1#1 :=
    sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_sabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff,
      absDiffLongModelFor, absDiffLongModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_uabalVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff
      = Form.value
      Form.uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (absDiffLongProg true true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (absDiffLongModelFor_run ready true true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨7, by change 7 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E205000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 752 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 0#1 :=
    sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uabal_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff,
      absDiffLongModelFor, absDiffLongModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_uabdlVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff
      = Form.value
      Form.uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (absDiffLongProg false true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (absDiffLongModelFor_run ready false true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨8, by change 8 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E207000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 753 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 1#1 :=
    sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uabdl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_diff,
      absDiffLongModelFor, absDiffLongModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_saddl {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long
      = Form.value
      Form.saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (addLongProg false false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (addLongModelFor_run ready false false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨13, by change 13 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E200000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 758 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 0#1 :=
    sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_saddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long,
      addLongModelFor, addLongModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_ssubl {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long
      = Form.value
      Form.ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (addLongProg true false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (addLongModelFor_run ready true false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨14, by change 14 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E202000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 759 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 1#1 :=
    sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_ssubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long,
      addLongModelFor, addLongModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_uaddl {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long
      = Form.value
      Form.uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (addLongProg false true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (addLongModelFor_run ready false true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨15, by change 15 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E200000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 760 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 0#1 :=
    sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uaddl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long,
      addLongModelFor, addLongModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_usubl {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long
      = Form.value
      Form.usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (addLongProg true true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (addLongModelFor_run ready true true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨16, by change 16 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E202000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 761 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 1#1 :=
    sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_usubl_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_long,
      addLongModelFor, addLongModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_saddw {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide
      = Form.value
      Form.saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (addWideProg false false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (addWideModelFor_run ready false false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨19, by change 19 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E201000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 764 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 0#1 :=
    sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_saddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide,
      addWideModelFor, addWideModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_ssubw {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide
      = Form.value
      Form.ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (addWideProg true false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (addWideModelFor_run ready true false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨20, by change 20 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E203000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 765 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 1#1 :=
    sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_ssubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide,
      addWideModelFor, addWideModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_uaddw {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide
      = Form.value
      Form.uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (addWideProg false true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (addWideModelFor_run ready false true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨21, by change 21 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E201000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 766 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 0#1 :=
    sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uaddw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide,
      addWideModelFor, addWideModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_usubw {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide
      = Form.value
      Form.usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (addWideProg true true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (addWideModelFor_run ready true true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 9 < segs.length := by change 9 < 16; decide
  let arm := segs[9].get ⟨22, by change 22 < 36; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E203000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 9 hseg none 767 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 13 1 = 1#1 :=
    sliceOfMask (lo := 13) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide
    (fld word 0 5) (fld word 5 5) (fld word 13 1)
    (fld word 16 5) (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hop, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_usubw_advsimd_aarch64_instrs_vector_arithmetic_binary_disparate_add_sub_wide,
      addWideModelFor, addWideModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, dataSize, BitVec.reduceBEq, ↓reduceIte,
      Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithDisparate
