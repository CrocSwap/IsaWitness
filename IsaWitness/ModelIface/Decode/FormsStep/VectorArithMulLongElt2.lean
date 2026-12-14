/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulEltKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` SMLAL/SMLSL/UMLAL/UMLSL element (4 forms) (ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulEltKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulLongElt2

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

theorem step_smlal_elt {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long
      = Form.value
      Form.smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hl : fld word 21 1 = l) (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm) (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long)
        r) [.bInt .SEE]
        (BtiStep.bumps [4838, 4839] (EodCases.eodW bti
          (mlongEltProg (some false) false size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
              rn.isLt⟩)))).run s := by
  refine eodStep (preSites := [4838, 4839])
    (m := mlongEltModelFor (some false) false size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
        rn.isLt⟩)
    ready hbti ?_ (mlongEltModelFor_run ready [4838, 4839] (some false) false size q h l m rm
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨8, by change 8 < 34; decide⟩
  have hp : word &&& 0xBF00F400#32 = 0x0F002000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 853 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 14 1 = 0#1 := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 14 1) (fld word 16 4) (fld word 20 1)
        (fld word 21 1) (fld word 22 2) (fld word 29 1) (fld word 30 1)
    { s with regs := Register.SEE.set 853 s.regs } = _
  rw [hrd, hrn, hh, hop, hrm, hm, hl, hsz, hu, hq]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have hsee : Form.seeIndex
      Form.smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long = 853 :=
          rfl
  rw [hsee]
  generalize { s with regs := Register.SEE.set 853 s.regs } = t
  have s0 : (0#2).toNat = 0 := rfl
  have s1 : (1#2).toNat = 1 := rfl
  have s2 : (2#2).toNat = 2 := rfl
  have s3 : (3#2).toNat = 3 := rfl
  have idxWidth (hb : BitVec 1) :
      Sail.Int.toNatChecked (if hb == 1#1 then 128 else 64) = dataSize (hb == 1#1) := by
    rcases bit1_cases hb with rfl | rfl <;> rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    (simp (config := { decide := true }) only [
      decode_smlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long,
      mlongEltModelFor, IndexedMultiplyLong.model, IndexedMultiplyLong.sites,
          IndexedMultiplyAccumulate.select, hsee, s0, s1, s2, s3, idxWidth,
      Shape.bits, Shape.lanes, Layout.bits, Layout.lanes, Layout.pairs, dataSize,
      BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      Pure.pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil];
     first | rfl | (cases __ArmCertEndOfDecode () (bumpState 4839 (bumpState 4838 t)) <;> rfl))
theorem step_smlsl_elt {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long
      = Form.value
      Form.smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hl : fld word 21 1 = l) (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm) (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long)
        r) [.bInt .SEE]
        (BtiStep.bumps [4840, 4841] (EodCases.eodW bti
          (mlongEltProg (some true) false size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
              rn.isLt⟩)))).run s := by
  refine eodStep (preSites := [4840, 4841])
    (m := mlongEltModelFor (some true) false size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
        rn.isLt⟩)
    ready hbti ?_ (mlongEltModelFor_run ready [4840, 4841] (some true) false size q h l m rm
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨9, by change 9 < 34; decide⟩
  have hp : word &&& 0xBF00F400#32 = 0x0F006000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 854 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 14 1 = 1#1 := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 14 1) (fld word 16 4) (fld word 20 1)
        (fld word 21 1) (fld word 22 2) (fld word 29 1) (fld word 30 1)
    { s with regs := Register.SEE.set 854 s.regs } = _
  rw [hrd, hrn, hh, hop, hrm, hm, hl, hsz, hu, hq]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have hsee : Form.seeIndex
      Form.smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long = 854 :=
          rfl
  rw [hsee]
  generalize { s with regs := Register.SEE.set 854 s.regs } = t
  have s0 : (0#2).toNat = 0 := rfl
  have s1 : (1#2).toNat = 1 := rfl
  have s2 : (2#2).toNat = 2 := rfl
  have s3 : (3#2).toNat = 3 := rfl
  have idxWidth (hb : BitVec 1) :
      Sail.Int.toNatChecked (if hb == 1#1 then 128 else 64) = dataSize (hb == 1#1) := by
    rcases bit1_cases hb with rfl | rfl <;> rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    (simp (config := { decide := true }) only [
      decode_smlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long,
      mlongEltModelFor, IndexedMultiplyLong.model, IndexedMultiplyLong.sites,
          IndexedMultiplyAccumulate.select, hsee, s0, s1, s2, s3, idxWidth,
      Shape.bits, Shape.lanes, Layout.bits, Layout.lanes, Layout.pairs, dataSize,
      BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      Pure.pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil];
     first | rfl | (cases __ArmCertEndOfDecode () (bumpState 4841 (bumpState 4840 t)) <;> rfl))
theorem step_umlal_elt {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long
      = Form.value
      Form.umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hl : fld word 21 1 = l) (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm) (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long)
        r) [.bInt .SEE]
        (BtiStep.bumps [4842, 4843] (EodCases.eodW bti
          (mlongEltProg (some false) true size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
              rn.isLt⟩)))).run s := by
  refine eodStep (preSites := [4842, 4843])
    (m := mlongEltModelFor (some false) true size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
        rn.isLt⟩)
    ready hbti ?_ (mlongEltModelFor_run ready [4842, 4843] (some false) true size q h l m rm
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨10, by change 10 < 34; decide⟩
  have hp : word &&& 0xBF00F400#32 = 0x2F002000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 855 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 14 1 = 0#1 := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 14 1) (fld word 16 4) (fld word 20 1)
        (fld word 21 1) (fld word 22 2) (fld word 29 1) (fld word 30 1)
    { s with regs := Register.SEE.set 855 s.regs } = _
  rw [hrd, hrn, hh, hop, hrm, hm, hl, hsz, hu, hq]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have hsee : Form.seeIndex
      Form.umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long = 855 :=
          rfl
  rw [hsee]
  generalize { s with regs := Register.SEE.set 855 s.regs } = t
  have s0 : (0#2).toNat = 0 := rfl
  have s1 : (1#2).toNat = 1 := rfl
  have s2 : (2#2).toNat = 2 := rfl
  have s3 : (3#2).toNat = 3 := rfl
  have idxWidth (hb : BitVec 1) :
      Sail.Int.toNatChecked (if hb == 1#1 then 128 else 64) = dataSize (hb == 1#1) := by
    rcases bit1_cases hb with rfl | rfl <;> rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    (simp (config := { decide := true }) only [
      decode_umlal_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long,
      mlongEltModelFor, IndexedMultiplyLong.model, IndexedMultiplyLong.sites,
          IndexedMultiplyAccumulate.select, hsee, s0, s1, s2, s3, idxWidth,
      Shape.bits, Shape.lanes, Layout.bits, Layout.lanes, Layout.pairs, dataSize,
      BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      Pure.pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil];
     first | rfl | (cases __ArmCertEndOfDecode () (bumpState 4843 (bumpState 4842 t)) <;> rfl))
theorem step_umlsl_elt {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long
      = Form.value
      Form.umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hl : fld word 21 1 = l) (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm) (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long)
        r) [.bInt .SEE]
        (BtiStep.bumps [4844, 4845] (EodCases.eodW bti
          (mlongEltProg (some true) true size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat,
              rn.isLt⟩)))).run s := by
  refine eodStep (preSites := [4844, 4845])
    (m := mlongEltModelFor (some true) true size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
    ready hbti ?_ (mlongEltModelFor_run ready [4844, 4845] (some true) true size q h l m rm
        ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨11, by change 11 < 34; decide⟩
  have hp : word &&& 0xBF00F400#32 = 0x2F006000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 856 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hop : fld word 14 1 = 1#1 := sliceOfMask (lo := 14) (len := 1) hp (by decide)
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 14 1) (fld word 16 4) (fld word 20 1)
        (fld word 21 1) (fld word 22 2) (fld word 29 1) (fld word 30 1)
    { s with regs := Register.SEE.set 856 s.regs } = _
  rw [hrd, hrn, hh, hop, hrm, hm, hl, hsz, hu, hq]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have hsee : Form.seeIndex
      Form.umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long = 856 :=
          rfl
  rw [hsee]
  generalize { s with regs := Register.SEE.set 856 s.regs } = t
  have s0 : (0#2).toNat = 0 := rfl
  have s1 : (1#2).toNat = 1 := rfl
  have s2 : (2#2).toNat = 2 := rfl
  have s3 : (3#2).toNat = 3 := rfl
  have idxWidth (hb : BitVec 1) :
      Sail.Int.toNatChecked (if hb == 1#1 then 128 else 64) = dataSize (hb == 1#1) := by
    rcases bit1_cases hb with rfl | rfl <;> rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    (simp (config := { decide := true }) only [
      decode_umlsl_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_acc_long,
      mlongEltModelFor, IndexedMultiplyLong.model, IndexedMultiplyLong.sites,
          IndexedMultiplyAccumulate.select, hsee, s0, s1, s2, s3, idxWidth,
      Shape.bits, Shape.lanes, Layout.bits, Layout.lanes, Layout.pairs, dataSize,
      BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      Pure.pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil];
     first | rfl | (cases __ArmCertEndOfDecode () (bumpState 4845 (bumpState 4844 t)) <;> rfl))


end IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulLongElt2
