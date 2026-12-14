/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulEltKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` SMULL/UMULL element (2 forms) (ported D937 / D969)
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

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulLongElt1

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

theorem step_smull_elt {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long
      = Form.value
      Form.smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hl : fld word 21 1 = l) (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm) (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long)
        r) [.bInt .SEE]
        (BtiStep.bumps [4858, 4859] (EodCases.eodW bti
          (mlongEltProg none false size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run
              s := by
  refine eodStep (preSites := [4858, 4859])
    (m := mlongEltModelFor none false size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
    ready hbti ?_ (mlongEltModelFor_run ready [4858, 4859] none false size q h l m rm ⟨rd.toNat,
        rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨18, by change 18 < 34; decide⟩
  have hp : word &&& 0xBF00F400#32 = 0x0F00A000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 865 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 4) (fld word 20 1) (fld word 21 1)
        (fld word 22 2) (fld word 29 1) (fld word 30 1)
    { s with regs := Register.SEE.set 865 s.regs } = _
  rw [hrd, hrn, hh, hrm, hm, hl, hsz, hu, hq]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have hsee : Form.seeIndex
      Form.smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long = 865 := rfl
  rw [hsee]
  generalize { s with regs := Register.SEE.set 865 s.regs } = t
  have s0 : (0#2).toNat = 0 := rfl
  have s1 : (1#2).toNat = 1 := rfl
  have s2 : (2#2).toNat = 2 := rfl
  have s3 : (3#2).toNat = 3 := rfl
  have idxWidth (hb : BitVec 1) :
      Sail.Int.toNatChecked (if hb == 1#1 then 128 else 64) = dataSize (hb == 1#1) := by
    rcases bit1_cases hb with rfl | rfl <;> rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    (simp (config := { decide := true }) only [
      decode_smull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long,
      mlongEltModelFor, IndexedMultiplyLong.model, IndexedMultiplyLong.sites,
          IndexedMultiplyAccumulate.select, hsee, s0, s1, s2, s3, idxWidth,
      Shape.bits, Shape.lanes, Layout.bits, Layout.lanes, Layout.pairs, dataSize,
      BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      Pure.pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil];
     first | rfl | (cases __ArmCertEndOfDecode () (bumpState 4859 (bumpState 4858 t)) <;> rfl))
theorem step_umull_elt {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (l m : BitVec 1) (rm : BitVec 4)
    (h : BitVec 1) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long
      = Form.value
      Form.umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hl : fld word 21 1 = l) (hm : fld word 20 1 = m)
    (hrm : fld word 16 4 = rm) (hh : fld word 11 1 = h)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long)
        r) [.bInt .SEE]
        (BtiStep.bumps [4860, 4861] (EodCases.eodW bti
          (mlongEltProg none true size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run
              s := by
  refine eodStep (preSites := [4860, 4861])
    (m := mlongEltModelFor none true size q h l m rm ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
    ready hbti ?_ (mlongEltModelFor_run ready [4860, 4861] none true size q h l m rm ⟨rd.toNat,
        rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 11 < segs.length := by change 11 < 16; decide
  let arm := segs[11].get ⟨19, by change 19 < 34; decide⟩
  have hp : word &&& 0xBF00F400#32 = 0x2F00A000#32 := pinned
  have hroute := decodeCertified (real := real) pc s 11 hseg none 866 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 := sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long
    (fld word 0 5) (fld word 5 5) (fld word 11 1) (fld word 16 4) (fld word 20 1) (fld word 21 1)
        (fld word 22 2) (fld word 29 1) (fld word 30 1)
    { s with regs := Register.SEE.set 866 s.regs } = _
  rw [hrd, hrn, hh, hrm, hm, hl, hsz, hu, hq]
  have nat (r : Nat) : Sail.Int.toNatChecked (r : Int) = r := by simp
  have hsee : Form.seeIndex
      Form.umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long = 866 := rfl
  rw [hsee]
  generalize { s with regs := Register.SEE.set 866 s.regs } = t
  have s0 : (0#2).toNat = 0 := rfl
  have s1 : (1#2).toNat = 1 := rfl
  have s2 : (2#2).toNat = 2 := rfl
  have s3 : (3#2).toNat = 3 := rfl
  have idxWidth (hb : BitVec 1) :
      Sail.Int.toNatChecked (if hb == 1#1 then 128 else 64) = dataSize (hb == 1#1) := by
    rcases bit1_cases hb with rfl | rfl <;> rfl
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    (simp (config := { decide := true }) only [
      decode_umull_advsimd_elt_aarch64_instrs_vector_arithmetic_binary_element_mul_long,
      mlongEltModelFor, IndexedMultiplyLong.model, IndexedMultiplyLong.sites,
          IndexedMultiplyAccumulate.select, hsee, s0, s1, s2, s3, idxWidth,
      Shape.bits, Shape.lanes, Layout.bits, Layout.lanes, Layout.pairs, dataSize,
      BitVec.reduceBEq, Bool.false_eq_true, Bool.true_eq, ↓reduceIte, nat, bind, EStateM.bind,
      Pure.pure, EStateM.pure, Functor.map, EStateM.map, occLabel_run, PreSail.undefined_range_at,
      PreSail.undefined_bitvector_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
      EStateM.get, BtiStep.bumpsState, List.foldl_cons, List.foldl_nil];
     first | rfl | (cases __ArmCertEndOfDecode () (bumpState 4861 (bumpState 4860 t)) <;> rfl))


end IsaWitness.ModelIface.Decode.FormsStep.VectorArithMulLongElt1
