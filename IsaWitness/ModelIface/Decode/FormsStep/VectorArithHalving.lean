/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorArithHalvingKernel
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorArithmetic` halving & `AddpVector` (7 forms, generated; D934 / D937)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithWrap
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithMaxDiffKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorArithHalvingKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorArithHalving

def halvingAddProg (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match wideningLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4795, 4796, 4797, 4798] d (halvingAddValue (.vector l) isUnsigned n m)

def halvingSubProg (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match wideningLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4802, 4803, 4804, 4805] d (halvingSubValue (.vector l) isUnsigned n m)

def roundHalvingAddProg (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    Prog :=
  match wideningLayout (q == 1#1) size with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l =>
    VectorResult.prog [4974, 4975, 4976, 4977] d (roundHalvingAddValue (.vector l) isUnsigned n m)

def addPairProg (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) : Prog :=
  match Layout.fromEncoding size (q == 1#1) with
  | none => .raise (fun _ => .Error_Undefined ())
  | some l => VectorResult.prog [3937, 3938, 3939] d (addPairValue l n m)

private noncomputable def halvingAddModelFor (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : SailM Unit :=
  match wideningLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => halvingAddModel (.vector l) isUnsigned d n m

private noncomputable def halvingSubModelFor (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1)
    (d n m : Fin 32) : SailM Unit :=
  match wideningLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => halvingSubModel (.vector l) isUnsigned d n m

private noncomputable def roundHalvingAddModelFor (isUnsigned : Bool) (size : BitVec 2)
    (q : BitVec 1) (d n m : Fin 32) : SailM Unit :=
  match wideningLayout (q == 1#1) size with
  | none => sailThrow (.Error_Undefined ())
  | some l => roundHalvingAddModel (.vector l) isUnsigned d n m

private noncomputable def addPairModelFor (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    SailM Unit :=
  match Layout.fromEncoding size (q == 1#1) with
  | none => sailThrow (.Error_Undefined ())
  | some l => addPairModel l d n m

private theorem halvingAddModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    halvingAddModelFor isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (halvingAddProg isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout (q == 1#1) size with
  | none => simp only [halvingAddModelFor, halvingAddProg, hsh]; rfl
  | some l =>
    simp only [halvingAddModelFor, halvingAddProg, hsh]
    exact hVR.result_run (Shape.vector l).legal
      (halvingAddModel_run (.vector l) isUnsigned d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem halvingSubModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    halvingSubModelFor isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (halvingSubProg isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout (q == 1#1) size with
  | none => simp only [halvingSubModelFor, halvingSubProg, hsh]; rfl
  | some l =>
    simp only [halvingSubModelFor, halvingSubProg, hsh]
    exact hVR.result_run (Shape.vector l).legal
      (halvingSubModel_run (.vector l) isUnsigned d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem roundHalvingAddModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (isUnsigned : Bool) (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    roundHalvingAddModelFor isUnsigned size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (roundHalvingAddProg isUnsigned size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : wideningLayout (q == 1#1) size with
  | none => simp only [roundHalvingAddModelFor, roundHalvingAddProg, hsh]; rfl
  | some l =>
    simp only [roundHalvingAddModelFor, roundHalvingAddProg, hsh]
    exact hVR.result_run (Shape.vector l).legal
      (roundHalvingAddModel_run (.vector l) isUnsigned d n m) _
      (hRdy.preparedConfig ready form.seeIndex [])

private theorem addPairModelFor_run
    [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
    [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
    [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
    [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]
    {form : Form} {s : State} (ready : UserReady form s)
    (size : BitVec 2) (q : BitVec 1) (d n m : Fin 32) :
    addPairModelFor size q d n m
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) =
    (addPairProg size q d n m).run
      (BtiStep.bumpsState [] { s with regs := Register.SEE.set form.seeIndex s.regs }) := by
  cases hsh : Layout.fromEncoding size (q == 1#1) with
  | none => simp only [addPairModelFor, addPairProg, hsh]; rfl
  | some l =>
    simp only [addPairModelFor, addPairProg, hsh]
    exact hVR.result_run (Shape.vector l).legal (addPairModel_run l d n m) _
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

theorem step_shaddVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating
      = Form.value
      Form.shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (halvingAddProg false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (halvingAddModelFor_run ready false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨17, by change 17 < 43; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E200400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 810 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating
    (fld word 0 5) (fld word 5 5) (fld word 16 5)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_shadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating,
      halvingAddModelFor, halvingAddModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq,
      ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_uhaddVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating
      = Form.value
      Form.uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (halvingAddProg true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (halvingAddModelFor_run ready true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨18, by change 18 < 43; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E200400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 811 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating
    (fld word 0 5) (fld word 5 5) (fld word 16 5)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_truncating,
      halvingAddModelFor, halvingAddModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq,
      ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_shsubVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int
      = Form.value
      Form.shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (halvingSubProg false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (halvingSubModelFor_run ready false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨22, by change 22 < 43; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E202400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 815 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int
    (fld word 0 5) (fld word 5 5) (fld word 16 5)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_shsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int,
      halvingSubModelFor, halvingSubModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq,
      ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_uhsubVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int
      = Form.value
      Form.uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (halvingSubProg true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (halvingSubModelFor_run ready true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 10 < segs.length := by change 10 < 16; decide
  let arm := segs[10].get ⟨23, by change 23 < 43; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E202400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 10 hseg none 816 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int
    (fld word 0 5) (fld word 5 5) (fld word 16 5)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_uhsub_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_sub_int,
      halvingSubModelFor, halvingSubModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq,
      ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_srhaddVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding
      = Form.value
      Form.srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (roundHalvingAddProg false size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (roundHalvingAddModelFor_run ready false size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨34, by change 34 < 37; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E201400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 13 hseg none 947 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 0#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding
    (fld word 0 5) (fld word 5 5) (fld word 16 5)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_srhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding,
      roundHalvingAddModelFor, roundHalvingAddModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq,
      ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_urhaddVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding
      = Form.value
      Form.urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (roundHalvingAddProg true size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (roundHalvingAddModelFor_run ready true size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 13 < segs.length := by change 13 < 16; decide
  let arm := segs[13].get ⟨35, by change 35 < 37; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x2E201400#32 := pinned
  have hroute := decodeCertified (real := real) pc s 13 hseg none 948 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  have hu : fld word 29 1 = 1#1 :=
    sliceOfMask (lo := 29) (len := 1) hp (by decide)
  change decode_urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding
    (fld word 0 5) (fld word 5 5) (fld word 16 5)
    (fld word 22 2) (fld word 29 1) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hsz, hu, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_urhadd_advsimd_aarch64_instrs_vector_arithmetic_binary_uniform_add_halving_rounding,
      roundHalvingAddModelFor, roundHalvingAddModel, wideningLayout, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq,
      ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

theorem step_addpVector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (size : BitVec 2) (rm rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair
      = Form.value
      Form.addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair)
    (hq : fld word 30 1 = q) (hsz : fld word 22 2 = size)
    (hrm : fld word 16 5 = rm) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (addPairProg size q
            ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)))).run s := by
  refine eodStep ready hbti ?_
    (addPairModelFor_run ready size q
      ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ ⟨rm.toNat, rm.isLt⟩)
  let segs := blocks (real := real) pc word
  have hseg : 0 < segs.length := by change 0 < 16; decide
  let arm := segs[0].get ⟨12, by change 12 < 39; decide⟩
  have hp : word &&& 0xBF20FC00#32 = 0x0E20BC00#32 := pinned
  have hroute := decodeCertified (real := real) pc s 0 hseg none 31 arm hp
    (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
    (by decide +kernel) rfl
  rw [hroute]
  change decode_addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair
    (fld word 0 5) (fld word 5 5) (fld word 16 5)
    (fld word 22 2) (fld word 30 1) _ = _
  rw [hrd, hrn, hrm, hsz, hq]
  have nat (v : BitVec 5) : Sail.Int.toNatChecked (v.toNat : Int) = v.toNat := by simp
  rcases bit2_cases size with rfl | rfl | rfl | rfl <;> rcases bit1_cases q with rfl | rfl <;>
    simp (config := { decide := true }) only [
      decode_addp_advsimd_vec_aarch64_instrs_vector_arithmetic_binary_uniform_add_wrapping_pair,
      addPairModelFor, addPairModel, Layout.fromEncoding,
      Layout.bits, Layout.lanes, Layout.pairs, Shape.bits, Shape.lanes, dataSize, BitVec.reduceBEq,
      ↓reduceIte, Bool.false_eq_true, nat, BtiStep.bumpsState, List.foldl_nil,
      bind, EStateM.bind] <;> rfl

end IsaWitness.ModelIface.Decode.FormsStep.VectorArithHalving
