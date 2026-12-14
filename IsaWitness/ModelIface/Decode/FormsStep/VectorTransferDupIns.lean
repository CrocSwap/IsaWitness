/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorTransfer` DUP/INS (5 forms; ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorTransferDupIns

variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hVR : IsaWitness.ModelIface.ModelFacts.Kit.VectorResult.Facts]
variable [hRF : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hSA : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hGPR : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hVH : IsaWitness.ModelIface.ModelFacts.Kit.VectorHalves.Facts]

private theorem dataSize_legal (wide : Bool) : SimdReg.Width (dataSize wide) := by
  cases wide
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

namespace DupScalar
def selectedSize (imm5 : BitVec 5) : ElemSize := (ElemSize.decode imm5).getD .byte

def valid (imm5 : BitVec 5) : Bool :=
  (ElemSize.decode imm5).isSome


noncomputable def modelFor (imm5 : BitVec 5) (d n : Fin 32) : SailM Unit :=
  if valid imm5 then
    let selected := selectedSize imm5
    dupModel .vector selected true false (ElemSize.indexedWidth imm5) (selected.lane imm5) d n
  else sailThrow (.Error_Undefined ())


private theorem decodeFields (imm5 : BitVec 5) (d n : BitVec 5) (s : State) :
    decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd d n imm5 s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor imm5 ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases cases5 imm5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only
        [decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd, nat, modelFor,
        ArmFull.assert,
      PreSail.assert, lane5, lowest5, lowestTag, ElemSize.decode, ElemSize.tag, _shl_int_general,
      Option.map, Option.getD, bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte] <;>
    simp (config := {decide := true}) only [lane5, lowest5, lowestTag, ElemSize.decode,
        ElemSize.tag,
      _shl_int_general, dupModel, insModel, selectedSize, Option.map, Option.getD, ↓reduceIte] <;>
          rfl



def prog (imm5 : BitVec 5) (d n : Fin 32) : Prog :=
  if valid imm5 then
    let selected := selectedSize imm5
    VectorResult.prog [4102] d (dupValue .vector selected true false (ElemSize.indexedWidth imm5)
        (selected.lane imm5) n)
  else .raise (fun _ => .Error_Undefined ())

theorem step_dup_scalar {real : Type} [Sail.SailReal real]
    (imm5 rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd
      = Form.value
      Form.dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd)
    (himm5 : fld word 16 5 = imm5) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (prog imm5 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := modelFor imm5 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 1 < segs.length := by change 1 < 16; decide
    let arm := segs[1].get ⟨25, by change 25 < 41; decide⟩
    have hp : word &&& 0xFFE0FC00#32 = 0x5E000400#32 := pinned
    have hroute := decodeCertified (real := real) pc s 1 hseg none 199 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_sisd
      (fld word 0 5) (fld word 5 5) (fld word 16 5) _ = _
    rw [hrd, hrn, himm5]
    exact decodeFields imm5 rd rn _
  · by_cases good : valid imm5 = true
    · simp only [modelFor, prog, good, ↓reduceIte]
      exact hVR.result_run ((selectedSize imm5).dupWidth_legal true false)
        (dupModel_run .vector (selectedSize imm5) true false (ElemSize.indexedWidth imm5)
          ((selectedSize imm5).lane imm5) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
          (dataSize_legal _) ((selectedSize imm5).lane_fits imm5)) _
        (hRdy.preparedConfig ready _ [])
    · simp only [modelFor, prog, good, ↓reduceIte]; rfl

end DupScalar
namespace DupVector
def selectedSize (imm5 : BitVec 5) : ElemSize := (ElemSize.decode imm5).getD .byte

def valid (imm5 : BitVec 5) (q : BitVec 1) : Bool :=
  (ElemSize.decode imm5).isSome && !(selectedSize imm5 == .double && q == 0#1)


noncomputable def modelFor (imm5 : BitVec 5) (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  if valid imm5 q then
    let selected := selectedSize imm5
    dupModel .vector selected false (q == 1#1) (ElemSize.indexedWidth imm5) (selected.lane imm5) d n
  else sailThrow (.Error_Undefined ())


private theorem decodeFields (imm5 : BitVec 5) (q : BitVec 1) (d n : BitVec 5) (s : State) :
    decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd d n imm5 q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor imm5 q ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases cases5 imm5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> rcases cases1 q with rfl | rfl <;>
    simp (config := {decide := true}) only
        [decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd, nat, modelFor,
        ArmFull.assert,
      PreSail.assert, lane5, lowest5, lowestTag, ElemSize.decode, ElemSize.tag, _shl_int_general,
      Option.map, Option.getD, bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte] <;>
    simp (config := {decide := true}) only [lane5, lowest5, lowestTag, ElemSize.decode,
        ElemSize.tag,
      _shl_int_general, dupModel, insModel, selectedSize, Option.map, Option.getD, ↓reduceIte] <;>
          rfl



def prog (imm5 : BitVec 5) (q : BitVec 1) (d n : Fin 32) : Prog :=
  if valid imm5 q then
    let selected := selectedSize imm5
    VectorResult.prog [4102] d (dupValue .vector selected false (q == 1#1) (ElemSize.indexedWidth
        imm5) (selected.lane imm5) n)
  else .raise (fun _ => .Error_Undefined ())

theorem step_dup_vector {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (imm5 rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd
      = Form.value
      Form.dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd)
    (hq : fld word 30 1 = q) (himm5 : fld word 16 5 = imm5) (hrn : fld word 5 5 = rn) (hrd : fld
        word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (prog imm5 q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := modelFor imm5 q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 1 < segs.length := by change 1 < 16; decide
    let arm := segs[1].get ⟨26, by change 26 < 41; decide⟩
    have hp : word &&& 0xBFE0FC00#32 = 0x0E000400#32 := pinned
    have hroute := decodeCertified (real := real) pc s 1 hseg none 200 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_dup_advsimd_elt_aarch64_instrs_vector_transfer_vector_cpy_dup_simd
      (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 30 1) _ = _
    rw [hrd, hrn, himm5, hq]
    exact decodeFields imm5 q rd rn _
  · by_cases good : valid imm5 q = true
    · simp only [modelFor, prog, good, ↓reduceIte]
      exact hVR.result_run ((selectedSize imm5).dupWidth_legal false (q == 1#1))
        (dupModel_run .vector (selectedSize imm5) false (q == 1#1) (ElemSize.indexedWidth imm5)
          ((selectedSize imm5).lane imm5) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
          (dataSize_legal _) ((selectedSize imm5).lane_fits imm5)) _
        (hRdy.preparedConfig ready _ [])
    · simp only [modelFor, prog, good, ↓reduceIte]; rfl

end DupVector
namespace DupGeneral
def selectedSize (imm5 : BitVec 5) : ElemSize := (ElemSize.decode imm5).getD .byte

def valid (imm5 : BitVec 5) (q : BitVec 1) : Bool :=
  (ElemSize.decode imm5).isSome && !(selectedSize imm5 == .double && q == 0#1)


noncomputable def modelFor (imm5 : BitVec 5) (q : BitVec 1) (d n : Fin 32) : SailM Unit :=
  if valid imm5 q then
    let selected := selectedSize imm5
    dupModel .general selected false (q == 1#1) 64 0 d n
  else sailThrow (.Error_Undefined ())


private theorem decodeFields (imm5 : BitVec 5) (q : BitVec 1) (d n : BitVec 5) (s : State) :
    decode_dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup d n imm5 q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor imm5 q ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases cases5 imm5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> rcases cases1 q with rfl | rfl <;>
    simp (config := {decide := true}) only
        [decode_dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup, nat, modelFor,
        ArmFull.assert,
      PreSail.assert, lane5, lowest5, lowestTag, ElemSize.decode, ElemSize.tag, _shl_int_general,
      Option.map, Option.getD, bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte] <;>
    simp (config := {decide := true}) only [lane5, lowest5, lowestTag, ElemSize.decode,
        ElemSize.tag,
      _shl_int_general, dupModel, insModel, selectedSize, Option.map, Option.getD, ↓reduceIte] <;>
          rfl



def prog (imm5 : BitVec 5) (q : BitVec 1) (d n : Fin 32) : Prog :=
  if valid imm5 q then
    let selected := selectedSize imm5
    VectorResult.prog [4103] d (dupValue .general selected false (q == 1#1) (ElemSize.indexedWidth
        imm5) (selected.lane imm5) n)
  else .raise (fun _ => .Error_Undefined ())

theorem step_dup_general {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (imm5 rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup
      = Form.value
      Form.dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup)
    (hq : fld word 30 1 = q) (himm5 : fld word 16 5 = imm5) (hrn : fld word 5 5 = rn) (hrd : fld
        word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (prog imm5 q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := modelFor imm5 q ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 1 < segs.length := by change 1 < 16; decide
    let arm := segs[1].get ⟨27, by change 27 < 41; decide⟩
    have hp : word &&& 0xBFE0FC00#32 = 0x0E000C00#32 := pinned
    have hroute := decodeCertified (real := real) pc s 1 hseg none 201 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_dup_advsimd_gen_aarch64_instrs_vector_transfer_integer_dup
      (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 30 1) _ = _
    rw [hrd, hrn, himm5, hq]
    exact decodeFields imm5 q rd rn _
  · by_cases good : valid imm5 q = true
    · simp only [modelFor, prog, good, ↓reduceIte]
      exact hVR.result_run ((selectedSize imm5).dupWidth_legal false (q == 1#1))
        (dupModel_run .general (selectedSize imm5) false (q == 1#1) (ElemSize.indexedWidth imm5)
          ((selectedSize imm5).lane imm5) ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩
          (dataSize_legal _) ((selectedSize imm5).lane_fits imm5)) _
        (hRdy.preparedConfig ready _ [])
    · simp only [modelFor, prog, good, ↓reduceIte]; rfl

end DupGeneral
namespace InsVector
def selectedSize (imm5 : BitVec 5) : ElemSize := (ElemSize.decode imm5).getD .byte

def valid (imm5 : BitVec 5) : Bool :=
  (ElemSize.decode imm5).isSome


noncomputable def modelFor (imm5 : BitVec 5) (imm4 : BitVec 4) (d n : Fin 32) : SailM Unit :=
  if valid imm5 then
    let selected := selectedSize imm5
    insModel .vector selected (ElemSize.otherWidth imm4) (selected.otherLane imm4) (selected.lane
        imm5) d n
  else sailThrow (.Error_Undefined ())


private theorem sourceLaneOf (imm4 : BitVec 4) (imm5 : BitVec 5) (size : ElemSize)
    (mark : LowestSetBit imm5 = (size.tag : Int)) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit imm5))).toNat =
      size.otherLane imm4 := by
  calc
    _ = (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (size.tag : Int))).toNat :=
      congrArg (fun k => (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked k)).toNat) mark
    _ = _ := by
      have k : Sail.Int.toNatChecked (size.tag : Int) = size.tag := by simp
      exact (congrArg (fun lo => (Sail.BitVec.extractLsb imm4 3 lo).toNat) k).trans (lane4 imm4
          size)

private theorem shiftSize0 : Int.shiftl 8 (Sail.Int.toNatChecked 0 : Int) = 8 := by
  decide +kernel

private theorem shiftSize1 : Int.shiftl 8 (Sail.Int.toNatChecked 1 : Int) = 16 := by
  decide +kernel

private theorem shiftSize2 : Int.shiftl 8 (Sail.Int.toNatChecked 2 : Int) = 32 := by
  decide +kernel

private theorem shiftSize3 : Int.shiftl 8 (Sail.Int.toNatChecked 3 : Int) = 64 := by
  decide +kernel

private theorem sourceLane1 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (1#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (1#5) .byte (by decide +kernel)

private theorem sourceLane2 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (2#5)))).toNat =
      ElemSize.half.otherLane imm4 :=
  sourceLaneOf imm4 (2#5) .half (by decide +kernel)

private theorem sourceLane3 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (3#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (3#5) .byte (by decide +kernel)

private theorem sourceLane4 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (4#5)))).toNat =
      ElemSize.word.otherLane imm4 :=
  sourceLaneOf imm4 (4#5) .word (by decide +kernel)

private theorem sourceLane5 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (5#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (5#5) .byte (by decide +kernel)

private theorem sourceLane6 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (6#5)))).toNat =
      ElemSize.half.otherLane imm4 :=
  sourceLaneOf imm4 (6#5) .half (by decide +kernel)

private theorem sourceLane7 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (7#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (7#5) .byte (by decide +kernel)

private theorem sourceLane8 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (8#5)))).toNat =
      ElemSize.double.otherLane imm4 :=
  sourceLaneOf imm4 (8#5) .double (by decide +kernel)

private theorem sourceLane9 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (9#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (9#5) .byte (by decide +kernel)

private theorem sourceLane10 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (10#5)))).toNat =
      ElemSize.half.otherLane imm4 :=
  sourceLaneOf imm4 (10#5) .half (by decide +kernel)

private theorem sourceLane11 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (11#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (11#5) .byte (by decide +kernel)

private theorem sourceLane12 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (12#5)))).toNat =
      ElemSize.word.otherLane imm4 :=
  sourceLaneOf imm4 (12#5) .word (by decide +kernel)

private theorem sourceLane13 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (13#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (13#5) .byte (by decide +kernel)

private theorem sourceLane14 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (14#5)))).toNat =
      ElemSize.half.otherLane imm4 :=
  sourceLaneOf imm4 (14#5) .half (by decide +kernel)

private theorem sourceLane15 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (15#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (15#5) .byte (by decide +kernel)

private theorem sourceLane17 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (17#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (17#5) .byte (by decide +kernel)

private theorem sourceLane18 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (18#5)))).toNat =
      ElemSize.half.otherLane imm4 :=
  sourceLaneOf imm4 (18#5) .half (by decide +kernel)

private theorem sourceLane19 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (19#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (19#5) .byte (by decide +kernel)

private theorem sourceLane20 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (20#5)))).toNat =
      ElemSize.word.otherLane imm4 :=
  sourceLaneOf imm4 (20#5) .word (by decide +kernel)

private theorem sourceLane21 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (21#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (21#5) .byte (by decide +kernel)

private theorem sourceLane22 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (22#5)))).toNat =
      ElemSize.half.otherLane imm4 :=
  sourceLaneOf imm4 (22#5) .half (by decide +kernel)

private theorem sourceLane23 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (23#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (23#5) .byte (by decide +kernel)

private theorem sourceLane24 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (24#5)))).toNat =
      ElemSize.double.otherLane imm4 :=
  sourceLaneOf imm4 (24#5) .double (by decide +kernel)

private theorem sourceLane25 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (25#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (25#5) .byte (by decide +kernel)

private theorem sourceLane26 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (26#5)))).toNat =
      ElemSize.half.otherLane imm4 :=
  sourceLaneOf imm4 (26#5) .half (by decide +kernel)

private theorem sourceLane27 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (27#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (27#5) .byte (by decide +kernel)

private theorem sourceLane28 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (28#5)))).toNat =
      ElemSize.word.otherLane imm4 :=
  sourceLaneOf imm4 (28#5) .word (by decide +kernel)

private theorem sourceLane29 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (29#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (29#5) .byte (by decide +kernel)

private theorem sourceLane30 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (30#5)))).toNat =
      ElemSize.half.otherLane imm4 :=
  sourceLaneOf imm4 (30#5) .half (by decide +kernel)

private theorem sourceLane31 (imm4 : BitVec 4) :
    (Sail.BitVec.extractLsb imm4 3 (Sail.Int.toNatChecked (LowestSetBit (31#5)))).toNat =
      ElemSize.byte.otherLane imm4 :=
  sourceLaneOf imm4 (31#5) .byte (by decide +kernel)
private theorem decodeAt64 (imm5 : BitVec 5) (imm4 : BitVec 4) (d n : BitVec 5) (s : State) (hw :
    ElemSize.otherWidth imm4 = 64) :
    decode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert d n imm4 imm5 s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor imm5 imm4 ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases cases5 imm5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only
        [decode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert, nat, modelFor,
        ArmFull.assert,
      PreSail.assert, lane5, lowest5, lowestTag, ElemSize.decode, ElemSize.tag, _shl_int_general,
      Option.map, Option.getD, width4, hw, shiftSize0, shiftSize1, shiftSize2, shiftSize3,
          sourceLane1, sourceLane2, sourceLane3, sourceLane4, sourceLane5, sourceLane6,
          sourceLane7, sourceLane8, sourceLane9, sourceLane10, sourceLane11, sourceLane12,
          sourceLane13, sourceLane14, sourceLane15, sourceLane17, sourceLane18, sourceLane19,
          sourceLane20, sourceLane21, sourceLane22, sourceLane23, sourceLane24, sourceLane25,
          sourceLane26, sourceLane27, sourceLane28, sourceLane29, sourceLane30, sourceLane31,
          bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte] <;>
    simp (config := {decide := true}) only [lane5, lowest5, lowestTag, ElemSize.decode,
        ElemSize.tag,
      _shl_int_general, dupModel, insModel, selectedSize, Option.map, Option.getD, width4, hw,
          shiftSize0, shiftSize1, shiftSize2, shiftSize3, sourceLane1, sourceLane2, sourceLane3,
          sourceLane4, sourceLane5, sourceLane6, sourceLane7, sourceLane8, sourceLane9,
          sourceLane10, sourceLane11, sourceLane12, sourceLane13, sourceLane14, sourceLane15,
          sourceLane17, sourceLane18, sourceLane19, sourceLane20, sourceLane21, sourceLane22,
          sourceLane23, sourceLane24, sourceLane25, sourceLane26, sourceLane27, sourceLane28,
          sourceLane29, sourceLane30, sourceLane31, ↓reduceIte] <;> rfl

private theorem decodeAt128 (imm5 : BitVec 5) (imm4 : BitVec 4) (d n : BitVec 5) (s : State) (hw :
    ElemSize.otherWidth imm4 = 128) :
    decode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert d n imm4 imm5 s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor imm5 imm4 ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases cases5 imm5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only
        [decode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert, nat, modelFor,
        ArmFull.assert,
      PreSail.assert, lane5, lowest5, lowestTag, ElemSize.decode, ElemSize.tag, _shl_int_general,
      Option.map, Option.getD, width4, hw, shiftSize0, shiftSize1, shiftSize2, shiftSize3,
          sourceLane1, sourceLane2, sourceLane3, sourceLane4, sourceLane5, sourceLane6,
          sourceLane7, sourceLane8, sourceLane9, sourceLane10, sourceLane11, sourceLane12,
          sourceLane13, sourceLane14, sourceLane15, sourceLane17, sourceLane18, sourceLane19,
          sourceLane20, sourceLane21, sourceLane22, sourceLane23, sourceLane24, sourceLane25,
          sourceLane26, sourceLane27, sourceLane28, sourceLane29, sourceLane30, sourceLane31,
          bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte] <;>
    simp (config := {decide := true}) only [lane5, lowest5, lowestTag, ElemSize.decode,
        ElemSize.tag,
      _shl_int_general, dupModel, insModel, selectedSize, Option.map, Option.getD, width4, hw,
          shiftSize0, shiftSize1, shiftSize2, shiftSize3, sourceLane1, sourceLane2, sourceLane3,
          sourceLane4, sourceLane5, sourceLane6, sourceLane7, sourceLane8, sourceLane9,
          sourceLane10, sourceLane11, sourceLane12, sourceLane13, sourceLane14, sourceLane15,
          sourceLane17, sourceLane18, sourceLane19, sourceLane20, sourceLane21, sourceLane22,
          sourceLane23, sourceLane24, sourceLane25, sourceLane26, sourceLane27, sourceLane28,
          sourceLane29, sourceLane30, sourceLane31, ↓reduceIte] <;> rfl

private theorem decodeFields (imm5 : BitVec 5) (imm4 : BitVec 4) (d n : BitVec 5) (s : State) :
    decode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert d n imm4 imm5 s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor imm5 imm4 ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have widths : ElemSize.otherWidth imm4 = 64 ∨ ElemSize.otherWidth imm4 = 128 := by
    unfold ElemSize.otherWidth dataSize
    split
    · exact Or.inr rfl
    · exact Or.inl rfl

  rcases widths with hw | hw
  · exact decodeAt64 imm5 imm4 d n s hw
  · exact decodeAt128 imm5 imm4 d n s hw



def prog (imm5 : BitVec 5) (imm4 : BitVec 4) (d n : Fin 32) : Prog :=
  if valid imm5 then
    let selected := selectedSize imm5
    VectorResult.prog [] d (insValue .vector selected (ElemSize.otherWidth imm4)
        (selected.otherLane imm4) (selected.lane imm5) d n)
  else .raise (fun _ => .Error_Undefined ())

theorem step_ins_vector {real : Type} [Sail.SailReal real]
    (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert
      = Form.value
      Form.ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert)
    (himm5 : fld word 16 5 = imm5) (himm4 : fld word 11 4 = imm4) (hrn : fld word 5 5 = rn) (hrd :
        fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (prog imm5 imm4 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := modelFor imm5 imm4 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 8 < segs.length := by change 8 < 16; decide
    let arm := segs[8].get ⟨25, by change 25 < 42; decide⟩
    have hp : word &&& 0xFFE08400#32 = 0x6E000400#32 := pinned
    have hroute := decodeCertified (real := real) pc s 8 hseg none 480 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_ins_advsimd_elt_aarch64_instrs_vector_transfer_vector_insert
      (fld word 0 5) (fld word 5 5) (fld word 11 4) (fld word 16 5) _ = _
    rw [hrd, hrn, himm4, himm5]
    exact decodeFields imm5 imm4 rd rn _
  · by_cases good : valid imm5 = true
    · simp only [modelFor, prog, good, ↓reduceIte]
      exact hVR.result_run (by exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        (insModel_run .vector (selectedSize imm5) (ElemSize.otherWidth imm4)
          ((selectedSize imm5).otherLane imm4) ((selectedSize imm5).lane imm5)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ (dataSize_legal _)
          ((selectedSize imm5).otherLane_fits imm4) ((selectedSize imm5).lane_fits128 imm5)) _
        (hRdy.preparedConfig ready _ [])
    · simp only [modelFor, prog, good, ↓reduceIte]; rfl

end InsVector
namespace InsGeneral
def selectedSize (imm5 : BitVec 5) : ElemSize := (ElemSize.decode imm5).getD .byte

def valid (imm5 : BitVec 5) : Bool :=
  (ElemSize.decode imm5).isSome


noncomputable def modelFor (imm5 : BitVec 5) (d n : Fin 32) : SailM Unit :=
  if valid imm5 then
    let selected := selectedSize imm5
    insModel .general selected 64 0 (selected.lane imm5) d n
  else sailThrow (.Error_Undefined ())


private theorem decodeFields (imm5 : BitVec 5) (d n : BitVec 5) (s : State) :
    decode_ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert d n imm5 s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor imm5 ⟨d.toNat, d.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases cases5 imm5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only
        [decode_ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert, nat, modelFor,
        ArmFull.assert,
      PreSail.assert, lane5, lowest5, lowestTag, ElemSize.decode, ElemSize.tag, _shl_int_general,
      Option.map, Option.getD, bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte] <;>
    simp (config := {decide := true}) only [lane5, lowest5, lowestTag, ElemSize.decode,
        ElemSize.tag,
      _shl_int_general, dupModel, insModel, selectedSize, Option.map, Option.getD, ↓reduceIte] <;>
          rfl



def prog (imm5 : BitVec 5) (d n : Fin 32) : Prog :=
  if valid imm5 then
    let selected := selectedSize imm5
    VectorResult.prog [] d (insValue .general selected (ElemSize.indexedWidth imm5) (selected.lane
        imm5) (selected.lane imm5) d n)
  else .raise (fun _ => .Error_Undefined ())

theorem step_ins_general {real : Type} [Sail.SailReal real]
    (imm5 rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert
      = Form.value
      Form.ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert)
    (himm5 : fld word 16 5 = imm5) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (prog imm5 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := modelFor imm5 ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 8 < segs.length := by change 8 < 16; decide
    let arm := segs[8].get ⟨26, by change 26 < 42; decide⟩
    have hp : word &&& 0xFFE0FC00#32 = 0x4E001C00#32 := pinned
    have hroute := decodeCertified (real := real) pc s 8 hseg none 481 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_ins_advsimd_gen_aarch64_instrs_vector_transfer_integer_insert
      (fld word 0 5) (fld word 5 5) (fld word 16 5) _ = _
    rw [hrd, hrn, himm5]
    exact decodeFields imm5 rd rn _
  · by_cases good : valid imm5 = true
    · simp only [modelFor, prog, good, ↓reduceIte]
      exact hVR.result_run (by exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))
        (insModel_run .general (selectedSize imm5) (ElemSize.indexedWidth imm5)
          ((selectedSize imm5).lane imm5) ((selectedSize imm5).lane imm5)
          ⟨rd.toNat, rd.isLt⟩ ⟨rn.toNat, rn.isLt⟩ (dataSize_legal _)
          ((selectedSize imm5).lane_fits imm5) ((selectedSize imm5).lane_fits128 imm5)) _
        (hRdy.preparedConfig ready _ [])
    · simp only [modelFor, prog, good, ↓reduceIte]; rfl

end InsGeneral


end IsaWitness.ModelIface.Decode.FormsStep.VectorTransferDupIns
