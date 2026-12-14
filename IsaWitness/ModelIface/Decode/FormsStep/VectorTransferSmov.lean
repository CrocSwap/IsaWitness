/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorTransferSmovQ0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorTransfer` SMOV (1 form) (ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorTransferSmovQ0.Smov
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorTransferSmov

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

namespace Smov
private theorem decodeQ1 (imm5 : BitVec 5) (d n : BitVec 5) (s : State) :
    decode_smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed d n imm5 (1#1) s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor imm5 (1#1) d ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases cases5 imm5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only
        [decode_smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed, modelFor,
        moveAllowed,
      selectedSize, ElemSize.decode, ElemSize.tag, lane5, lowest5, lowestTag, valid, nat,
          ArmFull.assert, PreSail.assert,
      bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte] <;>
    cases eod : __ArmCertEndOfDecode () s <;>
    simp only [eod, PreSail.sailThrow, EStateM.throw] <;> rfl

private theorem decodeFields (imm5 : BitVec 5) (q : BitVec 1) (d n : BitVec 5) (s : State) :
    decode_smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed d n imm5 q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor imm5 q d ⟨n.toNat, n.isLt⟩) s := by
  rcases cases1 q with rfl | rfl
  · exact decodeQ0 imm5 d n s
  · exact decodeQ1 imm5 d n s



def prog (imm5 : BitVec 5) (q : BitVec 1) (d : BitVec 5) (n : Fin 32) : Prog :=
  if valid imm5 q then
    let selected := selectedSize imm5
    moveProg (selected.lane imm5) d
      (moveValue true (q == 1#1) selected (ElemSize.indexedWidth imm5) (selected.lane imm5) n)
  else .raise (fun _ => .Error_Undefined ())

theorem step_smov {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (imm5 rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed
      = Form.value
      Form.smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed)
    (hq : fld word 30 1 = q) (himm5 : fld word 16 5 = imm5)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (prog imm5 q rd ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := modelFor imm5 q rd ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 11 < segs.length := by change 11 < 16; decide
    let arm := segs[11].get ⟨15, by change 15 < 34; decide⟩
    have hp : word &&& 0xBFE0FC00#32 = 0x0E002C00#32 := pinned
    have hroute := decodeCertified (real := real) pc s 11 hseg none 860 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_smov_advsimd_aarch64_instrs_vector_transfer_integer_move_signed
      (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 30 1) _ = _
    rw [hrd, hrn, himm5, hq]
    rcases cases1 q with rfl | rfl
    · exact VectorTransferSmovQ0.Smov.decodeQ0 imm5 rd rn _
    · exact decodeQ1 imm5 rd rn _
  · by_cases good : valid imm5 q = true
    · have validSize : moveAllowed true (q == 1#1) (selectedSize imm5) = true := by
        cases yes : moveAllowed true (q == 1#1) (selectedSize imm5)
        · simp [valid, yes] at good
        · rfl
      simp only [modelFor, prog, good, ↓reduceIte]
      exact moveModel_run true (q == 1#1) (selectedSize imm5) (ElemSize.indexedWidth imm5)
        ((selectedSize imm5).lane imm5) rd ⟨rn.toNat, rn.isLt⟩ (dataSize_legal _)
        ((selectedSize imm5).lane_fits imm5) (moveAllowed_fits _ _ _ validSize) _
        (hRdy.preparedConfig ready _ [])
    · simp only [modelFor, prog, good, ↓reduceIte]; rfl

end Smov


end IsaWitness.ModelIface.Decode.FormsStep.VectorTransferSmov
