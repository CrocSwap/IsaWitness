/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorTransfer` UMOV Q=0 decode (ported D937 / D969)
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

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorTransferUmovQ0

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

namespace Umov
def selectedSize (imm5 : BitVec 5) : ElemSize := (ElemSize.decode imm5).getD .byte

def valid (imm5 : BitVec 5) (q : BitVec 1) : Bool :=
  (ElemSize.decode imm5).isSome && moveAllowed false (q == 1#1) (selectedSize imm5)


noncomputable def modelFor (imm5 : BitVec 5) (q : BitVec 1) (d : BitVec 5) (n : Fin 32) :
    SailM Unit :=
  if valid imm5 q then
    let selected := selectedSize imm5
    moveModel false (q == 1#1) selected (ElemSize.indexedWidth imm5) (selected.lane imm5) d n
  else sailThrow (.Error_Undefined ())



theorem decodeQ0 (imm5 : BitVec 5) (d n : BitVec 5) (s : State) :
    decode_umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned d n imm5 (0#1) s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor imm5 (0#1) d ⟨n.toNat, n.isLt⟩) s := by
  have nat (r : BitVec 5) : Sail.Int.toNatChecked (r.toNat : Int) = r.toNat := by simp
  rcases cases5 imm5 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) only
        [decode_umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned, modelFor,
        moveAllowed,
      selectedSize, ElemSize.decode, ElemSize.tag, lane5, lowest5, lowestTag, valid, nat,
          ArmFull.assert, PreSail.assert,
      bind, EStateM.bind, pure, EStateM.pure, ↓reduceIte] <;>
    cases eod : __ArmCertEndOfDecode () s <;>
    simp only [eod, PreSail.sailThrow, EStateM.throw] <;> rfl


end Umov


end IsaWitness.ModelIface.Decode.FormsStep.VectorTransferUmovQ0
