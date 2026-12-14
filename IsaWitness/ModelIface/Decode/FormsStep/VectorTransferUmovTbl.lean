/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SimdKit
public import IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
public import IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
public import IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel
public import IsaWitness.ModelIface.Decode.FormsStep.VectorTransferUmovQ0
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.VectorHalves
public import IsaWitness.ModelIface.Decode.FixedBits

/-!
# `FormsStep` for `VectorTransfer` UMOV/TBL/TBX (3 forms) (ported D937 / D969)
-/

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.VectorLanes IsaWitness.Std.SimdReg IsaWitness.Std.SimdAccess
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.SimdSegments IsaWitness.ModelIface.Decode.FormsStep.SimdKit
open IsaWitness.ModelIface.Decode.FormsStep.VectorLogical
open IsaWitness.ModelIface.Decode.FormsStep.VectorPermute
open IsaWitness.ModelIface.Decode.FormsStep.VectorTransferKernel
open IsaWitness.ModelIface.Decode.FormsStep.VectorTransferUmovQ0.Umov
set_option autoImplicit false
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Decode.FormsStep.VectorTransferUmovTbl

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
theorem decodeQ1 (imm5 : BitVec 5) (d n : BitVec 5) (s : State) :
    decode_umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned d n imm5 (1#1) s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => modelFor imm5 (1#1) d ⟨n.toNat, n.isLt⟩) s := by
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



def prog (imm5 : BitVec 5) (q : BitVec 1) (d : BitVec 5) (n : Fin 32) : Prog :=
  if valid imm5 q then
    let selected := selectedSize imm5
    moveProg (selected.lane imm5) d
      (moveValue false (q == 1#1) selected (ElemSize.indexedWidth imm5) (selected.lane imm5) n)
  else .raise (fun _ => .Error_Undefined ())

theorem step_umov {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (imm5 rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned
      = Form.value
      Form.umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned)
    (hq : fld word 30 1 = q) (himm5 : fld word 16 5 = imm5)
    (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (prog imm5 q rd ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := modelFor imm5 q rd ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 14 < segs.length := by change 14 < 16; decide
    let arm := segs[14].get ⟨29, by change 29 < 36; decide⟩
    have hp : word &&& 0xBFE0FC00#32 = 0x0E003C00#32 := pinned
    have hroute := decodeCertified (real := real) pc s 14 hseg none 1022 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    change decode_umov_advsimd_aarch64_instrs_vector_transfer_integer_move_unsigned
      (fld word 0 5) (fld word 5 5) (fld word 16 5) (fld word 30 1) _ = _
    rw [hrd, hrn, himm5, hq]
    rcases cases1 q with rfl | rfl
    · exact VectorTransferUmovQ0.Umov.decodeQ0 imm5 rd rn _
    · exact decodeQ1 imm5 rd rn _
  · by_cases good : valid imm5 q = true
    · have validSize : moveAllowed false (q == 1#1) (selectedSize imm5) = true := by
        cases yes : moveAllowed false (q == 1#1) (selectedSize imm5)
        · simp [valid, yes] at good
        · rfl
      simp only [modelFor, prog, good, ↓reduceIte]
      exact moveModel_run false (q == 1#1) (selectedSize imm5) (ElemSize.indexedWidth imm5)
        ((selectedSize imm5).lane imm5) rd ⟨rn.toNat, rn.isLt⟩ (dataSize_legal _)
        ((selectedSize imm5).lane_fits imm5) (moveAllowed_fits _ _ _ validSize) _
        (hRdy.preparedConfig ready _ [])
    · simp only [modelFor, prog, good, ↓reduceIte]; rfl

end Umov
namespace Tbl


private theorem decodeFields (q : BitVec 1) (len : BitVec 2) (d n m : BitVec 5) (s : State) :
    decode_tbl_advsimd_aarch64_instrs_vector_transfer_vector_table d n 0#1 len m q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => tableModel true (q == 1#1) (len.toNat + 1)
          ⟨d.toNat, d.isLt⟩ ⟨m.toNat, m.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (x : Nat) : Sail.Int.toNatChecked (x : Int) = x := by simp
  have count : Sail.Int.toNatChecked ((len.toNat : Int) + 1) = len.toNat + 1 := by
    rw [show (len.toNat : Int) + 1 = ((len.toNat + 1 : Nat) : Int) by omega, nat]
  rcases cases1 q with rfl | rfl <;>
    simp only [decode_tbl_advsimd_aarch64_instrs_vector_transfer_vector_table, bind, EStateM.bind,
        nat, count] <;> rfl



def prog (q : BitVec 1) (len : BitVec 2) (d m n : Fin 32) : Prog :=
  VectorResult.prog [5019] d (tableValue true (q == 1#1) (len.toNat + 1) d m n)

theorem step_tbl {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (rm : BitVec 5) (len : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.tbl_advsimd_aarch64_instrs_vector_transfer_vector_table s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.tbl_advsimd_aarch64_instrs_vector_transfer_vector_table
      = Form.value
      Form.tbl_advsimd_aarch64_instrs_vector_transfer_vector_table)
    (hq : fld word 30 1 = q) (hrm : fld word 16 5 = rm)
    (hlen : fld word 13 2 = len) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.tbl_advsimd_aarch64_instrs_vector_transfer_vector_table)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (prog q len ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := tableModel true (q == 1#1) (len.toNat + 1) ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat,
      rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 14 < segs.length := by change 14 < 16; decide
    let arm := segs[14].get ⟨25, by change 25 < 36; decide⟩
    have hp : word &&& 0xBFE09C00#32 = 0x0E000000#32 := pinned
    have hroute := decodeCertified (real := real) pc s 14 hseg none 1007 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    have hop : fld word 12 1 = 0#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
    change decode_tbl_advsimd_aarch64_instrs_vector_transfer_vector_table
      (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 2) (fld word 16 5) (fld word 30
          1) _ = _
    rw [hrd, hrn, hop, hlen, hrm, hq]
    exact decodeFields q len rd rn rm _
  · exact hVR.result_run (dataSize_legal (q == 1#1))
      (tableModel_run true (q == 1#1) (len.toNat + 1) (Nat.zero_lt_succ _)
        ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
      (hRdy.preparedConfig ready _ [])

end Tbl
namespace Tbx


private theorem decodeFields (q : BitVec 1) (len : BitVec 2) (d n m : BitVec 5) (s : State) :
    decode_tbx_advsimd_aarch64_instrs_vector_transfer_vector_table d n 1#1 len m q s =
      EStateM.bind (__ArmCertEndOfDecode ())
        (fun _ => tableModel false (q == 1#1) (len.toNat + 1)
          ⟨d.toNat, d.isLt⟩ ⟨m.toNat, m.isLt⟩ ⟨n.toNat, n.isLt⟩) s := by
  have nat (x : Nat) : Sail.Int.toNatChecked (x : Int) = x := by simp
  have count : Sail.Int.toNatChecked ((len.toNat : Int) + 1) = len.toNat + 1 := by
    rw [show (len.toNat : Int) + 1 = ((len.toNat + 1 : Nat) : Int) by omega, nat]
  rcases cases1 q with rfl | rfl <;>
    simp only [decode_tbx_advsimd_aarch64_instrs_vector_transfer_vector_table, bind, EStateM.bind,
        nat, count] <;> rfl



def prog (q : BitVec 1) (len : BitVec 2) (d m n : Fin 32) : Prog :=
  VectorResult.prog [5019] d (tableValue false (q == 1#1) (len.toNat + 1) d m n)

theorem step_tbx {real : Type} [Sail.SailReal real]
    (q : BitVec 1) (rm : BitVec 5) (len : BitVec 2) (rn rd : BitVec 5)
    (word : BitVec 32) (pc : Int) (s : State) (bti : Bool)
    (ready : UserReady
      Form.tbx_advsimd_aarch64_instrs_vector_transfer_vector_table s)
    (hbti : featureAt s.regs .FEAT_BTI = bti)
    (pinned : word &&& Form.mask
      Form.tbx_advsimd_aarch64_instrs_vector_transfer_vector_table
      = Form.value
      Form.tbx_advsimd_aarch64_instrs_vector_transfer_vector_table)
    (hq : fld word 30 1 = q) (hrm : fld word 16 5 = rm)
    (hlen : fld word 13 2 = len) (hrn : fld word 5 5 = rn) (hrd : fld word 0 5 = rd) :
    (__DecodeA64 (real := real) pc word : SailM Unit) s =
      (Prog.setRegs (fun _ r => Register.SEE.set (Form.seeIndex
        Form.tbx_advsimd_aarch64_instrs_vector_transfer_vector_table)
        r) [.bInt .SEE]
        (BtiStep.bumps [] (EodCases.eodW bti
          (prog q len ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩)))).run s := by
  refine eodStep (m := tableModel false (q == 1#1) (len.toNat + 1) ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat,
      rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩) ready hbti ?_ ?_
  · let segs := blocks (real := real) pc word
    have hseg : 14 < segs.length := by change 14 < 16; decide
    let arm := segs[14].get ⟨26, by change 26 < 36; decide⟩
    have hp : word &&& 0xBFE09C00#32 = 0x0E001000#32 := pinned
    have hroute := decodeCertified (real := real) pc s 14 hseg none 1008 arm hp
      (restrictTop hp (by decide) (by decide)) (fun _ h => by cases h) ready.seeLt
      (by decide +kernel) rfl
    rw [hroute]
    have hop : fld word 12 1 = 1#1 := sliceOfMask (lo := 12) (len := 1) hp (by decide)
    change decode_tbx_advsimd_aarch64_instrs_vector_transfer_vector_table
      (fld word 0 5) (fld word 5 5) (fld word 12 1) (fld word 13 2) (fld word 16 5) (fld word 30
          1) _ = _
    rw [hrd, hrn, hop, hlen, hrm, hq]
    exact decodeFields q len rd rn rm _
  · exact hVR.result_run (dataSize_legal (q == 1#1))
      (tableModel_run false (q == 1#1) (len.toNat + 1) (Nat.zero_lt_succ _)
        ⟨rd.toNat, rd.isLt⟩ ⟨rm.toNat, rm.isLt⟩ ⟨rn.toNat, rn.isLt⟩) _
      (hRdy.preparedConfig ready _ [])

end Tbx


end IsaWitness.ModelIface.Decode.FormsStep.VectorTransferUmovTbl
