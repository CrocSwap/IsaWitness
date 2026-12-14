/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.S.Transfer

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1
open Bytes SimdLength LdstKit
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def storeFinish (w : BitVec 32) (imm : Bool) (vl : Nat) : Prog :=
  if imm then
    St1bBi.finish ⟨w.extractLsb' 21 2, w.extractLsb' 16 4, w.extractLsb' 10 3,
      w.extractLsb' 5 5, w.extractLsb' 0 5⟩ vl
  else
    St1bBr.finish ⟨w.extractLsb' 21 2, w.extractLsb' 16 5, w.extractLsb' 10 3,
      w.extractLsb' 5 5, w.extractLsb' 0 5⟩ vl

variable [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]

theorem storeFinishRun (s : State) (w : BitVec 32) (imm : Bool)
    (valid : imm = false → (w.extractLsb' 16 5).toNat ≠ 31) :
    let p := planOf s w true imm
    let res := (storeFinish w imm p.vlBits).run s
    let rn := w.extractLsb' 5 5
    ∃ u seed, u = { s with choiceOcc := u.choiceOcc } ∧
      (StoreRun p (sourceByte s w p)
        (accSVEV2 .MemOp_STORE false true (if imm then rn.toNat != 31 else true) seed s.regs)
        u res ∨ (rn.toNat = 31 ∧ spBad s.regs = true ∧ res = AArch64_SPAlignmentFault () u)) := by
  cases imm
  · let x : St1bBr.Fields := ⟨w.extractLsb' 21 2, w.extractLsb' 16 5, w.extractLsb' 10 3,
      w.extractLsb' 5 5, w.extractLsb' 0 5⟩
    obtain ⟨u, seed, fr, cut⟩ := St1bBr.finishCut x (lengthAt s.regs).toNat s
    refine ⟨u, seed, fr, ?_⟩
    rcases cut with pass | fault
    · left
      unfold storeFinish
      simp only [Bool.false_eq_true, ite_false]
      erw [pass]
      exact storeRunPlan s u w false _ _ (fun i => storePlanBr s w i (valid rfl))
    · exact .inr fault
  · let x : St1bBi.Fields := ⟨w.extractLsb' 21 2, w.extractLsb' 16 4, w.extractLsb' 10 3,
      w.extractLsb' 5 5, w.extractLsb' 0 5⟩
    obtain ⟨u, seed, fr, cut⟩ := St1bBi.finishCut x (lengthAt s.regs).toNat s
    refine ⟨u, seed, fr, ?_⟩
    rcases cut with pass | fault
    · left
      unfold storeFinish
      simp only [ite_true]
      erw [pass]
      refine storeRunPlan s u w true _ (St1bBi.address x.imm4.toInt
        (St1bBi.lanes x (lengthAt s.regs).toNat) (base x.rn s.regs)) ?_
      intro i
      unfold St1bBi.lanes St1bBi.width
      rw [storeWidth, storeCheckedDiv]
      exact storePlanBi s w i
    · exact .inr fault

end IsaWitness.Std.SveV1
