/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Interface.SveV1.LoadFinish
public import IsaWitness.Release.Export.SveV1.L.Plan

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1
open Bytes SimdLength LdstKit
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable [IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]
  [IsaWitness.ModelIface.ModelFacts.Kit.LoadStore.Align.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.AccDescASIMD.Facts]

theorem loadFinishRun (s : State) (w : BitVec 32) (imm : Bool)
    (valid : imm = false → (w.extractLsb' 16 5).toNat ≠ 31) :
    let p := planOf s w false imm
    let res := (loadFinish w imm p.vlBits).run s
    let rn := w.extractLsb' 5 5
    ∃ u seed, u = { s with choiceOcc := u.choiceOcc } ∧
      (LoadRun p (w.extractLsb' 0 5).toFin
        (accSVEV2 .MemOp_LOAD false true (if imm then rn.toNat != 31 else true) seed s.regs)
        u res ∨ (rn.toNat = 31 ∧ spBad s.regs = true ∧ res = AArch64_SPAlignmentFault () u)) := by
  cases imm
  · let x : Ld1bBr.Fields := ⟨w.extractLsb' 16 5, w.extractLsb' 10 3,
      w.extractLsb' 5 5, w.extractLsb' 0 5⟩
    obtain ⟨u, seed, init, data, fr, cut⟩ := Ld1bBr.finishCut x (lengthAt s.regs).toNat s
    refine ⟨u, seed, fr, ?_⟩
    rcases cut with pass | fault
    · left
      simp only [loadFinish, Bool.false_eq_true, ite_false]
      erw [pass]
      exact loadRunPlan s u w false _ _ (fun i => loadPlanBr s w i (valid rfl)) data init
    · exact .inr fault
  · let x : Ld1bBi.Fields := ⟨w.extractLsb' 16 4, w.extractLsb' 10 3,
      w.extractLsb' 5 5, w.extractLsb' 0 5⟩
    obtain ⟨u, seed, init, data, fr, cut⟩ := Ld1bBi.finishCut x (lengthAt s.regs).toNat s
    refine ⟨u, seed, fr, ?_⟩
    rcases cut with pass | fault
    · left
      simp only [loadFinish, ite_true]
      erw [pass]
      refine loadRunPlan s u w true _ (Ld1bBi.address x.imm4.toInt
        (Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8)) (base x.rn s.regs))
          ?_ data init
      intro i
      have checked : Sail.Int.toNatChecked (Int.ediv (lengthAt s.regs).toNat 8) =
        (lengthAt s.regs).toNat / 8 := storeCheckedDiv _ 8
      rw [checked]
      exact loadPlanBi s w i
    · exact .inr fault

end IsaWitness.Std.SveV1
