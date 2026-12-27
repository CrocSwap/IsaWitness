/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.Forms.Export.CardEncode
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.Release.Export.KitMemDefsFacts
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.TwoRunBridge
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.Phases

/-! The user registers after two instruction ends are equal when the two
states before the ends agree on the user locations and on what the end
reads. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.Interrupt.Retire
open IsaWitness.Std IsaWitness.ModelIface.Model
open IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Cycle.Proof
open Sail ArmFull ArmFull.Functions
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg.Facts (agree_trans agree_symm)
set_option autoImplicit false
set_option maxRecDepth 20000

theorem low (d s : BitVec 2048) :
    ((d &&& ~~~vlowMask) ||| (s &&& vlowMask)).extractLsb' 0 128 = s.extractLsb' 0 128 := by
  ext j hj
  have lt : j < 2048 := by omega
  have m : vlowMask.getLsbD j = true := by
    show ((BitVec.allOnes 128).setWidth 2048).getLsbD j = true
    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
    simp [hj, lt]
  simp only [BitVec.getElem_extractLsb', Nat.zero_add, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, m]
  simp

end IsaWitness.Release.Export.Interrupt.Retire
end
