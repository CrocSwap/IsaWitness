/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Access

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Ptrue
open SimdAccess SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.ModelIface.Decode.FormsStep
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hRun : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hTrap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]
variable [hLen : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]

variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

theorem decodePredCount_run (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (pattern : BitVec 5) (w : Int) (hw : w ∈ [8, 16, 32, 64]) :
    DecodePredCount pattern w s =
      .ok (SveCntb.elementsFor (lengthAt s.regs / w) pattern)
        (bumpState 1743 (BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s)) := by
  have vlRun := hLen.currentLength_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0
      cfg.implementationParameters
  have valid : ValidImplementedVectorLength (lengthAt s.regs) := hLen.roundedLength_valid _ _
  have widths : fdiv_int (lengthAt s.regs) w = lengthAt s.regs / w ∧
      lengthAt s.regs / w ∈ [2,4,8,16,32,64,128,256] := by
    generalize lengthAt s.regs = vl at ⊢ valid
    simp only [ValidImplementedVectorLength, List.mem_cons, List.not_mem_nil, or_false] at valid hw
    rcases valid with rfl | rfl | rfl | rfl | rfl <;>
      rcases hw with rfl | rfl | rfl | rfl <;> decide
  unfold DecodePredCount
  simp only [bind, EStateM.bind, vlRun]
  rw [widths.1]
  have counts := widths.2
  generalize lengthAt s.regs / w = count at ⊢ counts
  simp only [List.mem_cons, List.not_mem_nil, or_false] at counts
  rcases counts with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases pattern with
    | ofFin i =>
      obtain ⟨n, bound⟩ := i
      iterate 32
        rcases n with _ | n
        · rfl
      omega

end IsaWitness.Std.SveV1.Ptrue
