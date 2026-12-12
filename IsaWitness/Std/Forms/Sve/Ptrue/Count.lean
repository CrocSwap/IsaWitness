/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.SimdLengthQuery
public import IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Std.Forms.Sve.Cntb.Elements
import all IsaWitness.Std.Forms.Sve.Cntb.Elements
import all IsaWitness.Std.Forms.Sve.PredicateCount.Defs

public section
namespace IsaWitness.Std.Forms.Sve.Ptrue
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

theorem decodePredCount_run (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (pattern : BitVec 5) (w : Int) (hw : w ∈ [8, 16, 32, 64]) :
    DecodePredCount pattern w s =
      .ok (Cntb.elements (lengthAt s.regs / w) pattern)
        (bumpState 1743 (BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s)) := by
  have vlRun := currentLength_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0 cfg.implementationParameters
  have valid : ValidImplementedVectorLength (lengthAt s.regs) := roundedLength_valid _ _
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

end IsaWitness.Std.Forms.Sve.Ptrue
end
