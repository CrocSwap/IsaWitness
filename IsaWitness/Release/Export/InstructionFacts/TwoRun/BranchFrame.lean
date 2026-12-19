/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.BranchFrame
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
import IsaWitness.ModelIface.Core.Export.TwoRunFacts

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail ArmFull IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 20000

export _root_.IsaWitness.Release.TwoRun (brbeOffR_agreeB)

open IsaWitness.ModelIface.Arch.BranchProfOff
theorem branchRegisters : ∃ r t : Regs, BrbeOffR r ∧ Agree brbeLocs r t := by
  refine ⟨start.regs, start.regs, ?_, ?_⟩
  · unfold BrbeOffR Regime.haveEL
    decide +kernel
  · have hA : ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
    exact fun l _ => hA.agree_of_frames (fp := []) (g := id) (fun _ => rfl)
      (fun _ h => nomatch h) start.regs l (List.mem_singleton_self l)

end IsaWitness.Release.Export.InstructionFacts.TwoRun
