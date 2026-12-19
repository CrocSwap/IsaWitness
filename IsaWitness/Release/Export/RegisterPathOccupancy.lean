/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SveV1.P.AccessPath
import IsaWitness.Release.Export.UserSplitReady
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Step.Export.SveV1.L

public section
namespace IsaWitness.Release.InstructionOccupancy
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SveV1
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Forms.Impl.Forms.Sve
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem both : CycleExecReady start ∧ MatchesChipFull gb10 start.regs := by
  refine ⟨IsaWitness.Release.Instruction.Lanes.Split.ready, ?_⟩
  obtain ⟨i, ⟨midr, revidr, feat⟩, sve, sme⟩ := UpperWitness.matched
  exact ⟨i, ⟨midr, revidr, feat⟩, sve, sme⟩

theorem cntbPathInput :
    ∃ (_ : Cntb.Fields) (_ : Bool) (s : State), CycleExecReady s ∧ MatchesChipFull gb10 s.regs :=
  ⟨⟨0, 31, 0⟩, true, start, both⟩

theorem dupPathInput :
    ∃ (_ : Dup.Fields) (_ : Bool) (s : State), CycleExecReady s ∧ MatchesChipFull gb10 s.regs :=
  ⟨⟨0, 0, 0⟩, true, start, both⟩

theorem ptruePathInput :
    ∃ (_ : Ptrue.Fields) (_ : Bool) (s : State), CycleExecReady s ∧ MatchesChipFull gb10 s.regs :=
  ⟨⟨3, 31, 0⟩, true, start, both⟩

theorem whileloPathInput :
    ∃ (_ : Whilelo.Fields) (_ : Bool) (s : State), CycleExecReady s ∧ MatchesChipFull gb10 s.regs :=
  ⟨⟨0, 0, 0, 0, 0⟩, true, start, both⟩

end IsaWitness.Release.InstructionOccupancy
