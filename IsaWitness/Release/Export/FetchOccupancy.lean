/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.SveV1.C
public import IsaWitness.ModelIface.Step.Export.SveV1.C
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Fetch
import IsaWitness.Release.Instruction.Atomic.Synthetic.Poll
import IsaWitness.ModelIface.Step.Export.S3Prefix

public section
namespace IsaWitness.Release.InstructionOccupancy
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SveV1 IsaWitness.Std.Cycle
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Release.Instruction.Atomic.Synthetic
attribute [local instance] stepSupplier

theorem fetchReached : ∃ s f x c acc drawn w, FetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
    ReachExec s f x drawn w ∧ Mem.Store.MemPremises s := by
  obtain ⟨c, acc, H, alt, ha, a, g, p, ok⟩ := mappedFetch
  obtain ⟨req, u, v, draw, poll⟩ := pollSkip
  obtain ⟨m, drawn, rf⟩ := reachFetch H draw poll
  obtain ⟨f, x, r⟩ := fetchMapped H rf (by decide +kernel) ha ok
  exact ⟨st, f, x, c, acc, drawn, _, H, chipMatch, r, premises⟩

end IsaWitness.Release.InstructionOccupancy
