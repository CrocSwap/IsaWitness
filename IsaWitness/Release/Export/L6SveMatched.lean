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

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.S3ExecChain IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
attribute [local instance] stepSupplier

open IsaWitness.Chip IsaWitness.Chip.GB10

private theorem midMatch {before after : Regs}
    (frame : Footprint.restore userMidFp before after = before)
    (matched : MatchesChipFull gb10 before) : MatchesChipFull gb10 after := by
  rw [← frame] at matched
  simp only [userMidFp, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy] at matched
  exact matched

theorem reachedMatch {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : FetchHyp s c acc) (matched : MatchesChipFull gb10 s.regs)
    (reach : ReachExec s f x drawn w) :
    MatchesChipFull gb10 x.regs ∧ ThisInstrA64 x.regs := by
  obtain ⟨m, rf, fetch, mid⟩ := reach
  obtain ⟨regs, phase, _, start, _⟩ :=
    fetchInstrOk IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt
      IsaWitness.Export.S4.s4_fetchInstr H rf fetch
  obtain ⟨_, same, _, _, _, enc, _, frame⟩ := Facts.userMid_step f .__A64 w phase
  rw [mid] at same
  cases same
  refine ⟨midMatch frame ?_, enc⟩
  rw [regs]
  change MatchesChipFull gb10 m.regs
  rw [start]
  exact matched

end IsaWitness.Std.SveV1
