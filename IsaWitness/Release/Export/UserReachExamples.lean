/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FetchOccupancy
public import IsaWitness.ModelIface.Arch.Interface.S3Straddle
public import IsaWitness.ModelIface.Step.Export.SveV1.C
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Step.Export.S3Prefix
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.Release.Instruction.Atomic.Synthetic.Poll

public section
namespace IsaWitness.Release.Export.UserReachExamples
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.SveV1 IsaWitness.Std.Cycle
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Release.InstructionOccupancy IsaWitness.ModelIface
open ArmFull ArmFull.Functions IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000
attribute [local instance] stepSupplier

theorem reached :
    ∃ s f x c acc drawn w, FetchHyp s c acc ∧ ReachExec s f x drawn w := by
  obtain ⟨s, f, x, c, acc, drawn, w, h, _, reach, _⟩ := fetchReached
  exact ⟨s, f, x, c, acc, drawn, w, h, reach⟩

theorem matched :
    ∃ s f x c acc drawn w, FetchHyp s c acc ∧ MatchesChipFull gb10 s.regs ∧
      ReachExec s f x drawn w := by
  obtain ⟨s, f, x, c, acc, drawn, w, h, m, reach, _⟩ := fetchReached
  exact ⟨s, f, x, c, acc, drawn, w, h, m, reach⟩

private def isHost : Option Regime → Bool
  | some .Regime_EL20 => true
  | _ => false

private theorem host {r : Option Regime} (h : isHost r = true) : r = some .Regime_EL20 := by
  cases r with
  | none => cases h
  | some r => cases r <;> first | rfl | cases h

private theorem view :
    fetchWord? st st.regs._PC = some (readWordLE st.mem 0x20000) := by
  refine Arch.S3Fetch.Facts.fetchWord_readWordLE st _ config 0x20000 none rfl
    (by decide +kernel) ?_ (by decide +kernel) ?_
  · rw [mem]
    have h : (okResult (translate config byte fetchAccess st.regs._PC)).any
        (fun r => r.1 == 0x20000 && r.2.isNone) = true := by decide +kernel
    cases e : okResult (translate config byte fetchAccess st.regs._PC) with
    | none => rw [e] at h; cases h
    | some p =>
      rw [e] at h
      obtain ⟨a, u⟩ := p
      simp only [Option.any, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at h
      rw [h.1, h.2]
  · intro i hi
    exact (backed (0x20000 + i) (by omega)).1

theorem reachedView :
    ∃ _ : ModelFacts.ForArch, Step.StepFacts ∧ Arch.S3Fetch.Facts ∧
      Step.S3ExecChain.Facts ∧ Arch.ArchFacts.Fetch.FetchWord.Facts ∧
      Arch.ArchFacts.Translate.Internal.Facts.Facts ∧
      Arch.ArchFacts.Exception.Internal.Run.Facts ∧
      Arch.ArchFacts.Memory.Internal.StoreProof.Facts ∧ Arch.ArchFacts.Fetch.FetchCongr.Open ∧
      Arch.S3Straddle.Facts ∧
      ∃ s f x c acc drawn w, FetchHyp s c acc ∧ ReachExec s f x drawn w ∧
        runVal (TranslationRegime EL0) s = some .Regime_EL20 ∧
        s.regs._PC.toNat % 4 = 0 ∧ fetchWord? s s.regs._PC = some w := by
  obtain ⟨c, acc, h, _⟩ := mappedFetch
  obtain ⟨req, u, v, draw, poll⟩ := pollSkip
  obtain ⟨m, drawn, rf⟩ := reachFetch h draw poll
  obtain ⟨f, x, r⟩ := fetchSuccess h rf (by decide +kernel) view
  exact ⟨inferInstance, stepSupplier, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    st, f, x, c, acc, drawn, _, h, r, host (by decide +kernel), by decide +kernel, view⟩

end IsaWitness.Release.Export.UserReachExamples
