/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.InstrFrameCycleSplitPL
public import IsaWitness.ModelIface.Step.Export.SveV1.C
/-!
# S3Rebuild R2: `BttNotReset` at the end of a user cycle (Doug D1746, boss 07:29Z)

`Branchtypetaken` is written by the cycle's end (it overlaps `endFp`), so no frame carries it.
S3 decomposes the end of an `.instr` cycle: on `.ok`, `PMUEvent INST_RETIRED` then `userEnd`
(`instrOk_phases`); on an exception taken at EL0, `userEnd` (`instrTaken_phases`). At `sMid`,
S3's `ExecW` gives `CycleExecReady`, and `finishRetired` / `finishTaken` (SveV1 C) give
`BttNotReset` after `userEnd`. Determinism of the end phases identifies their end state with
the cycle's `t`.
-/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.S3RebuildEnd
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.InstrFrame
set_option autoImplicit false

variable {canon : InventoryWitnesses} [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]

/-- **R2.** A user `.instr` cycle ends with `Branchtypetaken` not `RESET`. -/
theorem btt_end {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s : State} {c : Translate.Cfg} {acc : AccessDescriptor} {t : State}
    (H : S3HypFullG canon inv s c acc) (hcs : CfgScope s) (hWR : WitnessedRetry inv s c acc)
    (hRS : S3RunScope real @LandScopeQ357S inv s) (hcyc : InstrCycle real inv s t) :
    BttNotReset t.regs := by
  obtain ⟨hrun, hout, hnoexc, _⟩ := hcyc
  cases hout with
  | exc cls h => exact absurd h (hnoexc cls)
  | instr w' sFetch sX sExec sMid d cs hform _ hexec hmid _ _ =>
    obtain ⟨sF', drawn, hreach⟩ := hexec
    rcases hmid with h | ⟨h, hel⟩
    · obtain ⟨hW, sP, hP, hU⟩ := instrOk_phases H hcs hWR hRS hrun hreach hform h
      obtain ⟨⟨hSR, hNS⟩, -⟩ := hW
      obtain ⟨u, t', ev, done, kept, -⟩ := IsaWitness.Std.SveV1.finishRetired ⟨hSR, hNS⟩
      have e1 : EStateM.Result.ok () u = .ok () sP := ev.symm.trans hP
      cases e1
      have e2 : EStateM.Result.ok () t' = .ok () t := done.symm.trans hU
      cases e2
      exact kept
    · obtain ⟨hW, hU⟩ := instrTaken_phases H hcs hWR hRS hrun hreach hform h hel
      obtain ⟨⟨hSR, hNS⟩, -⟩ := hW
      obtain ⟨t', done, kept, -⟩ :=
        IsaWitness.Std.SveV1.finishTaken (exec_to_end ⟨hSR, hNS⟩) hSR.btt
      have e2 : EStateM.Result.ok () t' = .ok () t := done.symm.trans hU
      cases e2
      exact kept

end IsaWitness.Release.Export.S3RebuildEnd
