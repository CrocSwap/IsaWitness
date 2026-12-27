/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.S3RebuildStartDefs
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.S3RebuildMemFacts
/-!
# S3Rebuild: the first cycle's `Start` (M1a OPEN (e), D1746)

`start_of_entry` builds `Start` at the card's entry state from the L1 premise groups by supplier
(`ChipPremises`, `OsMaintainedPremises`, the run-state bits `EntryRun`), `CfgScope`,
`ModelEmulatorOff`, `userP` and the first word's `NextWordFacts`. It is the assembly half of
`s3Rebuild`. With it the card's chain is `start_of_entry`, then `s3RebuildFull` per cycle.
-/
open IsaWitness.Release.Export.Assumptions (ChipPremises RunPremises)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.S3RebuildStart (EntryRun)
@[expose] public noncomputable section
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.Assumptions.RunPremises
open IsaWitness.Release.Export.Memory.Translation.Scope357
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.WordRunOfCode
open IsaWitness.Release.Instruction.Translation.Scope357
namespace IsaWitness.Release.Export.S3RebuildStart
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Std.Release IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.S3Rebuild
set_option autoImplicit false

/-- `RunPremises` gives `EntryRun` (a field projection: the entry premises are a subset of L1's). -/
theorem runPremises_entry {u : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (h : RunPremises u c acc) : EntryRun u :=
  ⟨h.el0, h.aarch64, h.seeClean, h.noTx, h.hnoReset, h.hnoIllegal⟩

end IsaWitness.Release.Export.S3RebuildStart
