/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.Memory.Translation.AsyncRun

open IsaWitness.Release.Export.Assumptions (ChipPremises)
open IsaWitness.Release.Export.Proof.Translation (CodeBytesKept WalkBytesKept)
@[expose] public noncomputable section
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Std
open IsaWitness.Std.Release
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.Translate IsaWitness.Std.Mem IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Translation IsaWitness.Release.Export.Proof.Translation

namespace IsaWitness.Std.Release
set_option autoImplicit false
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
variable {s t : State} {acc : AccessDescriptor} {c : Cfg}
variable {canon inv : InventoryWitnesses}

omit [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.MpamIFetch.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts] in
theorem WordPremises357S.of_local_change (w : WordPremises357S canon inv s c acc)
    (regs : t.regs = s.regs) (kept : WalkBytesKept s t s.regs._PC acc c)
    (code : CodeBytesKept s t c acc) {acc' : AccessDescriptor}
    (eq : accessOf acc' true = accessOf acc true) : WordPremises357S canon inv t c acc' := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, by rw [regs]; exact w.ls64Out, w.invCanon⟩, ?_⟩
  all_goals
    intro alt ha pa a g p ok
    rw [regs, eq, kept.walk] at ha
    rw [code.word ha ok]
  · exact w.witnessed alt ha pa a g p ok
  · exact w.classified alt ha pa a g p ok
  · exact w.noLdxpDefect alt ha pa a g p ok
  · exact w.noImpDefSys alt ha pa a g p ok
  · rw [regs]
    exact w.esbCfg alt ha pa a g p ok
  · exact w.word357 alt ha pa a g p ok

end IsaWitness.Std.Release
