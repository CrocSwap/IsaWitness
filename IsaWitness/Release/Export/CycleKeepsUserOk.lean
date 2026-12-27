/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.CycleKeepsUser
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrameOk
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Cycle.Interface.UserCycleOk
/-!
# M1a (P5, D1746 option 1 + 2b): `CycleKeepsUserOk`

`cycleKeepsUserOk : CycleKeepsUserOk fullInventory @LandScopeQ357S userP keepLocs`, with every
model fact from the exports. It is `cycleKeepsUser`'s proof with the cycle frame `cycle_agree_P`
(`FormAvoidsOk`'s per-call frames under the call-site precondition `userP`) in place of
`cycle_agree`.

`userP`: the three debug-resource counts are chosen (`≠ -1`, so the lazy draws in
`C27cEnsureDebugConfig` do not run on a call's normal path) and no transaction is open (TME absent
or `TSTATE.depth = 0`). It reads only `keepLocs` (`userP_det`), so the frame carries it to every call
site and to the next reset.
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
namespace IsaWitness.Release.Export.CycleKeepsUserOk
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open IsaWitness.Release.Export.CycleKeepsUser
set_option autoImplicit false

open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts (agree_refl agree_trans)

theorem userP_det : PDetermined userP keepLocs := by
  intro a b h ⟨⟨h1, h2, h3⟩, h4⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rw [← agree_bInt' h .NUM_BREAKPOINTS (by decide)]; exact h1
  · rw [← agree_bInt' h .NUM_WATCHPOINTS (by decide)]; exact h2
  · rw [← agree_bInt' h .«__num_ctx_breakpoints» (by decide)]; exact h3
  · rcases h4 with h4 | h4
    · exact .inl ((featureAt_of_agree h (by decide) _).symm.trans h4)
    · exact .inr (by rw [← agree_tstate h (by decide)]; exact h4)

section Main
variable [hPmu : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]
  [hUE : IsaWitness.ModelIface.Step.UserEndFrame.Facts]
  [hSE : IsaWitness.ModelIface.Step.S3SyncEnd.Facts]
variable {canon : InventoryWitnesses} [hF : IsaWitness.Cycle.Proof.S3V2Top.Facts canon]
  [IsaWitness.Cycle.Proof.S3V2Top.Leaves] [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreCompose.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.RestoreComposeMono.Facts]
  [IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
  [lr : IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Restore.Facts]

variable
  [IsaWitness.ModelIface.ModelFacts.Base.Draw.Facts]
  [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
  [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
  [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
  [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
  [IsaWitness.ModelIface.Step.S3MemHelpers.Facts] [IsaWitness.ModelIface.Step.StepFacts]

end Main

end IsaWitness.Release.Export.CycleKeepsUserOk
