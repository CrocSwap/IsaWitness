/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.CycleKeepsUserOkDefs
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Interface.InstructionBytes

@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory

open IsaWitness.Release.Export.CycleKeepsUserOk

namespace IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.CodeFetchView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Release
open IsaWitness.Release.Export.CycleKeepsUserOk

open IsaWitness.Std.Release
set_option autoImplicit false

/-- The cycle-start bundle at `seeReset s`, at the card's `fullInventory`: the hypotheses of
`CycleKeepsUserSplitPL` other than the per-word obligation. `s3Rebuild` returns it at the next
cycle, so it iterates. -/
structure Start (real : Type) [SailReal real] (inv : InventoryWitnesses) (s : State)
    (c : Translate.Cfg) (acc : AccessDescriptor) (w : BitVec 32) (sF : State) : Prop where
  H : S3HypFullG IsaWitness.Release.Export.FormInventory.fullInventory inv (seeReset s) c acc
  hcs : CfgScope (seeReset s)
  hWR : WitnessedRetry inv (seeReset s) c acc
  hRS : S3RunScope real @LandScopeQ357S inv (seeReset s)
  hRT : S3RetryScope real @LandScopeQ357S inv (seeReset s)
  hfetch : __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF
  hK : CycleReadyKept (seeReset s)
  hP : userP (seeReset s)

section
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
  {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor} {w : BitVec 32} {sF : State}
end

end IsaWitness.Release.Export.S3Rebuild
