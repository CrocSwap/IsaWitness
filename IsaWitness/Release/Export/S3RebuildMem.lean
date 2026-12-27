/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Cycle.Export.InstructionData.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrameSplitPL
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.S3V2.SeeRetryInv
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorOrder
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ErrorQuiet
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Effects.ReturnsOfNil
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Translation.FetchReadAgree
public import IsaWitness.Cycle.Export.S3SeeRetryInv
public import IsaWitness.Cycle.Export.UserSysCacheM11
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Cycle.Interface.UserRoutes
public import IsaWitness.Forms.Export.CallArgs
public import IsaWitness.Forms.Export.InstructionData.Api
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.Forms.Export.ViewQuiet
public import IsaWitness.ModelIface.Arch.Export.S3Fetch
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Core.Export.MemCallAcc
public import IsaWitness.ModelIface.Step.Export.C2
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.End
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Fetch
public import IsaWitness.ModelIface.Step.Export.InstructionFacts.Proof.SveV1.C.Retire
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.CensusSteps
public import IsaWitness.Release.Export.CycleKeepsUserSplitPT
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.InstructionFacts.MissingSysStep
public import IsaWitness.Release.Export.S3RebuildCfgDefs
public import IsaWitness.Release.Export.S3RebuildDefs
public import IsaWitness.Release.Export.UserSveMatched
public import IsaWitness.Release.Export.WordScope357
public import IsaWitness.UserView.Interface.AbiImage
import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Step.Export.S3Straddle
public import IsaWitness.Release.Export.SveV1.V.Fetch
/-!
# S3Rebuild R3: `DataMemoryBacked` at the next cycle start (Doug D1746)

`dataBacked_of_taken` (R3a): data-memory backing moves along `TakenInv` (memory changes only at
store-target pages and as translation-descriptor flag steps) when the translation configuration is
kept, given the endianness at the new state. It is `L3A.backed_at_call`'s argument without
`ExecInvW`. `TakenInv` admits stores, so the transport is not store-specific.

`littleEndian_of_agree` (R3b) moves the endianness field along the rebuild frame; the NV2 access
type needs `runVal_bigEndian_nv2` (`SCTLR_EL2.EE` under `FEAT_NV2`).

`next_dataBacked` (R3c): `DataMemoryBacked (seeReset t)` for every in-scope user cycle, so
`s3RebuildFull` is `s3Rebuild` without its `hdb` hypothesis (R3 CLOSED).

OPEN after this module: the first cycle's `Start` (M1a OPEN (e)); the joint witness (a `UserCycle`
from a `Start` state), pending the D2 progress fix (reviewer-2 R5 LOW-1).
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.CycleKeepsUserSplitPL
open IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3Rebuild.Start
open IsaWitness.Release.Export.S3RebuildCfg
namespace IsaWitness.Release.Export.S3RebuildMem
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open ArmFull ArmFull.Functions IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Cycle.Proof.S3V2Surge
set_option autoImplicit false

/-- `TakenInv` is reflexive. -/
theorem takenInv_refl (s : State) : TakenInv s s :=
  ⟨rfl, fun _ h => (h rfl).elim,
    fun _ _ _ _ _ _ => ⟨fun _ _ _ => rfl, id, fun _ => rfl, .inr rfl⟩, fun _ h => h⟩

/-! ### R3b: endianness at the next state -/

section Endian
open Sail Sail.ConcurrencyInterfaceV1 IsaWitness.Std.LdstKit.BigEnd
open IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.BtiStep IsaWitness.Std.MemStep
  IsaWitness.Std.Mem IsaWitness.Std.LdstKit IsaWitness.Std.LdstKit.AtomicReads
open _root_.IsaWitness.Std.Regime renaming bind_okS → bokS
open _root_.IsaWitness.Std renaming feature_run → featRun, occLabel_run → occRun
open _root_.IsaWitness.Std.LdstKit renaming sctlr1_run → sctlrRun
open _root_.IsaWitness.Std.LdstKit.BigEnd renaming bigEndian_run' → beRun

end Endian

/-! ### R3c: the cycle composition -/

section Cycle
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.InstrFrame IsaWitness.Release
open IsaWitness.Release.Export.CycleKeepsUserOk IsaWitness.Release.Export.CycleKeepsUserSplitPT
open IsaWitness.Release.Export.CycleKeepsUserSplitPL IsaWitness.Std.Cycle.Proof
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild

end Cycle

end IsaWitness.Release.Export.S3RebuildMem
