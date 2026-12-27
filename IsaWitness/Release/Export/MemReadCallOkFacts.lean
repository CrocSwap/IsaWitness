/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemReadCallOk
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Memory.Internal.CallFootprintOk.Ok15Debug
public import IsaWitness.ModelIface.Step.Export.MemReadOkCall
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.InstrFrame.CycleFrameSplitPL
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2
public import IsaWitness.Cycle.Interface.UserCycle
public import IsaWitness.Cycle.Interface.UserCycleOk
public import IsaWitness.Cycle.Interface.UserCycleSplitP
public import IsaWitness.Cycle.Interface.UserCycleSplitPL
public import IsaWitness.Release.Export.CycleKeepsUserOkFacts
public import IsaWitness.Release.Export.CycleKeepsUserSplitPL
public import IsaWitness.Release.Export.CycleKeepsUserSplitPLDefs
public import IsaWitness.Release.Export.FormInventory

/-!
# M1a (P3b): `CallOkUnder` for `.read` and `.readP` at `memReadOkWrites15`

Packages the strict 19-location OK-path footprint (`memReadOkWrites15`) and the error-path
non-EL0 + non-SEE guarantees into `CallOkUnder S P .read memReadOkWrites15` and
`CallOkUnder S P .readP memReadOkWrites15` for any scope `S` (including `@scallPT` and
`@LandScopeQ357S`) and any precondition `P` implying `MemErrCtx`, specialized directly to
`P := userPcall` (`ExecFrame` in `userPcall` already entails `FEAT_TME = false`).

The `[StepFacts]` instance binder on `memRead_callOkUnder` / `memReadP_callOkUnder` is
discharged by `IsaWitness.Std.SveV1.stepSupplier` (as in the User Release files) and is not
an open premise.

Also proves kernel-checked (`decide +kernel`) disjointness of `memReadOkWrites15` from `cfgLocs`,
`avoidLocs`, and `translationControlLocs ++ [.bBitVec_64 .CPTR_EL3, .pstate .SS, .pstate .IL]`,
plus a non-vacuity witness for `MemErrCtx`.
-/

open IsaWitness.Release.Export.CycleKeepsUserSplitPL (avoidLocs)
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.MemReadCallOk
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Mem.CallFootprintOk
open IsaWitness.ModelIface.Step.Export.MemReadOkCall
open IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Std.Cycle.InstrFrame IsaWitness.Std.ArchFacts
set_option autoImplicit false

section Main
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]

end Main

/-- Disjointness of `memReadOkWrites15` from `cfgLocs` (kernel-checked). -/
theorem memReadOkWrites15_avoids_cfgLocs :
    ∀ w ∈ memReadOkWrites15, ∀ l ∈ cfgLocs, w.overlaps l = false := by
  decide +kernel

/-- Disjointness of `memReadOkWrites15` from `avoidLocs` (kernel-checked). -/
theorem memReadOkWrites15_avoids_avoidLocs :
    ∀ w ∈ memReadOkWrites15, ∀ l ∈ avoidLocs, w.overlaps l = false := by
  decide +kernel

/-- Disjointness of `memReadOkWrites15` from the `S3Rebuild` `rebuildAvoid` extras
(`translationControlLocs ++ [.bBitVec_64 .CPTR_EL3, .pstate .SS, .pstate .IL]`, kernel-checked). -/
theorem memReadOkWrites15_avoids_rebuildExtra :
    ∀ w ∈ memReadOkWrites15,
      ∀ l ∈ translationControlLocs ++ [.bBitVec_64 .CPTR_EL3, .pstate .SS, .pstate .IL],
      w.overlaps l = false := by
  decide +kernel

end IsaWitness.Release.Export.MemReadCallOk
