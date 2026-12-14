/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Step.Interface.S3SysRegDispatch
public import IsaWitness.ModelIface.Step.Interface.S3SyncEnd
public import IsaWitness.ModelIface.Step.Interface.S3ExecChain
public import IsaWitness.ModelIface.Arch.Interface.S3El3Traps
public import IsaWitness.ModelIface.Arch.Interface.S3Fetch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.Security
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.Facts
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.PropsWalk
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Fetch.FetchWord
public import IsaWitness.ModelIface.Step.Interface.S3ExecSet
public import IsaWitness.ModelIface.Step.Interface.S3MemHelpers
import IsaWitness.Cycle.Proof.S3V2.SysRegDispatch

public section
/-! [X] (D1058): exports `sysRegDispatchClosedPt357_proved` for `Release.S3V2Wiring`. -/
set_option autoImplicit false

namespace IsaWitness.Export.S3SysRegDispatch
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

/-- Discharges `S3V2Top.Facts.sysRegDispatchClosedPt357_proved`. -/
theorem sysRegDispatchClosedPt357_proved (canon : InventoryWitnesses)
    (hCL : ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Step.S3SysRegDispatch.Facts]
    [IsaWitness.ModelIface.Arch.S3El3Traps.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    [IsaWitness.ModelIface.Step.S3SyncEnd.Facts] :
    S3V2F.sysRegDispatchClosedPt357_proved canon :=
  IsaWitness.Cycle.Proof.S3V2.SysRegDispatch.sysRegDispatchClosedPt357_proved
    canon hCL hSA hS4

open IsaWitness.ModelIface.Step.S3SysRegDispatch
open IsaWitness.Std.Regime ArmFull ArmFull.Functions

theorem dispatchAtGap (canon : InventoryWitnesses)
    (hCL : ArchFacts.CfgAtControlLocal)
    (hSA : ∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1)
    (hS4 : IsaWitness.Std.Cycle.s4_fetchInstr_stmt)
    [IsaWitness.ModelIface.ModelFacts.ForArch]
    [IsaWitness.ModelIface.ModelFacts.Kit.Memory.Internal.Security.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.Facts.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.PropsWalk.Facts]
    [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchWord.Facts]
    [IsaWitness.ModelIface.Step.S3ExecSet.Facts]
    [IsaWitness.ModelIface.Step.S3MemHelpers.Facts]
    [IsaWitness.ModelIface.Arch.S3Fetch.Facts]
    [IsaWitness.ModelIface.Step.S3ExecChain.Facts]
    {W : Footprint} {sX : State} (hGap : GapCtx canon W sX)
    (hSpm : SysGen.SpmOffAt W sX) (hPmuSw : PmuSwOffAt W sX)
    (hNoPie : featureAt sX.regs .FEAT_S1PIE = false)
    (hNoPoe : featureAt sX.regs .FEAT_S1POE = false)
    (hTdcc : tdccAtom.holds sX.regs = true) :
    haveEL sX.regs EL3 = true ∧ DispatchInvs W sX :=
  IsaWitness.Cycle.Proof.S3V2.SysRegDispatch.dispatchAtGap canon hCL hSA hS4
    hGap hSpm hPmuSw hNoPie hNoPoe hTdcc

end IsaWitness.Export.S3SysRegDispatch
