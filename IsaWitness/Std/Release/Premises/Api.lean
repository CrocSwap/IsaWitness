/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Release.Premises.Defs

/-!
# The L1 cycle-start premises: API (decision 186)

`l1CycleStartPremises_iff`: the supplier grouping is exactly `S3Hyp`, so no premise is added or dropped.
Statements over `S3Hyp` (the land theorem `s3_partTaken_bound`'s `PartTakenScopedBy`) transport along it.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

namespace IsaWitness.Std.Release
set_option autoImplicit false

public section

theorem L1CycleStartPremises.toS3Hyp {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (h : L1CycleStartPremises inv s c acc) : S3Hyp inv s c acc :=
  { ready :=
      { el0 := h.runState.el0, aarch64 := h.runState.aarch64, aa64el0 := h.chip.aa64el0,
        noAArch32Above := h.chip.noAArch32Above, implementationParameters := h.chip.implementationParameters,
        securityEncoding := h.chip.securityEncoding, census := h.chip.census, seeClean := h.runState.seeClean,
        noTx := h.runState.noTx,
        cfg := { software := h.osMaintained.software, debugOff := h.osMaintained.debugOff,
                 catchQuiet := h.osMaintained.catchQuiet, cycleReady := h.osMaintained.cycleReady } }
    hacc := h.runState.hacc, tr := h.runState.tr, witnessed := h.word.witnessed, classified := h.word.classified,
    noResidual := h.runState.noResidual, noLdxpDefect := h.word.noLdxpDefect, noStep := h.osMaintained.noStep,
    hnoReset := h.runState.hnoReset, hnoIllegal := h.runState.hnoIllegal, syncCfg := h.osMaintained.syncCfg,
    intCfg := h.chip.intCfg, ls64Out := h.word.ls64Out, nonSecure := h.chip.nonSecure,
    memCfg := h.osMaintained.memCfg, gcsEnRes0 := h.chip.gcsEnRes0, invCanon := h.word.invCanon,
    ls64Dep := h.chip.ls64Dep, noImpDefSys := h.word.noImpDefSys, esbCfg := h.word.esbCfg,
    noMteStoreOnly := h.chip.noMteStoreOnly, pmuUserOff := h.osMaintained.pmuUserOff,
    mte4PAuth2 := h.chip.mte4PAuth2, el3SysTrapRes0 := h.chip.el3SysTrapRes0,
    hdataBacked := h.osMaintained.dataBacked }

theorem L1CycleStartPremises.ofS3Hyp {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} (h : S3Hyp inv s c acc) : L1CycleStartPremises inv s c acc :=
  { chip :=
      { aa64el0 := h.ready.aa64el0, noAArch32Above := h.ready.noAArch32Above,
        implementationParameters := h.ready.implementationParameters,
        securityEncoding := h.ready.securityEncoding, census := h.ready.census, intCfg := h.intCfg,
        nonSecure := h.nonSecure, gcsEnRes0 := h.gcsEnRes0, ls64Dep := h.ls64Dep,
        noMteStoreOnly := h.noMteStoreOnly, mte4PAuth2 := h.mte4PAuth2,
        el3SysTrapRes0 := h.el3SysTrapRes0 }
    osMaintained :=
      { software := h.ready.cfg.software, debugOff := h.ready.cfg.debugOff, catchQuiet := h.ready.cfg.catchQuiet,
        cycleReady := h.ready.cfg.cycleReady, syncCfg := h.syncCfg, memCfg := h.memCfg,
        pmuUserOff := h.pmuUserOff, noStep := h.noStep, dataBacked := h.hdataBacked }
    word :=
      { witnessed := h.witnessed, classified := h.classified, noLdxpDefect := h.noLdxpDefect,
        noImpDefSys := h.noImpDefSys, esbCfg := h.esbCfg, ls64Out := h.ls64Out, invCanon := h.invCanon }
    runState :=
      { el0 := h.ready.el0, aarch64 := h.ready.aarch64, seeClean := h.ready.seeClean, noTx := h.ready.noTx,
        hacc := h.hacc, tr := h.tr, noResidual := h.noResidual, hnoReset := h.hnoReset,
        hnoIllegal := h.hnoIllegal } }

/-- The grouping is exactly `S3Hyp` (decision 186: no premise added or dropped). -/
theorem l1CycleStartPremises_iff {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg}
    {acc : AccessDescriptor} : L1CycleStartPremises inv s c acc ↔ S3Hyp inv s c acc :=
  ⟨L1CycleStartPremises.toS3Hyp, L1CycleStartPremises.ofS3Hyp⟩

end

end IsaWitness.Std.Release
