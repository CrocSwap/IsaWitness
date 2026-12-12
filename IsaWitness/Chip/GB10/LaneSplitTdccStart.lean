/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.LaneSplitTdccBase
import all IsaWitness.Chip.GB10.LaneSplitTdccBase
public import IsaWitness.Std.Release.Premises.ApiV2357S
import all IsaWitness.Std.Cycle.Proof.S3Word357Defs
import all IsaWitness.Std.Cycle.Proof.S3Word357FetchDefs
import all IsaWitness.Std.Cycle.Proof.S3LandScopeWords
import all IsaWitness.Std.Cycle.Proof.S3PmxevReadScope
import all IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
public import IsaWitness.Chip.GB10.LaneSplitStart
import all IsaWitness.Chip.GB10.LaneSplitStart
public import IsaWitness.Chip.GB10.W11CfgScopeSatT
import all IsaWitness.Chip.GB10.W11CfgScopeSatT
import all IsaWitness.Chip.GB10.W11TdccMapped
import all IsaWitness.Chip.GB10.W11TdccRegs
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScopedImp
import all IsaWitness.Std.Cycle.Proof.S3W11CfgAtoms
public import IsaWitness.Chip.GB10.LaneSplitBody
import all IsaWitness.Chip.GB10.LaneSplitBody
import all IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Cycle.ChainWalk
import all IsaWitness.Std.Cycle.DataMemory
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.LaneSplitImage
import all IsaWitness.Chip.GB10.LaneSplitImage
public import IsaWitness.Std.Cycle.Proof.S3GapCtx
public import IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import IsaWitness.Std.Cycle.Proof.S4Fetch

public import IsaWitness.Chip.GB10.LaneSplitRam
import all IsaWitness.Chip.GB10.LaneSplitRam
import all IsaWitness.Chip.GB10.LaneSplitBaseRead
import all IsaWitness.Chip.GB10.LaneSplitScope
import all IsaWitness.Std.Arch.Memory.Internal.MemReadCross
public import IsaWitness.Chip.GB10.LaneSplitFetch
import all IsaWitness.Chip.GB10.LaneSplitFetch
import all IsaWitness.Std.Cycle.Proof.S7Complete
public import IsaWitness.Chip.GB10.LaneSplitClass
import all IsaWitness.Chip.Readiness
import all IsaWitness.Chip.Discharge
open IsaWitness.Std.Release
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Forms.AddSubShift
namespace IsaWitness.Chip.GB10.LaneSplit
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1800000


private theorem startT : S3Hyp fullInventory imageT wCfg wAcc := by
  have B := W11TdccL2Sat.mapped_baseT
  obtain ⟨m, k, _, emu, el0, a64, see⟩ := W11TdccL2Sat.Mapped.st_cfg (u := false)
  have mi : MatchesChipCensus gb10 imageT.regs := by
    obtain ⟨pe, ⟨a,b,c⟩, ⟨d,e⟩, ⟨f,g,h,i⟩⟩ := m
    exact ⟨pe, ⟨a,b,c⟩, ⟨d,e⟩, ⟨f,g,h,i⟩⟩
  have ki : KernelMaintainedCfg imageT.regs :=
    ⟨by change ∀ a ∈ kernelMaintainedCfgAtoms, a.holds imageT.regs = true; decide +kernel, k.edscrNonDebug, k.mair, k.e0pd1⟩
  exact {
    ready := CycleL2Cfg.gb10_userReadyCycle imageT mi ki emu el0 a64 see, hacc := acc_eq, tr := outcomeT,
    witnessed := startRW.witnessed, classified := startRW.classified,
    noResidual := startRW.noResidual, noLdxpDefect := startRW.noLdxpDefect,
    noStep := B.noStep, hnoReset := B.hnoReset, hnoIllegal := B.hnoIllegal, syncCfg := B.syncCfg,
    intCfg := B.intCfg, ls64Out := B.ls64Out, nonSecure := B.nonSecure, memCfg := imageMPT,
    gcsEnRes0 := B.gcsEnRes0, invCanon := B.invCanon, ls64Dep := B.ls64Dep,
    noImpDefSys := startRW.noImpDefSys, esbCfg := by
      intro alt halt pa a g p hok hesb
      rw [show imageT.mem = image.mem from rfl, fetch_word halt hok] at hesb
      exact absurd hesb (by decide +kernel)
    noMteStoreOnly := B.noMteStoreOnly, pmuUserOff := B.pmuUserOff,
    mte4PAuth2 := B.mte4PAuth2, el3SysTrapRes0 := B.el3SysTrapRes0,
    hdataBacked := ramT }

private theorem noPendingT :
    ∃ req s0 s1, UserView.cycleDraws imageT = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1 := by
  have h : CycleEventsSat.pendCheck imageT = true := by decide +kernel
  unfold CycleEventsSat.pendCheck at h
  split at h
  · rename_i req s0 h0
    split at h
    · rename_i s1 h1
      exact ⟨req, s0, s1, h0, h1⟩
    · cases h
  · cases h


private theorem releaseT : L1CycleStartPremises357S fullInventory imageT wCfg wAcc := by
  apply L1CycleStartPremises357S.ofS3Hyp startT
  intro alt halt pa a g p hok
  rw [show imageT.mem = image.mem from rfl, fetch_word halt hok]
  unfold WordOK357S regFields357S read357S write357S NotImpDefEnc SysImpOut NotPmxevCntrEnc NotPmuTempxtEnc
    NotDbgTempxtEnc NotGicTempxtEnc
  decide +kernel

end IsaWitness.Chip.GB10.LaneSplit
