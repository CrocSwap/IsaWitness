/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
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
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Forms.AddSubShift
namespace IsaWitness.Chip.GB10.LaneSplit
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1800000

set_option maxHeartbeats 1200000 in
private theorem startRW : S3Hyp fullInventory image wCfg wAcc := by
  have B := CycleEventsSat.mapped_base
  obtain ⟨m, k, _, emu, el0, a64, see⟩ := CycleL2Sat.Mapped.st_cfg (u := false)
  have mi : MatchesChipCensus gb10 image.regs := by
    obtain ⟨pe, ⟨a,b,c⟩, ⟨d,e⟩, ⟨f,g,h,i⟩⟩ := m
    exact ⟨pe, ⟨a,b,c⟩, ⟨d,e⟩, ⟨f,g,h,i⟩⟩
  have ki : KernelMaintainedCfg image.regs :=
    ⟨by change ∀ a ∈ kernelMaintainedCfgAtoms, a.holds image.regs = true; decide +kernel, k.edscrNonDebug, k.mair, k.e0pd1⟩
  exact {
    ready := CycleL2Cfg.gb10_userReadyCycle image mi ki emu el0 a64 see, hacc := acc_eq, tr := fetch_outcome,
    witnessed := by
      intro alt halt pa a g p hok f hf
      rw [fetch_word halt hok] at hf
      rw [classLd] at hf
      cases hf
      rfl
    classified := by
      intro alt halt pa a g p hok
      rw [fetch_word halt hok]
      rw [classLd]; exact Option.some_ne_none _
    noResidual := by
      rw [imagePc, imageMem]
      exact List.isEmpty_iff.mp fixture.2.1
    noLdxpDefect := by intro alt halt pa a g p hok; rw [fetch_word halt hok]; decide +kernel
    noStep := B.noStep, hnoReset := B.hnoReset, hnoIllegal := B.hnoIllegal, syncCfg := B.syncCfg,
    intCfg := B.intCfg, ls64Out := B.ls64Out, nonSecure := B.nonSecure, memCfg := imageMP,
    gcsEnRes0 := B.gcsEnRes0, invCanon := B.invCanon, ls64Dep := B.ls64Dep,
    noImpDefSys := by intro alt halt pa a g p hok; rw [fetch_word halt hok]; decide +kernel
    esbCfg := by
      intro alt halt pa a g p hok hesb
      rw [fetch_word halt hok] at hesb
      exact absurd hesb (by decide +kernel)
    noMteStoreOnly := B.noMteStoreOnly, pmuUserOff := B.pmuUserOff,
    mte4PAuth2 := B.mte4PAuth2, el3SysTrapRes0 := B.el3SysTrapRes0,
    hdataBacked := imageRam }

private theorem no_pending :
    ∃ req s0 s1, UserView.cycleDraws image = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1 := by
  have h : CycleEventsSat.pendCheck image = true := by decide +kernel
  unfold CycleEventsSat.pendCheck at h
  split at h
  · rename_i req s0 h0
    split at h
    · rename_i s1 h1
      exact ⟨req, s0, s1, h0, h1⟩
    · cases h
  · cases h


public theorem startSat : ∃ s : State, ∃ c a, S3Hyp fullInventory s c a ∧
    Cycle.classifyForm (Cycle.readWordLE s.mem 0x20000) = some Ld2Lane.form ∧
    rd64 1#5 s.regs = 0xff8#64 ∧ (projRegs s).vlow 0 = 1#128 :=
  ⟨image,wCfg,wAcc,startRW,by rw [atZero,classLd],by decide +kernel,by decide +kernel⟩
end IsaWitness.Chip.GB10.LaneSplit

