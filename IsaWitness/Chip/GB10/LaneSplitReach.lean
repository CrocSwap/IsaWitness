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
public import IsaWitness.Chip.GB10.LaneSplitStart
import all IsaWitness.Chip.GB10.LaneSplitStart
import all IsaWitness.Std.Release.Premises.FetchProjection
open IsaWitness.Std.Release
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip.GB10.S3StoreOkSat.MappedRW
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.Forms.AddSubShift
namespace IsaWitness.Chip.GB10.LaneSplit
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 1800000

private theorem fetch_result :
    okResult (translate wCfg (memOf image) fetchAccess image.regs._PC) = some (0x20000, none) := by
  obtain ⟨ats, ng, gp, heq⟩ := fetch_ok
  obtain ⟨a', st', -, ha', -, hfa', -, -⟩ := ifetchAcc_run startRW.hacc
  rw [ha'] at hfa'
  rw [imagePc, ← hfa']
  unfold okResult
  rw [heq]

private theorem fetch_view :
    fetchWord? image image.regs._PC = some word := by
  have h := fetch_result
  rw [imagePc] at h ⊢
  have hv := fetchWord_readWordLE image 0#64 wCfg 0x20000 none inScopeRW.cfg (by decide) h
    (by intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide)
    (by
      change ∀ i < 4, (image.mem.get? (0x20000 + i)).isSome
      intro i hi
      rw [imageGet]
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide +kernel)
  rw [← atZero]
  exact hv


private theorem arrival :
    ∃ f x dr, ReachExec image f x dr word ∧ x.mem = image.mem ∧ projRegs x = projRegs image := by
  have H := startRW
  obtain ⟨req, s0, s1, hd, hp⟩ := no_pending
  obtain ⟨s2, drawn, s3, s4, hrc, hpre, hfa⟩ :=
    partPrefix_of_btt fullInventory image wCfg wAcc H.toS3HypBase H.hnoReset req s0 s1 hd hp
  have hreach : ReachFetch image s4 drawn := ⟨req, s0, s1, s2, s3, hd, hp, hrc, hpre, hfa⟩
  obtain ⟨-, hStep4, hPC, -, -, hMem4, hCfg4, hFW, hScopeT, -, -⟩ :=
    s4_chain fullInventory image wCfg wAcc H.toS3HypBase H.hnoReset s4 drawn hreach
  have hal : image.regs._PC.toNat % 4 = 0 := by rw [imagePc]; rfl
  have scope0 : FetchScope image :=
    ⟨⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.noStep⟩, H.ready.cfg.debugOff.mdscr.1,
      ⟨wAcc, wCfg, H.hacc, inScopeRW⟩⟩
  have hw4 : fetchWord? s4 s4.regs._PC = some word := by
    rw [hFW, hPC]; exact fetch_view
  obtain ⟨sF, c4, pa, u, hF, hcfg, hok, hregs, hmem, _⟩ := s4_fetchInstr_mapped s4 (hScopeT scope0) _ hw4
  rw [hCfg4, hPC, imagePc, inScopeRW.cfg] at hcfg
  cases hcfg
  have hm4 : memOf s4 = memOf image := by unfold memOf; rw [hMem4]
  rw [hm4, hPC, fetch_result] at hok
  cases hok
  rw [hPC] at hF
  obtain ⟨_, _, _, hStepF, _⟩ := fetchInstr_ok_facts fullInventory image wCfg wAcc H.toS3HypBase
    H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure s4 drawn hreach _ sF hF
  obtain ⟨sX, hmid⟩ := userMid_ok sF .__A64 word hStepF
  have hr : ReachExec image sF sX drawn word := ⟨s4, hreach, hF, hmid⟩
  refine ⟨sF, sX, drawn, hr, ?_, projRegs_of_reachExec H.toS3HypBase hr⟩
  rw [userMid_mem_eq sF .__A64 _ hStepF hmid, hmem, hMem4]
  rfl

public theorem reachSat :
    ∃ s c a f x dr, S3Hyp fullInventory s c a ∧ ReachExec s f x dr word ∧
      x.mem = s.mem ∧ (projRegs x).gpr 1 = 0xff8#64 ∧ (projRegs x).vlow 0 = 1#128 := by
  obtain ⟨f,x,dr,hr,hm,hp⟩ := arrival
  refine ⟨image,wCfg,wAcc,f,x,dr,startRW,hr,hm,?_⟩
  rw [hp]
  decide +kernel
end IsaWitness.Chip.GB10.LaneSplit

