/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.LaneSplitTdccStart
import all IsaWitness.Chip.GB10.LaneSplitTdccStart
import all IsaWitness.Chip.GB10.LaneSplitReach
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
import all IsaWitness.Chip.GB10.LaneSplitImage
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Chip.GB10.CycleEventsSat
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Chip.GB10.LaneSplitRam
import all IsaWitness.Chip.GB10.LaneSplitBaseRead
import all IsaWitness.Chip.GB10.LaneSplitScope
import all IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import all IsaWitness.Chip.GB10.LaneSplitFetch
import all IsaWitness.Std.Cycle.Proof.S7Complete
import all IsaWitness.Chip.GB10.LaneSplitStart
import all IsaWitness.Std.Release.Premises.FetchProjection
import all IsaWitness.Chip.GB10.LaneSplitLatch
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.S3ReadCrossSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeSat
import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Std.Arch.Memory.Defs.StoreProof
import all IsaWitness.Chip.GB10.LaneSplitRead
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdVectorStore.Defs
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureLane
import all IsaWitness.Chip.GB10.LaneSplitWrite
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Cycle.Proof.ReadAlignProjection
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
import all IsaWitness.Chip.GB10.LaneSplitTrace
import all IsaWitness.Std.Kit.LoadStore.RangeTransfer.Defs
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort
import all IsaWitness.Chip.GB10.LaneSplitLoop
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Defs.AccDesc
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.LoadStore.BigEndian.Defs
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Chip.GB10.LaneSplitBaseWrite
import all IsaWitness.Chip.GB10.LaneSplitBaseAbort
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Chip.GB10.LaneSplitDescriptor
import all IsaWitness.Std.Kit.LoadStore.SIMDStructure.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure.Defs
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Model.BtiStep.Defs
import all IsaWitness.Std.Arch.Exception.Defs.RestoreCompose
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.Transport
import all IsaWitness.Chip.GB10.LaneSplitWritten
import all IsaWitness.Std.Kit.Memory.Defs.AccDescEL0
import all IsaWitness.Chip.GB10.LaneSplitAccess
import all IsaWitness.Chip.GB10.LaneSplitEnteredRead
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Std.Forms.SimdStructure IsaWitness.Std.SimdAccess IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.Release
open IsaWitness.Std.Mem IsaWitness.Std.SimdReg IsaWitness.Std.LdstKit
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.LaneSplit
open S3StoreOkSat S3ReadTagFreeOkSat S3ReadCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 800000

open S3StoreOkSat.MappedRW
private theorem imagePcT : imageT.regs._PC = 0#64 := rfl
private theorem fetch_resultTd :
    okResult (translate wCfg (memOf imageT) fetchAccess imageT.regs._PC) = some (0x20000, none) := LaneSplit.fetch_result

private theorem fetch_viewTd :
    fetchWord? imageT imageT.regs._PC = some word := by
  have h := fetch_resultTd
  rw [imagePcT] at h ⊢
  have hv := fetchWord_readWordLE imageT 0#64 wCfg 0x20000 none scopeT.cfg (by decide) h
    (by intro i hi; match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide)
    (by
      change ∀ i < 4, (image.mem.get? (0x20000 + i)).isSome
      intro i hi
      rw [imageGet]
      match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ => decide +kernel)
  rw [← atZero]
  exact hv


private theorem arrivalTd :
    ∃ f x dr, ReachExec imageT f x dr word ∧ x.mem = image.mem ∧ projRegs x = projRegs imageT := by
  have H := startT
  obtain ⟨req, s0, s1, hd, hp⟩ := noPendingT
  obtain ⟨s2, drawn, s3, s4, hrc, hpre, hfa⟩ :=
    partPrefix_of_btt fullInventory imageT wCfg wAcc H.toS3HypBase H.hnoReset req s0 s1 hd hp
  have hreach : ReachFetch imageT s4 drawn := ⟨req, s0, s1, s2, s3, hd, hp, hrc, hpre, hfa⟩
  obtain ⟨-, hStep4, hPC, -, -, hMem4, hCfg4, hFW, hScopeT, -, -⟩ :=
    s4_chain fullInventory imageT wCfg wAcc H.toS3HypBase H.hnoReset s4 drawn hreach
  have hal : imageT.regs._PC.toNat % 4 = 0 := by rw [imagePcT]; rfl
  have scope0 : FetchScope imageT :=
    ⟨⟨H.ready.el0, H.ready.aarch64, H.hnoIllegal, hal, H.noStep⟩, H.ready.cfg.debugOff.mdscr.1,
      ⟨wAcc, wCfg, H.hacc, scopeT⟩⟩
  have hw4 : fetchWord? s4 s4.regs._PC = some word := by
    rw [hFW, hPC]; exact fetch_viewTd
  obtain ⟨sF, c4, pa, u, hF, hcfg, hok, hregs, hmem, _⟩ := s4_fetchInstr_mapped s4 (hScopeT scope0) _ hw4
  rw [hCfg4, hPC, imagePcT, scopeT.cfg] at hcfg
  cases hcfg
  have hm4 : memOf s4 = memOf imageT := by unfold memOf; rw [hMem4]
  rw [hm4, hPC, fetch_resultTd] at hok
  cases hok
  rw [hPC] at hF
  obtain ⟨_, _, _, hStepF, _⟩ := fetchInstr_ok_facts fullInventory imageT wCfg wAcc H.toS3HypBase
    H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure s4 drawn hreach _ sF hF
  obtain ⟨sX, hmid⟩ := userMid_ok sF .__A64 word hStepF
  have hr : ReachExec imageT sF sX drawn word := ⟨s4, hreach, hF, hmid⟩
  refine ⟨sF, sX, drawn, hr, ?_, projRegs_of_reachExec H.toS3HypBase hr⟩
  rw [userMid_mem_eq sF .__A64 _ hStepF hmid, hmem, hMem4]
  rfl
private theorem controlTd {f x dr} (hr : ReachExec imageT f x dr word) (va : BitVec 64) :
    cfgAt x va = cfgAt imageT va := by
  have H := startT
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hr
  obtain ⟨-, -, -, -, -, -, hCfg4, -⟩ := s4_chain fullInventory imageT MappedRW.wCfg MappedRW.wAcc
    H.toS3HypBase H.hnoReset s4 dr hRF
  obtain ⟨_, _, hRegsF, hStepF, -⟩ := fetchInstr_ok_facts fullInventory imageT MappedRW.wCfg MappedRW.wAcc
    H.toS3HypBase H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure s4 dr hRF _ f hFetch
  exact (ArchFacts.cfgAtControlLocal f x va (agree_transCtl_userMid f x word hStepF hMid)).trans
    ((ArchFacts.cfgAtControlLocal s4 f va (by rw [hRegsF]; exact agree_transCtl_fetchRegs s4)).trans (hCfg4 va))
private theorem entryInvTd {f x dr} (hr : ReachExec imageT f x dr word) (see : Int) :
    ExecInvW changes x (entered x see) := by
  apply execInvW_set changes disj (fun _ => Register.SEE.set see) BtiStep.seeFootprint
    _ _ _ (fun _ => BtiStep.see_frames see) x
  · exact ⟨(reachExec_execInv startT hr).1, Exception.restore_self _ _⟩
  · simp [BtiStep.seeFootprint,changes]
  · change ∀ l ∈ [Loc.bInt .SEE], l ∈ s3DataLocs
    simp only [List.mem_singleton, forall_eq]
    decide +kernel
  · decide +kernel
private theorem writtenInvTd {f x dr} (hr : ReachExec imageT f x dr word) (see : Int) (z : BitVec 2048) :
    ExecInvW changes x (written x see z) := by
  apply execInvW_set changes disj (fun _ => updateZ 0 z) [Loc.z 0] _ _ _
    (fun _ => updateZ_frames _ _) _ (entryInvTd hr see)
  · simp [changes]
  · simp only [List.mem_singleton, forall_eq]
    decide +kernel
  · decide +kernel

end IsaWitness.Chip.GB10.LaneSplit
