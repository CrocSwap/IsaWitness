/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
public import IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.S3ReadCrossSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeSat
import IsaWitness.Std.Arch.Memory.Internal.StorePair
import IsaWitness.Std.Arch.Fetch.FetchWord

import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
public import IsaWitness.Chip.GB10.LaneSplitScope
import all IsaWitness.Chip.GB10.LaneSplitScope
import IsaWitness.Std.Arch.Memory.Internal.LoadRead2
import IsaWitness.Std.Arch.Memory.Internal.StoreProof
import IsaWitness.Std.Cycle.Kit.Receipt.Internal.ReadAbort
import all IsaWitness.Std.Arch.Memory.Defs.StoreProof
public import IsaWitness.Chip.GB10.LaneSplitRead
import all IsaWitness.Chip.GB10.LaneSplitRead
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.UserView.Defs
public import IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Chip.GB10.LaneSplitLow
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdVectorStore.Defs
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Model.Run
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureLane
public import IsaWitness.Chip.GB10.LaneSplitWrite
import all IsaWitness.Chip.GB10.LaneSplitWrite
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.UserView.Decode.Memory.Internal.LoadData
import all IsaWitness.Std.Cycle.Proof.ReadAlignProjection
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import IsaWitness.Std.Arch.Memory.Internal.MemReadCross
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructureN.Defs
public import IsaWitness.Chip.GB10.LaneSplitTrace
import all IsaWitness.Chip.GB10.LaneSplitTrace
import all IsaWitness.Std.Kit.LoadStore.RangeTransfer.Defs
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort
import all IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Chip.GB10.LaneSplitLoop
import all IsaWitness.Chip.GB10.LaneSplitLoop
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Defs.AccDesc
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
public import IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.LoadStore.BigEndian.Defs
public import IsaWitness.Chip.GB10.LaneSplitBaseRead
import all IsaWitness.Chip.GB10.LaneSplitBaseRead
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
public import IsaWitness.Chip.GB10.LaneSplitBaseWrite
import all IsaWitness.Chip.GB10.LaneSplitBaseWrite
public import IsaWitness.Chip.GB10.LaneSplitBaseAbort
import all IsaWitness.Chip.GB10.LaneSplitBaseAbort
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
public import IsaWitness.Chip.GB10.LaneSplitDescriptor
import all IsaWitness.Chip.GB10.LaneSplitDescriptor
import all IsaWitness.Std.Kit.LoadStore.SIMDStructure.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure.Defs
public import IsaWitness.Chip.GB10.LaneSplitReach
import all IsaWitness.Chip.GB10.LaneSplitReach
import all IsaWitness.Chip.GB10.LaneSplitImage
import all IsaWitness.Chip.GB10.LaneSplitRam
import all IsaWitness.Chip.GB10.LaneSplitStart
import all IsaWitness.Chip.GB10.LaneSplitFetch
import all IsaWitness.Std.Cycle.Proof.S3ReadyExec
import all IsaWitness.Std.Cycle.Proof.S3ReachExecInv
import all IsaWitness.Std.Cycle.Proof.S3MemStateFacts
import all IsaWitness.Std.Cycle.Proof.S4Fetch
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Model.BtiStep.Defs
import all IsaWitness.Std.Arch.Exception.Defs.RestoreCompose
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.Transport
open IsaWitness.Std.Forms.SimdStructure
open IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.AddSubShift IsaWitness.Std.Mem
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.SimdReg IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.LaneSplit
open S3StoreOkSat S3ReadTagFreeOkSat S3ReadCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 650000

private abbrev changes : Footprint := [.bInt .SEE, .z 0]
private def entered (x : State) (see : Int) := {x with regs := Register.SEE.set see x.regs}

private theorem control {f x dr} (hr : ReachExec image f x dr word) (va : BitVec 64) :
    cfgAt x va = cfgAt image va := by
  have H := startRW
  obtain ⟨s4, hRF, hFetch, hMid⟩ := hr
  obtain ⟨-, -, -, -, -, -, hCfg4, -⟩ := s4_chain fullInventory image MappedRW.wCfg MappedRW.wAcc
    H.toS3HypBase H.hnoReset s4 dr hRF
  obtain ⟨_, _, hRegsF, hStepF, -⟩ := fetchInstr_ok_facts fullInventory image MappedRW.wCfg MappedRW.wAcc
    H.toS3HypBase H.hnoReset H.noResidual H.hnoIllegal H.syncCfg H.nonSecure s4 dr hRF _ f hFetch
  exact (ArchFacts.cfgAtControlLocal f x va (agree_transCtl_userMid f x word hStepF hMid)).trans
    ((ArchFacts.cfgAtControlLocal s4 f va (by rw [hRegsF]; exact agree_transCtl_fetchRegs s4)).trans (hCfg4 va))

private theorem disj : changes.Pairwise Exception.Disj := by
  simp [changes,List.pairwise_cons,Exception.Disj]
  exact ⟨rfl,rfl⟩

-- CORE: the decoder latch and the first vector write share a disjoint footprint.
private theorem entryInv {f x dr} (hr : ReachExec image f x dr word) (see : Int) :
    ExecInvW changes x (entered x see) := by
  apply execInvW_set changes disj (fun _ => Register.SEE.set see) BtiStep.seeFootprint
    _ _ _ (fun _ => BtiStep.see_frames see) x
  · exact ⟨(reachExec_execInv startRW hr).1, Exception.restore_self _ _⟩
  · simp [BtiStep.seeFootprint,changes]
  · change ∀ l ∈ [Loc.bInt .SEE], l ∈ s3DataLocs
    simp only [List.mem_singleton, forall_eq]
    decide +kernel
  · decide +kernel

public theorem latchSat (see : Int) :
    ∃ s c a f x dr u, S3Hyp fullInventory s c a ∧ ReachExec s f x dr word ∧
      u.regs = Register.SEE.set see x.regs ∧ u.mem = s.mem ∧
      ExecInvW [.bInt .SEE, .z 0] x u ∧ MemPremises u ∧
      (∀ va, cfgAt u va = cfgAt s va) ∧ rd64 1#5 u.regs = 0xff8#64 ∧ (projRegs u).vlow 0 = 1#128 := by
  obtain ⟨f,x,dr,hr,hm,hp⟩ := arrival
  have h := entryInv hr see
  refine ⟨image,MappedRW.wCfg,MappedRW.wAcc,f,x,dr,entered x see,startRW,hr,rfl,hm,h,
    memPremises_of_execInvW (reachExec_execInv startRW hr).2.1 h (memPremises_reachExec startRW hr imageMP),
    fun va => (h.1.1.2.2.2.2.1 va).trans (control hr va),?_⟩
  change (projRegs x).gpr 1 = _ ∧ (projRegs x).vlow 0 = _
  rw [hp]
  decide +kernel

end IsaWitness.Chip.GB10.LaneSplit

