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
public import IsaWitness.Chip.GB10.LaneSplitLatch
import all IsaWitness.Chip.GB10.LaneSplitLatch
import all IsaWitness.Std.Kit.Memory.Defs.AccDescEL0
public import IsaWitness.Chip.GB10.LaneSplitAccess
import all IsaWitness.Chip.GB10.LaneSplitAccess
public import IsaWitness.Chip.GB10.LaneSplitEnteredRead
import all IsaWitness.Chip.GB10.LaneSplitEnteredRead
public import IsaWitness.Chip.GB10.LaneSplitWritten
import all IsaWitness.Chip.GB10.LaneSplitWritten
public import IsaWitness.Chip.GB10.LaneSplitEnteredAbort
import all IsaWitness.Chip.GB10.LaneSplitEnteredAbort
public import IsaWitness.Chip.GB10.LaneSplitTransfer
import all IsaWitness.Chip.GB10.LaneSplitTransfer
import all IsaWitness.Chip.GB10.LaneSplitBody
public import IsaWitness.Std.Cycle.Proof.LaneSplitPrefix
public import IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld2Lane
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld2Lane
public import IsaWitness.Chip.GB10.LaneSplitCase
import all IsaWitness.Chip.GB10.LaneSplitCase
import all IsaWitness.Chip.GB10.LaneSplitClass
import all IsaWitness.Std.Cycle.Proof.S3Slice
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Base.Schema.Defs
public import IsaWitness.Chip.GB10.LaneSplitDecode
import all IsaWitness.Chip.GB10.LaneSplitDecode
public import IsaWitness.Std.Release.Premises.EntrySyncProjection
public import IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Proof.EntryCycle357S
import all IsaWitness.Std.Cycle.Proof.TakenRegsFPDefs
open IsaWitness.Std.Forms.SimdStructure
open IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.AddSubShift IsaWitness.Std.Mem
open IsaWitness.Std.SimdReg IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.LaneSplit
open S3StoreOkSat S3ReadTagFreeOkSat S3ReadCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 650000


-- CORE: the decoder returns ExceptionTaken to the real cycle handler, then the synchronous epilogue runs.
private theorem completeCycle (real : Type) [SailReal real] {s f x u t : State}
    {drawn : __InstrEnc × BitVec 32} (off : Debug.Off s)
    (hr : ReachExec s f x drawn word)
    (hd : (__DecodeExecute (real := real) .__A64 word : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) u) (hend : SyncEnd u t) :
    (__TopLevel (real := real) () : SailM Unit) s = .ok () t := by
  obtain ⟨s4,⟨req,s0,s1,s2,s3,hdraws,htpi,hreset,hpre,hfa⟩,hF,hmid⟩ := hr
  apply topLevel_of_body real s off hdraws htpi hreset
  apply userBody_err real hpre _ (execHandler_taken drawn u) hend.1
  simp only [bind, EStateM.bind, hfa, hF]
  simp only [hmid,hd]

private theorem differs {s t : State} (h1 : (projRegs s).vlow 0 = 1#128)
    (h0 : (projRegs t).vlow 0 = 0#128) : ¬ EntryOffsetFP s t := by
  have no : (projRegs t).vlow 0 ≠ (projRegs s).vlow 0 := by rw [h0,h1]; decide
  rintro (⟨k,_,e,_⟩ | ⟨_,_,e,_⟩) <;> exact no (by rw [← e])

public theorem cycleSat (real : Type) [SailReal real] :
    ∃ s c a f x dr v u t, S3Hyp fullInventory s c a ∧ ReachExec s f x dr word ∧
      (__DecodeExecute (real := real) .__A64 word : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) u ∧ ReadAbortDone [] v u ∧
      CycleEpilogueReady u ∧ SyncEnd u t ∧
      (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧ t.regs.PSTATE.EL ≠ 0#2 ∧
      (projRegs s).vlow 0 = 1#128 ∧ (projRegs t).vlow 0 = 0#128 ∧ ¬ EntryOffsetFP s t := by
  obtain ⟨f,x,dr,hr,hm,hp⟩ := arrival
  obtain ⟨v,u,hd,receipt,ep,hz⟩ := decoded real hr hm hp
  obtain ⟨t,hend,_⟩ := receipt.2
  have hel : u.regs.PSTATE.EL ≠ 0#2 := by
    obtain ⟨el,_,_,_,lev,_,eq,_⟩ := receipt.1
    rw [eq]
    rcases lev with rfl | rfl | rfl <;> decide
  have htop := completeCycle real startRW.ready.cfg.debugOff hr hd hend
  have he : t.regs.PSTATE.EL ≠ 0#2 := by rw [hend.2.1.elPreserved]; exact hel
  have h0 : (projRegs t).vlow 0 = 0#128 := by rw [Release.projRegs_of_syncEnd hend ep hel]; exact hz
  have h1 : (projRegs image).vlow 0 = 1#128 := by decide +kernel
  exact ⟨image,MappedRW.wCfg,MappedRW.wAcc,f,x,dr,v,u,t,startRW,hr,hd,receipt,ep,hend,
    htop,he,h1,h0,differs h1 h0⟩
end IsaWitness.Chip.GB10.LaneSplit
