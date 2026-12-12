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


private noncomputable abbrev onCase := BtiStep.caseOn Ld2Lane.exec Ld2Lane.form.seeIndex [7,4342]

private theorem decoded (real : Type) [SailReal real] {f x dr}
    (hr : ReachExec image f x dr word) (hm : x.mem = image.mem) (hp : projRegs x = projRegs image) :
    ∃ v t, (__DecodeExecute (real := real) .__A64 word : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) t ∧ ReadAbortDone [] v t ∧
      CycleEpilogueReady t ∧ (projRegs t).vlow 0 = 0#128 := by
  have H := startRW
  obtain ⟨s4,hRF,hF,hMid⟩ := hr
  have reach : ReachExec image f x dr word := ⟨s4,hRF,hF,hMid⟩
  have hb : featureAt x.regs .FEAT_BTI = true := by
    unfold featureAt
    rw [(reachExec_execInv H reach).2.2.2]
    decide +kernel
  have hctx : onCase.ctx.Holds x.regs := by
    intro a ha
    simp only [onCase, BtiStep.caseOn, List.mem_singleton] at ha
    subst a
    simp [Atom.holds,hb]
  have hc : onCase ∈ Ld2Lane.spec.cases := by
    change onCase ∈ [BtiStep.caseOff Ld2Lane.exec Ld2Lane.form.seeIndex [7,4342],onCase]
    exact .tail _ (.head _)
  have ready := userReady_of_reachExec H.toS3HypBase reach classLd
  have eq := Ld2Lane.step onCase hc real fields (BitVec.toNat x.regs._PC) x ready hctx
  obtain ⟨hstep, -, -⟩ := reachExec_details_base fullInventory image MappedRW.wCfg MappedRW.wAcc H.toS3HypBase reach
  obtain ⟨v,t,h,rest⟩ := reachedBody (see := Ld2Lane.form.seeIndex) reach hm hp
    (BtiStep.bumpsState [7,4342] (entered x Ld2Lane.form.seeIndex))
    (BtiStep.bumpsState_regs _ _) ((passBumps _ _).trans hm)
  have decodedRun : (__DecodeA64 (real := real) (BitVec.toNat x.regs._PC) word : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) t := by
    apply eq.trans
    rw [onCase,laneSplitCaseOn H reach (by decide +kernel)]
    exact h
  refine ⟨v,t,?_,rest⟩
  rw [decodeExecute_eq word x (halted_of_off hstep.off) ?_,decodedRun]
  intro e u he
  rw [decodedRun] at he
  cases he
  rfl

public theorem decodeSat (real : Type) [SailReal real] :
    ∃ s c a f x dr v t, S3Hyp fullInventory s c a ∧ ReachExec s f x dr word ∧
      (projRegs x).vlow 0 = 1#128 ∧
      (__DecodeExecute (real := real) .__A64 word : SailM Unit) x =
        .error (.User (.Error_ExceptionTaken ())) t ∧ ReadAbortDone [] v t ∧
      CycleEpilogueReady t ∧ (projRegs t).vlow 0 = 0#128 := by
  obtain ⟨f,x,dr,hr,hm,hp⟩ := arrival
  obtain ⟨v,t,h⟩ := decoded real hr hm hp
  exact ⟨image,MappedRW.wCfg,MappedRW.wAcc,f,x,dr,v,t,startRW,hr,by rw [hp]; decide +kernel,h⟩
end IsaWitness.Chip.GB10.LaneSplit

