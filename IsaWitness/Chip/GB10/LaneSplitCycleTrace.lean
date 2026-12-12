/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.LaneSplitHighEvents
import all IsaWitness.Chip.GB10.LaneSplitLowEvents
import all IsaWitness.Std.Cycle.Proof.TypedBytesBindV3
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Chip.GB10.LaneSplitDecodeEvents
public import IsaWitness.Std.Release.Premises.SvcSyncEndEsr
public import IsaWitness.Std.Cycle.Proof.InstructionFetchV3
public import IsaWitness.Std.Cycle.Proof.EntryNoDataV3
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
public import IsaWitness.Chip.GB10.LaneSplitDecode
import all IsaWitness.Chip.GB10.LaneSplitDecode
public import IsaWitness.Std.Release.Premises.EntrySyncProjection
public import IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Proof.EntryCycle357S
import all IsaWitness.Std.Cycle.Proof.TakenRegsFPDefs
public import IsaWitness.Chip.GB10.LaneSplitCycle
import all IsaWitness.Chip.GB10.LaneSplitCycle
open IsaWitness.Std.Forms.SimdStructure
open IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.AddSubShift IsaWitness.Std.Mem
open IsaWitness.Std.SimdReg IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3ReadTagFreeOkSat IsaWitness.Chip.GB10.S3ReadCrossValueSat
namespace IsaWitness.Chip.GB10.LaneSplit
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 650000

open IsaWitness.Std.Leak IsaWitness.Std.Leak.TypedMem

private theorem splitCycleEvents (real : Type) [SailReal real] {f x dr u t}
    (hr : ReachExec image f x dr word) (hm : x.mem = image.mem) (hp : projRegs x = projRegs image)
    (hd : (__DecodeExecute (real := real) .__A64 word : SailM Unit) x =
      .error (.User (.Error_ExceptionTaken ())) u) (hend : SyncEnd u t) :
    ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧ EventsPrefix image t ∧ ∀ b, b ∈ runBytesV3 image t ↔ VaRange false 0xff8#64 8 b := by
  obtain ⟨_,z,err,_,ep,_,ec,px,bx⟩ := decodedEvents real hr hm hp
  have same := (EStateM.Result.error.inj (err.symm.trans hd)).2
  subst z
  refine ⟨?_,?_⟩
  · rw [Release.syncEnd_keeps_entryEsr hend ep]; exact ec
  have host : c1.regime = .Regime_EL20 := by
    suffices ∀ r : Regime, (match r with | .Regime_EL20 => true | _ => false) = true →
        r = .Regime_EL20 from this c1.regime (by decide +kernel)
    intro r
    cases r <;> simp
  have reg := (Translate.Proof.cfgAt_facts inScopeRW.cfg).choose_spec.regime.trans (congrArg some host)
  obtain ⟨s4,pre,fetch,mid⟩ := hr
  have H := startRW.toS3HypBase
  obtain ⟨p,n,d,step⟩ := instructionFetch_noDataV3 H reg pre fetch
  obtain ⟨p0,_,d0⟩ := noDataV3_trans (noDataV3_trans (reachFetch_noDataV3 H pre) ⟨p,n,d⟩)
    (userMid_noDataV3 step mid)
  obtain ⟨p1,_,d1⟩ := syncEnd_noDataV3 hend ep
  have before : runBytesV3 image x = [] := by rw [runBytesV3,d0]; rfl
  have after : runBytesV3 u t = [] := by rw [runBytesV3,d1]; rfl
  refine ⟨(p0.trans px).trans p1,fun b => ?_⟩
  rw [runBytesV3_append (p0.trans px) p1,after,List.append_nil,
    runBytesV3_append p0 px,before,List.nil_append]
  exact bx b

/-- A single completed TopLevel run witnesses both the partial vector
update and the exact low read footprint of the synchronous data abort. -/
public theorem cycleTraceSat (real : Type) [SailReal real] :
    ∃ s c a t, S3Hyp fullInventory s c a ∧
      (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧ t.regs.PSTATE.EL ≠ 0#2 ∧
      ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
      (projRegs s).vlow 0 = 1#128 ∧ (projRegs t).vlow 0 = 0#128 ∧ ¬ EntryOffsetFP s t ∧
      EventsPrefix s t ∧ ∀ b, b ∈ runBytesV3 s t ↔ VaRange false 0xff8#64 8 b := by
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
  obtain ⟨ec,trace⟩ := splitCycleEvents real hr hm hp hd hend
  exact ⟨image,MappedRW.wCfg,MappedRW.wAcc,t,startRW,htop,he,ec,h1,h0,differs h1 h0,trace⟩

end IsaWitness.Chip.GB10.LaneSplit
