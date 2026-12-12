/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.LaneSplitTdccCycle
import all IsaWitness.Chip.GB10.LaneSplitTdccCycle
import all IsaWitness.Chip.GB10.LaneSplitTdccBase
public import IsaWitness.Std.Release.Premises.SvcDecoded
import all IsaWitness.Std.Release.Boundary.Defs
import all IsaWitness.Chip.GB10.LaneSplitTdccLowA
import all IsaWitness.Chip.GB10.LaneSplitTdccLowB
import all IsaWitness.Chip.GB10.LaneSplitTdccHighA
import all IsaWitness.Chip.GB10.LaneSplitTdccHighB
import all IsaWitness.Chip.GB10.LaneSplitTdccCode
public import IsaWitness.Chip.GB10.LaneSplitCycleTrace
public import IsaWitness.Std.Release.Premises.ApiV2357S
public import IsaWitness.Chip.GB10.LaneSplitTdccDecode
import all IsaWitness.Chip.GB10.LaneSplitTdccDecode
import all IsaWitness.Chip.GB10.LaneSplitCycleTrace
import all IsaWitness.Chip.GB10.LaneSplitHighEvents
import all IsaWitness.Chip.GB10.LaneSplitLowEvents
import all IsaWitness.Std.Cycle.Proof.TypedBytesBindV3
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Chip.GB10.LaneSplitDecodeEvents
import all IsaWitness.Std.Cycle.Proof.S3ReadCrossValue
import all IsaWitness.Chip.GB10.S3ReadTagFreeOkSat
import all IsaWitness.Chip.GB10.S3StoreOkSat
import all IsaWitness.Chip.GB10.S3StoreCallsSat
import all IsaWitness.Chip.GB10.S3ReadCrossSat
import all IsaWitness.Chip.GB10.S3OorWitness
import all IsaWitness.Chip.GB10.CycleL2Sat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ReadSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFreeSat
import all IsaWitness.Chip.GB10.S3ReadCrossValueSat
import all IsaWitness.Std.Cycle.Proof.S3ReadTagFree
import all IsaWitness.Chip.GB10.LaneSplitScope
import all IsaWitness.Std.Arch.Memory.Defs.StoreProof
import all IsaWitness.Chip.GB10.LaneSplitRead
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Kit.Translate.Internal.Equiv
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Chip.GB10.LaneSplitLow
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
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Chip.GB10.LaneSplitLoop
import all IsaWitness.Std.Kit.Memory.Defs.AccDescASIMD
import all IsaWitness.Std.Kit.Memory.Defs.AccDesc
import all IsaWitness.Std.Kit.AddSubShift.Core.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDStructureAccess.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Arch.Memory.Defs.MemPlanStmt
import all IsaWitness.Chip.GB10.LaneSplitBase
import all IsaWitness.Std.Kit.LoadStore.BigEndian
import all IsaWitness.Std.Kit.LoadStore.BigEndian.Defs
import all IsaWitness.Chip.GB10.LaneSplitBaseRead
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome
import all IsaWitness.Chip.GB10.LaneSplitBaseWrite
import all IsaWitness.Chip.GB10.LaneSplitBaseAbort
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Defs
import all IsaWitness.Chip.GB10.LaneSplitDescriptor
import all IsaWitness.Std.Kit.LoadStore.SIMDStructure.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDSingleStructure.Defs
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
import all IsaWitness.Chip.GB10.LaneSplitLatch
import all IsaWitness.Std.Kit.Memory.Defs.AccDescEL0
import all IsaWitness.Chip.GB10.LaneSplitAccess
import all IsaWitness.Chip.GB10.LaneSplitEnteredRead
import all IsaWitness.Chip.GB10.LaneSplitWritten
import all IsaWitness.Chip.GB10.LaneSplitEnteredAbort
import all IsaWitness.Chip.GB10.LaneSplitTransfer
import all IsaWitness.Chip.GB10.LaneSplitBody
import all IsaWitness.Std.Forms.SimdStructure.SingleStructureRest.Ld2Lane
import all IsaWitness.Chip.GB10.LaneSplitCase
import all IsaWitness.Chip.GB10.LaneSplitClass
import all IsaWitness.Std.Cycle.Proof.S3Slice
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Chip.GB10.LaneSplitDecode
import all IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Proof.EntryCycle357S
import all IsaWitness.Std.Cycle.Proof.TakenRegsFPDefs
import all IsaWitness.Chip.GB10.LaneSplitCycle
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

open IsaWitness.Std.Leak IsaWitness.Std.Leak.TypedMem
private theorem splitBytes (i : Nat) (hi : i < 8) :
    el0ReadByte? image (BitVec.ofNat 64 (0xff8 + i)) = some 0#8 ∧
    el0ReadByte? image (BitVec.ofNat 64 (0x1000 + i)) = none := by
  by_cases h : i < 4
  · exact ⟨low0 i h, high0 i h⟩
  · have bound : i - 4 < 4 := by omega
    rw [show 0xff8 + i = 0xffc + (i - 4) by omega,
      show 0x1000 + i = 0x1004 + (i - 4) by omega]
    exact ⟨low4 _ bound, high4 _ bound⟩

private theorem readTd (va : BitVec 64) : el0ReadByte? imageT va = el0ReadByte? image va := by
  unfold el0ReadByte?
  rw [controlT]
  rfl

/-- The projected code and split data view belong to the very state that takes the abort. -/
public theorem scopedCycleViewSat (real : Type) [SailReal real] :
    ∃ s c a t, L1CycleStartPremises357S fullInventory s c a ∧ CfgScope s ∧
      (∃ f x dr, ReachExec s f x dr word) ∧ (projRegs s).gpr 1 = 0xff8#64 ∧
      (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧ t.regs.PSTATE.EL ≠ 0#2 ∧
      ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧
      (projRegs s).vlow 0 = 1#128 ∧ (projRegs t).vlow 0 = 0#128 ∧ ¬ EntryOffsetFP s t ∧
      (projRegs s).pc = 0#64 ∧ (projRegs s).gpr 8 = 0#64 ∧ Boundary.cycleSvcWord s = none ∧
      (∀ i : Fin 4, (proj s).mem (BitVec.ofNat 64 i.val) = some (word.extractLsb' (8 * i.val) 8)) ∧
      (∀ i < 8, el0ReadByte? s (BitVec.ofNat 64 (0xff8 + i)) = some 0#8 ∧
        el0ReadByte? s (BitVec.ofNat 64 (0x1000 + i)) = none) ∧
      EventsPrefix s t ∧ ∀ b, b ∈ runBytesV3 s t ↔ VaRange false 0xff8#64 8 b := by
  obtain ⟨f,x,dr,hr,hm,hp⟩ := arrivalTd
  obtain ⟨v,u,hd,receipt,ep,hz,_⟩ := decodedEventsTd real hr hm hp
  obtain ⟨t,hend,_⟩ := receipt.2
  have hel : u.regs.PSTATE.EL ≠ 0#2 := by
    obtain ⟨el,_,_,_,lev,_,eq,_⟩ := receipt.1
    rw [eq]
    rcases lev with rfl | rfl | rfl <;> decide
  have htop := completeCycle real startT.ready.cfg.debugOff hr hd hend
  have he : t.regs.PSTATE.EL ≠ 0#2 := by rw [hend.2.1.elPreserved]; exact hel
  have h0 : (projRegs t).vlow 0 = 0#128 := by rw [Release.projRegs_of_syncEnd hend ep hel]; exact hz
  have h1 : (projRegs imageT).vlow 0 = 1#128 := by decide +kernel
  obtain ⟨ec,trace⟩ := splitCycleEventsTd real hr hm hp hd hend
  have no : Boundary.cycleSvcWord imageT = none := by
    apply Classical.byContradiction
    intro h
    have svc := svcWord_of_reachExec startT.ready.aarch64 startT.hnoReset h hr
    exact (by decide +kernel : ¬ IsaWitness.Std.Exception.SvcDecode.IsSvcWord word = true) svc
  refine ⟨imageT,MappedRW.wCfg,MappedRW.wAcc,t,releaseT,cfgT,⟨f,x,dr,hr⟩,by decide +kernel,htop,he,ec,h1,h0,differs h1 h0,
    rfl,by decide +kernel,no,fun i => (readTd _).trans (codeByte i.val i.isLt),?_,trace⟩
  intro i hi
  rw [readTd, readTd]
  exact splitBytes i hi


end IsaWitness.Chip.GB10.LaneSplit
