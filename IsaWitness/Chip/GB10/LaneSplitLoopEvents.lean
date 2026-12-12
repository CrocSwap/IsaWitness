/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.LaneSplitHighEvents
import all IsaWitness.Chip.GB10.LaneSplitLowEvents
import all IsaWitness.Std.Cycle.Proof.TypedBytesBindV3
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.Leak.OrderedCutV3Defs
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Mem
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CallEventsV1Lift
import all IsaWitness.Chip.GB10.LaneSplitWriteEvents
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
open IsaWitness.Std.Forms.SimdStructure
open IsaWitness.Std.SimdAccess
open IsaWitness.Std.Forms.AddSubShift IsaWitness.Std.Mem
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.SimdReg IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Chip.GB10.S3StoreOkSat IsaWitness.Chip.GB10.S3ReadTagFreeOkSat IsaWitness.Chip.GB10.S3ReadCrossValueSat
namespace IsaWitness.Chip.GB10.LaneSplit
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 650000

open IsaWitness.Std.Leak
private def EventHit (x : State) (see : Int) (p : Prog) : Prop :=
  ∀ s : State, s.regs = (entered x see).regs → s.mem = image.mem → s.tags = x.tags → s.events = x.events →
    ∃ v t, p.run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      ReadAbortDone [] v t ∧ CycleEpilogueReady t ∧ (projRegs t).vlow 0 = 0#128 ∧ ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x24 ∧ EventsPrefix x t ∧ ∀ b, b ∈ runBytesV3 x t ↔ VaRange false 0xff8#64 8 b

private theorem putZero {s : State} (h : (projRegs s).vlow 0 = 1#128) :
    structureElemPut sz 0 (readV 0 sz.bits s.regs) 0#64 = 0#128 := by
  have e : readV 0 sz.bits s.regs = 1#128 := h
  rw [e]
  rfl

private theorem sameLow {s x : State} (see : Int) (rs : s.regs = (entered x see).regs) :
    (projRegs s).vlow 0 = (projRegs x).vlow 0 := by
  have e := congrArg (fun r : Regs => r._Z) rs
  change (s.regs._Z[0]).extractLsb' 0 128 = _
  rw [e]; rfl

private theorem eventLoop {f x dr} (reach : ReachExec image f x dr word) (hm : x.mem = image.mem)
    (hp : projRegs x = projRegs image) (see : Int) (seed : AccessDescriptor) (finish : BitVec 64 → Prog) :
    EventHit x see (transferLoopProg 2 true (.lane .double ⟨0, by decide⟩) 0 0xff8#64 (ad x see seed) finish) := by
  intro s rs ms ts es
  obtain ⟨u,hr,regs,mem⟩ := actualRead reach see hm rs ms seed
  obtain ⟨v,hw,ev,mv,bits,rv,h0⟩ := writesLogWrite u
  have r : v.regs = (written x see bits).regs := by rw [rv,regs]; rfl
  obtain ⟨t,err,receipt,ep,proj⟩ := actualHigh reach see hm bits r (mv.trans mem) seed
  obtain ⟨z,bad,ph,th,ec⟩ := actualHighEC reach see hm bits r (mv.trans mem) seed
  cases err.symm.trans bad
  have lo := lowBytes reach see hm rs ms ts seed hr
  refine ⟨v,t,?_,receipt,ep,(congrArg (fun p : UserRegs => p.vlow 0) proj).trans (lowZero rv h0),ec,joinBytes es lo ev ph th⟩
  have hval : (projRegs s).vlow 0 = 1#128 := by
    rw [sameLow see rs,hp]; decide +kernel
  rw [unroll,laneStep (ad x see seed) _ hr (putZero hval)]
  simp only [EStateM.bind, hw, loadStructureLane, Prog.run_peek, Prog.run_call, IsaWitness.Std.Call.run,
    Mem.Call.run, StructureLaneSize.bytes, err]

private theorem eventDescriptor {x : State} (see : Int) (hp : projRegs x = projRegs image) (k : AccessDescriptor → BitVec 64 → Prog)
    (hk : ∀ seed, EventHit x see (k (ad x see seed) 0xff8#64)) :
    EventHit x see (accASIMDProg .MemOp_LOAD false true fun a => baseProg 1#5 (k a)) := by
  intro s rs ms ts es
  unfold accASIMDProg
  obtain ⟨seed,hseed⟩ := adDraw_pure (nextLabel 769 s) (bumpState 769 s)
  have dr : (Undef.model .AccessDescriptor).run (nextLabel 769 s) (bumpState 769 s) =
      .ok seed (bumpState 769 s) := hseed
  have base : rd64 1#5 (entered x see).regs = 0xff8#64 := by
    change (projRegs x).gpr 1 = _
    rw [hp]; decide +kernel
  simp only [Prog.run_choose, dr, Prog.run_skip, Prog.run_peek, skipState_regs, baseProg,
    show ¬ (1#5).toNat = 31 by decide, ite_false, show (bumpState 769 s).regs = s.regs from rfl, rs, base]
  exact hk seed (skipState (accVectorSites (entered x see).regs) (bumpState 769 s))
    ((skipState_regs _ (bumpState 769 s)).trans rs) ((passSkip _ (bumpState 769 s)).trans ms)
    ((logs0 _ (bumpState 769 s)).1.trans ts) ((logs0 _ (bumpState 769 s)).2.trans es)

end IsaWitness.Chip.GB10.LaneSplit
