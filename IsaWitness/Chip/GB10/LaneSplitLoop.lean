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
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.SimdReg IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.LaneSplit
open S3StoreOkSat S3ReadTagFreeOkSat S3ReadCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 450000

private theorem highReceipt {u : State} (r : u.regs = s1.regs) (m : u.mem = s1.mem) :
    ∃ t, Mem_read 0x1000#64 8 simd u = .error (.User (.Error_ExceptionTaken ())) t ∧
      ReadAbortDone [] u t := by
  have im : memOf u = memOf s1 := by unfold memOf; rw [m]
  have sc := inScope_transport nextScope r (by rw [im]) (by rw [m]; exact fun _ h => h)
  have memory := memPremises_regs MappedRW.memPremises firstScope.execEL0 r
  have inv : ExecInvW [] u u := S3StoreCallsSat.inv_of_regs r
  refine memRead_fault_entry witFp (show u.regs.PSTATE.nRW = 0#1 by rw [r]; rfl) inv sc rfl
    width8 (rdData .AccessType_ASIMD false (.inr rfl)) plainSimd
    (by unfold inQuantity16; decide +kernel) memory ?_
  rw [im, show IsAligned__1 0x1000#64 (8 : Nat) = true by decide +kernel]
  exact nextFault

-- CORE: two iterations reach the second read before the exit continuation.
private theorem unroll (acc : AccessDescriptor) (finish : BitVec 64 → Prog) :
    transferLoopProg 2 true (.lane .double ⟨0,by decide⟩) 0 0xff8#64 acc finish =
    loadStructureLane sz 0 0 0xff8#64 acc
      (loadStructureLane sz 0 1 0x1000#64 acc (finish 16#64)) := by rfl

public theorem loopSat (finish : BitVec 64 → Prog) : ∃ (s v t : State) (acc : AccessDescriptor),
    acc.acctype = .AccessType_ASIMD ∧ (projRegs s).vlow 0 = 1#128 ∧
    (transferLoopProg 2 true (.lane .double ⟨0,by decide⟩) 0 0xff8#64 acc finish).run s =
      .error (.User (.Error_ExceptionTaken ())) t ∧
    Mem_read 0x1000#64 8 acc v = .error (.User (.Error_ExceptionTaken ())) t ∧
    ReadAbortDone [] v t ∧ CycleEpilogueReady t ∧ t.regs.PSTATE.EL ≠ 0#2 ∧
    (projRegs t).vlow 0 = 0#128 := by
  obtain ⟨u,hr,regs,mem⟩ := initialLow
  obtain ⟨v,hw,rv,mv⟩ := clearsWrite u regs
  obtain ⟨t,err,receipt⟩ := highReceipt rv (mv.trans mem)
  obtain ⟨z,err2,ep,proj⟩ := highAfter rv (mv.trans mem)
  rw [err] at err2
  cases err2
  refine ⟨initial,v,t,simd,rfl,by decide +kernel,?_,err,receipt,ep,?_,?_⟩
  · rw [unroll]
    have put : structureElemPut sz 0 (readV 0 sz.bits initial.regs) 0#64 = 0#128 := by rfl
    rw [laneStep simd _ hr put]
    simp only [EStateM.bind, hw, loadStructureLane, Prog.run_peek, Prog.run_call, Call.run,
      Mem.Call.run, StructureLaneSize.bytes, err]
  · obtain ⟨el,_,_,_,lev,_,eq,_⟩ := receipt.1
    rw [eq]
    rcases lev with rfl | rfl | rfl <;> decide
  · rw [proj]
    change (v.regs._Z[0]).extractLsb' 0 128 = 0#128
    rw [rv]
    decide +kernel

end IsaWitness.Chip.GB10.LaneSplit

