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

-- CORE: the second address still faults after the first lane write. The entry
-- projection agrees with the state at that read, which already has a zero lane.
private theorem highAfter {u : State} (r : u.regs = s1.regs) (m : u.mem = s1.mem) :
    ∃ t, Mem_read 0x1000#64 8 simd u = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ projRegs t = projRegs u := by
  have im : memOf u = memOf s1 := by unfold memOf; rw [m]
  have sc := inScope_transport nextScope r (by rw [im]) (by rw [m]; exact fun _ h => h)
  have memory := memPremises_regs MappedRW.memPremises firstScope.execEL0 r
  have inv : ExecInvW [] u u := S3StoreCallsSat.inv_of_regs r
  have data := rdData .AccessType_ASIMD false (.inr rfl)
  refine memRead_quantity_fault_taken_with_terminal memory width8 rfl
    (readAlignmentGuard_of_unordered sc data memory plainSimd)
    (by unfold inQuantity16; decide +kernel)
    (translateData_fault_taken_with_terminal sc data.data _ ?_
      (abort_projection_terminal inv.1.1 (acc := simd) rfl _ rfl))
  rw [im, show IsAligned__1 0x1000#64 (8 : Nat) = true by decide +kernel]
  exact nextFault

private abbrev sz : StructureSize := ⟨true,.double⟩

private theorem laneStep {x y : State} (acc : AccessDescriptor) (k : Prog)
    (h : Mem_read 0xff8#64 8 acc x = .ok 0#64 y)
    (p : structureElemPut sz 0 (readV 0 sz.bits x.regs) 0#64 = 0#128) :
    (loadStructureLane sz 0 0 0xff8#64 acc k).run x =
    EStateM.bind (writeV 0 (fun _ => 0#128)).run (fun _ => k.run) y := by
  simp only [loadStructureLane, Prog.run_peek, Prog.run_call, Call.run, Mem.Call.run,
    StructureLaneSize.bytes, Bind.bind, EStateM.bind, h, Prog.thenProg_run, p]
  rfl

private theorem twoLanes (k : Prog) : ∃ t,
    (loadStructureLane sz 0 0 0xff8#64 simd
      (loadStructureLane sz 0 1 0x1000#64 simd k)).run initial =
      .error (.User (.Error_ExceptionTaken ())) t ∧
    CycleEpilogueReady t ∧ (projRegs t).vlow 0 = 0#128 := by
  obtain ⟨u,hr,regs,mem⟩ := initialLow
  obtain ⟨v,hw,rv,mv⟩ := clearsWrite u regs
  obtain ⟨t,err,ep,proj⟩ := highAfter rv (mv.trans mem)
  refine ⟨t,?_,ep,?_⟩
  · have put : (structureElemPut sz 0 (readV 0 sz.bits initial.regs) 0#64 : BitVec 128) = 0#128 := by
      rfl
    rw [laneStep simd _ hr put]
    simp only [EStateM.bind, hw, loadStructureLane, Prog.run_peek, Prog.run_call, Call.run,
      Mem.Call.run, StructureLaneSize.bytes, Bind.bind, err]
  · rw [proj]
    change (v.regs._Z[0]).extractLsb' 0 128 = 0#128
    rw [rv]
    decide +kernel

public theorem twoLaneSat (k : Prog) : ∃ (s : State) (acc : AccessDescriptor) (t : State),
    acc.acctype = .AccessType_ASIMD ∧ (projRegs s).vlow 0 = 1#128 ∧
    (loadStructureLane ⟨true,.double⟩ 0 0 0xff8#64 acc
      (loadStructureLane ⟨true,.double⟩ 0 1 0x1000#64 acc k)).run s =
      .error (.User (.Error_ExceptionTaken ())) t ∧
    CycleEpilogueReady t ∧ (projRegs t).vlow 0 = 0#128 := by
  obtain ⟨t,h⟩ := twoLanes k
  exact ⟨initial,simd,t,rfl,by decide +kernel,h⟩

end IsaWitness.Chip.GB10.LaneSplit

