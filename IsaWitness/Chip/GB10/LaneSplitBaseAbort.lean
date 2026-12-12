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

-- CORE: the abort receipt and exact post-write projection describe the same deterministic read.
private theorem baseHigh {u : State} (r : u.regs = afterX.regs) (m : u.mem = s1.mem)
    (seed : AccessDescriptor) :
    ∃ t, Mem_read 0x1000#64 8 (desc seed) u = .error (.User (.Error_ExceptionTaken ())) t ∧
      ReadAbortDone [] u t ∧ CycleEpilogueReady t ∧ projRegs t = projRegs u := by
  have im : memOf u = memOf s1 := by unfold memOf; rw [m]
  have sc := inScope_transport (afterScope seed) r (by rw [im]; rfl) (by rw [m]; exact fun _ h => h)
  have ma : MemPremises afterX :=
    ⟨MappedRW.memPremises.lse2,MappedRW.memPremises.noMTE2,by decide +kernel⟩
  have memory := memPremises_regs ma firstScope.execEL0 r
  have inv : ExecInvW [] u u := execInvW_start [] u
    (UserView.Decode.cycleExecReady_sameRegs r afterW.1)
    (r ▸ afterW.2.1) (r ▸ afterW.2.2.1) (r ▸ afterW.2.2.2.1)
  have data := descData seed
  have faults : ∀ a ∈ (translate c1 (memOf u)
      (accessOf (desc seed) (IsAligned__1 0x1000#64 (8 : Nat))) 0x1000#64).alts,
      ∃ k l, a.outcome = .fault k l := by
    rw [im, show IsAligned__1 0x1000#64 (8 : Nat) = true by decide +kernel,
      show accessOf (desc seed) true = accessOf simd true from rfl]
    exact nextFault
  have q : inQuantity16 0x1000#64 8 := by unfold inQuantity16; decide +kernel
  obtain ⟨t,err,receipt⟩ := memRead_fault_entry witFp sc.aarch64 inv sc rfl width8 data
    (descPlain seed) q memory faults
  obtain ⟨z,err2,ep,proj⟩ := memRead_quantity_fault_taken_with_terminal memory width8 rfl
    (readAlignmentGuard_of_unordered sc data memory (descPlain seed)) q
    (translateData_fault_taken_with_terminal sc data.data _ faults
      (abort_projection_terminal inv.1.1 (acc := desc seed) rfl _ rfl))
  rw [err] at err2
  cases err2
  exact ⟨t, err, receipt, ep, proj⟩

public theorem baseAbortSat : ∃ s : State, rd64 1#5 s.regs = 0xff8#64 ∧
    (projRegs s).vlow 0 = 1#128 ∧ ∀ seed, ∃ u v t,
    Mem_read 0xff8#64 8 (accASIMD0 .MemOp_LOAD false true seed s.regs) s = .ok 0#64 u ∧
    (writeV 0 (fun _ => 0#128)).run u = .ok () v ∧
    Mem_read 0x1000#64 8 (accASIMD0 .MemOp_LOAD false true seed s.regs) v =
      .error (.User (.Error_ExceptionTaken ())) t ∧
    ReadAbortDone [] v t ∧ CycleEpilogueReady t ∧ (projRegs t).vlow 0 = 0#128 := by
  refine ⟨beforeX,by decide +kernel,by decide +kernel,?_⟩
  intro seed
  obtain ⟨u,hr,regs,mem⟩ := baseRead (s := beforeX) rfl rfl seed
  obtain ⟨v,hw,rv,mv⟩ := baseClearsWrite u regs
  obtain ⟨t,err,receipt,ep,proj⟩ := baseHigh rv (mv.trans mem) seed
  refine ⟨u,v,t,hr,hw,err,receipt,ep,?_⟩
  rw [proj]
  change (v.regs._Z[0]).extractLsb' 0 128 = 0#128
  rw [rv]; decide +kernel

end IsaWitness.Chip.GB10.LaneSplit

