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

private def Hits (p : Prog) : Prop :=
  ∀ s : State, s.regs = beforeX.regs → s.mem = s1.mem →
    ∃ v t, p.run s = .error (.User (.Error_ExceptionTaken ())) t ∧
      ReadAbortDone [] v t ∧ CycleEpilogueReady t ∧ (projRegs t).vlow 0 = 0#128

private theorem hitLoop (seed : AccessDescriptor) (finish : BitVec 64 → Prog) :
    Hits (transferLoopProg 2 true (.lane .double ⟨0, by decide⟩) 0 0xff8#64 (desc seed) finish) := by
  intro s rs ms
  obtain ⟨u,hr,regs,mem⟩ := baseRead rs ms seed
  obtain ⟨v,hw,rv,mv⟩ := baseClearsWrite u regs
  obtain ⟨t,err,receipt,ep,proj⟩ := baseHigh rv (mv.trans mem) seed
  refine ⟨v,t,?_,receipt,ep,?_⟩
  · rw [unroll]
    have put : structureElemPut sz 0 (readV 0 sz.bits s.regs) 0#64 = 0#128 := by rw [rs]; rfl
    rw [laneStep (desc seed) _ hr put]
    simp only [EStateM.bind, hw, loadStructureLane, Prog.run_peek, Prog.run_call, IsaWitness.Std.Call.run,
      Mem.Call.run, StructureLaneSize.bytes, err]
  · rw [proj]
    change (v.regs._Z[0]).extractLsb' 0 128 = 0#128
    rw [rv]; decide +kernel

private theorem passBumps (sites : List Nat) (s : State) : (BtiStep.bumpsState sites s).mem = s.mem := by
  induction sites generalizing s with
  | nil => rfl
  | cons i _ ih => exact ih (bumpState i s)

private theorem passSkip (sites : List Nat) (s : State) : (skipState sites s).mem = s.mem := by
  induction sites generalizing s with
  | nil => rfl
  | cons i _ ih => exact ih (bumpState i s)

-- CORE: descriptor construction only consumes draws and reads the unmodified register file.
private theorem hitDescriptor (k : AccessDescriptor → BitVec 64 → Prog)
    (hk : ∀ seed, Hits (k (desc seed) 0xff8#64)) :
    Hits (accASIMDProg .MemOp_LOAD false true fun a => baseProg 1#5 (k a)) := by
  intro s rs ms
  unfold accASIMDProg
  obtain ⟨seed,hseed⟩ := adDraw_pure (nextLabel 769 s) (bumpState 769 s)
  have dr : (Undef.model .AccessDescriptor).run (nextLabel 769 s) (bumpState 769 s) =
      .ok seed (bumpState 769 s) := hseed
  have base : rd64 1#5 beforeX.regs = 0xff8#64 := by decide +kernel
  simp only [Prog.run_choose, dr, Prog.run_skip, Prog.run_peek, skipState_regs, baseProg,
    show ¬ (1#5).toNat = 31 by decide, if_false, show (bumpState 769 s).regs = s.regs from rfl, rs, base]
  exact hk seed (skipState (accVectorSites beforeX.regs) (bumpState 769 s))
    ((skipState_regs _ (bumpState 769 s)).trans rs) ((passSkip _ (bumpState 769 s)).trans ms)

public theorem descriptorSat (finish : BitVec 64 → Prog) : ∃ s v t : State,
    (projRegs s).vlow 0 = 1#128 ∧
    (accASIMDProg .MemOp_LOAD false true fun a => baseProg 1#5 fun b =>
      transferLoopProg 2 true (.lane .double ⟨0,by decide⟩) 0 b a finish).run s =
      .error (.User (.Error_ExceptionTaken ())) t ∧ ReadAbortDone [] v t ∧
    CycleEpilogueReady t ∧ (projRegs t).vlow 0 = 0#128 := by
  obtain ⟨v,t,h⟩ := hitDescriptor (fun a b =>
    transferLoopProg 2 true (.lane .double ⟨0,by decide⟩) 0 b a finish)
    (fun seed => hitLoop seed finish) beforeX rfl rfl
  exact ⟨beforeX,v,t,by decide +kernel,h⟩

end IsaWitness.Chip.GB10.LaneSplit

