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
set_option exponentiation.threshold 4096

private def BaseClears (p : Prog) : Prop :=
  ∀ s : State, s.regs = beforeX.regs →
    ∃ t, p.run s = .ok () t ∧ t.regs = afterX.regs ∧ t.mem = s.mem

private theorem baseClearsControl : ControlClosed BaseClears where
  test := by
    intro c p q hp hq s hs
    rw [Prog.run_test]
    split
    · exact hp s hs
    · exact hq s hs
  bump := by
    intro site p hp s hs
    rw [Prog.run_bump]
    exact hp _ hs

private theorem baseCleared : updateZ 0 0#2048 beforeX.regs = afterX.regs := by
  rfl

-- CORE: every legal vector length overwrites the only nonzero bit in the seeded register.
private theorem baseClearRegs (r : Regs) (hs : r = beforeX.regs) (vl : Int)
    (valid : ValidImplementedVectorLength vl) (z : Bool) :
    updateZ 0 (updatedZValue r._Z[0] 0#128 vl z) r = afterX.regs := by
  have old : r._Z[0] = 1#2048 := by rw [hs]; decide +kernel
  rw [old, clearBit vl valid, hs]
  exact baseCleared

private theorem baseClearsStore (enabled : Bool) :
    BaseClears (storeWith 0 (fun _ => 0#128) (fun r => if enabled then SimdLength.lengthAt r else 128)) := by
  intro s hs
  let z := oracleChoiceSource.chooseAt .bool (nextLabel 514 s) s.choiceState
  let vl := if enabled then SimdLength.lengthAt s.regs else 128
  let t := { bumpState 514 s with
    regs := updateZ 0 (updatedZValue s.regs._Z[0] 0#128 vl z) s.regs }
  refine ⟨t, ?_, ?_, rfl⟩
  · simp [storeWith, t, z, vl, Prog.run, Undef.run, undefined_bool_at, PreSail.undefined_bool_at,
      PreSail.chooseAt, get, getThe, MonadStateOf.get, pure] <;> rfl
  · have valid : ValidImplementedVectorLength vl := by
      unfold vl
      split
      · exact SimdLength.roundedLength_valid _ _
      · unfold ValidImplementedVectorLength; decide
    exact baseClearRegs s.regs hs vl valid z

private theorem baseClearsWrite : BaseClears (writeV 0 (fun _ => 0#128)) :=
  baseClearsControl.test (lengthSetup baseClearsControl true (askEnabled baseClearsControl baseClearsStore))
    (lengthSetup baseClearsControl false (askEnabled baseClearsControl baseClearsStore))

public theorem baseWriteSat : ∃ s : State, (projRegs s).vlow 0 = 1#128 ∧ rd64 1#5 s.regs = 0xff8#64 ∧
    ∀ seed, ∃ t u, Mem_read 0xff8#64 8 (accASIMD0 .MemOp_LOAD false true seed s.regs) s = .ok 0#64 t ∧
    (writeV 0 (fun _ => 0#128)).run t = .ok () u ∧
    rd64 1#5 u.regs = 0xff8#64 ∧ (projRegs u).vlow 0 = 0#128 ∧ u.mem = s.mem := by
  refine ⟨beforeX, by decide +kernel, by decide +kernel, ?_⟩
  intro seed
  obtain ⟨t,hr,regs,mem⟩ := baseRead (s := beforeX) rfl rfl seed
  obtain ⟨u,hw,ru,mu⟩ := baseClearsWrite t regs
  refine ⟨t,u,hr,hw,?_,?_,mu.trans mem⟩
  · rw [ru]; decide +kernel
  · change (u.regs._Z[0]).extractLsb' 0 128 = 0#128
    rw [ru]; decide +kernel

end IsaWitness.Chip.GB10.LaneSplit

