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
open IsaWitness.Std.SimdControlFacts IsaWitness.Std.SimdReg IsaWitness.Std.LdstKit
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store IsaWitness.Std.UserView
open IsaWitness.Chip IsaWitness.Chip.GB10
namespace IsaWitness.Chip.GB10.LaneSplit
open S3StoreOkSat S3ReadTagFreeOkSat S3ReadCrossValueSat
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 600000
set_option exponentiation.threshold 4096

private def Clears (p : Prog) : Prop :=
  ∀ s : State, s.regs = initial.regs →
    ∃ t, p.run s = .ok () t ∧ t.regs = s1.regs ∧ t.mem = s.mem

private theorem clearsControl : ControlClosed Clears where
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

private theorem clearBit (n : Int) (h : ValidImplementedVectorLength n) (b : Bool) :
    updatedZValue 1#2048 0#128 n b = 0#2048 := by
  simp only [ValidImplementedVectorLength, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> cases b <;> decide +kernel

private theorem cleared : updateZ 0 0#2048 initial.regs = s1.regs := by
  rfl

-- CORE: every legal vector length overwrites the only nonzero bit in the seeded register.
private theorem clearRegs (r : Regs) (hs : r = initial.regs) (vl : Int)
    (valid : ValidImplementedVectorLength vl) (z : Bool) :
    updateZ 0 (updatedZValue r._Z[0] 0#128 vl z) r = s1.regs := by
  have old : r._Z[0] = 1#2048 := by rw [hs]; decide +kernel
  rw [old, clearBit vl valid, hs]
  exact cleared

private theorem clearsStore (enabled : Bool) :
    Clears (storeWith 0 (fun _ => 0#128) (fun r => if enabled then SimdLength.lengthAt r else 128)) := by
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
    exact clearRegs s.regs hs vl valid z

private theorem clearsWrite : Clears (writeV 0 (fun _ => 0#128)) :=
  clearsControl.test (lengthSetup clearsControl true (askEnabled clearsControl clearsStore))
    (lengthSetup clearsControl false (askEnabled clearsControl clearsStore))

public theorem writeSat : ∃ (s : State) (acc : AccessDescriptor) (t u : State),
    acc.acctype = .AccessType_ASIMD ∧ (projRegs s).vlow 0 = 1#128 ∧
    Mem_read 0xff8#64 8 acc s = .ok 0#64 t ∧
    (writeV 0 (fun _ => 0#128)).run t = .ok () u ∧
    (projRegs u).vlow 0 = 0#128 ∧ u.mem = s.mem := by
  obtain ⟨t, hr, regs, mem⟩ := initialLow
  obtain ⟨u, hw, ru, mu⟩ := clearsWrite t regs
  refine ⟨initial,simd,t,u,rfl,by decide +kernel,hr,hw,?_,mu.trans mem⟩
  change (u.regs._Z[0]).extractLsb' 0 128 = 0#128
  rw [ru]
  decide +kernel

end IsaWitness.Chip.GB10.LaneSplit

