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

private theorem passHost {k : Bool → Prog} (h : Hits (k true)) : Hits (askHost k) := by
  intro s rs ms
  rw [askHost_run, rs, show hostAt beforeX.regs = true by decide +kernel]
  exact h _ ((BtiStep.bumpsState_regs _ s).trans rs) ((passBumps _ s).trans ms)

private theorem passEl2 {k : Bool → Prog} (h : Hits (k true)) : Hits (askEL2 k) := by
  intro s rs ms
  rw [askEL2_run, rs, show el2At beforeX.regs = true by decide +kernel]
  exact h _ ((BtiStep.bumpsState_regs _ s).trans rs) ((passBumps _ s).trans ms)

private theorem passTest {c : Regs → Bool} {p q : Prog}
    (h : Hits (if c beforeX.regs then p else q)) : Hits (testRegs c p q) := by
  intro s rs ms
  unfold testRegs
  rw [Prog.run_test, rs]
  split <;> rename_i he <;> simp only [he, ↓reduceIte] at h <;> exact h s rs ms

-- CORE: on the witness the host FP access check and non-streaming branch both pass.
private theorem passAdv {p : Prog} (h : Hits p) : Hits (checkAdvSimd p) := by
  unfold checkAdvSimd checkFpen
  apply passHost
  simp only [ite_true]
  unfold checkCptr
  apply passEl2
  unfold afterEL2Query
  simp only [ite_true]
  apply passTest
  rw [show el2TrapUsesFpen beforeX.regs = true by decide +kernel, if_pos rfl]
  suffices h1 : Hits (testRegs el2TrapFpenDisabled (fpTrap EL2) (checkEL3 (checkStreaming p))) from
    fun s rs ms => by rw [Prog.run_bump]; exact h1 (bumpState 2416 s) rs ms
  apply passTest
  simp only [show el2TrapFpenDisabled beforeX.regs = false by decide +kernel, Bool.false_eq_true, ↓reduceIte]
  unfold checkEL3
  apply passTest
  simp only [show (hasEL3 beforeX.regs && el3TrapEnabled beforeX.regs) = false by decide +kernel,
    Bool.false_eq_true, ↓reduceIte]
  unfold checkStreaming
  apply passTest
  simpa only [show streaming beforeX.regs = false by decide +kernel, Bool.false_eq_true, ↓reduceIte] using h

private theorem passDraws (sites : List Nat) {p : Prog} (h : Hits p) : Hits (BtiStep.bumps sites p) := by
  intro s rs ms
  rw [BtiStep.run_bumps]
  exact h _ ((BtiStep.bumpsState_regs _ s).trans rs) ((passBumps _ s).trans ms)

@[expose] public def fields : Ld2Lane.Fields := ⟨0#1,2#2,0#1,1#2,1#5,0#5⟩

private theorem bodyHits : Hits (Ld2Lane.program fields) := by
  change Hits (singleStructureNProg 2 true (.lane .double ⟨0,by decide⟩) 1#5 none 0)
  unfold singleStructureNProg structureBaseProg
  apply passAdv
  apply passDraws
  apply hitDescriptor
  intro seed
  apply hitLoop

public theorem bodySat : ∃ s v t : State, (projRegs s).vlow 0 = 1#128 ∧
    rd64 1#5 s.regs = 0xff8#64 ∧ (Ld2Lane.program fields).run s =
      .error (.User (.Error_ExceptionTaken ())) t ∧ ReadAbortDone [] v t ∧
    CycleEpilogueReady t ∧ t.regs.PSTATE.EL ≠ 0#2 ∧ (projRegs t).vlow 0 = 0#128 := by
  obtain ⟨v,t,he,receipt,ep,hz⟩ := bodyHits beforeX rfl rfl
  refine ⟨beforeX,v,t,by decide +kernel,by decide +kernel,he,receipt,ep,?_,hz⟩
  obtain ⟨el,_,_,_,lev,_,eq,_⟩ := receipt.1
  rw [eq]
  rcases lev with rfl | rfl | rfl <;> decide

end IsaWitness.Chip.GB10.LaneSplit

