/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.L1ContextWitnesses
public import IsaWitness.Chip.GB10.CycleWitness
public import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
public import Sail.AbstractRealRat

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Chip.GB10

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

private noncomputable def svcLeavesUserEL : Bool :=
  match (__DecodeExecute (real := Rat) .__A64 0xd4000001#32 : SailM Unit) (vheWitness (-1)) with
  | .error (.User (.Error_ExceptionTaken _)) t => t.regs.PSTATE.EL != 0#2
  | _ => false

/-- The A64 SVC word takes an exception from the inhabited cycle state and changes the exception level. -/
theorem gb10_svc_exception_taken :
    ∃ t, (__DecodeExecute (real := Rat) .__A64 0xd4000001#32 : SailM Unit) (vheWitness (-1)) =
      .error (.User (.Error_ExceptionTaken ())) t ∧ t.regs.PSTATE.EL ≠ 0#2 := by
  have observed : svcLeavesUserEL = true := by decide +kernel
  unfold svcLeavesUserEL at observed
  split at observed
  · rename_i payload t eq
    cases payload
    exact ⟨t, eq, by simpa using observed⟩
  · contradiction

/-- An invariant implying the user context cannot also hold after every result of this SVC. -/
theorem gb10_svc_no_user_frame {I : State → Prop} (user : ∀ s, I s → Debug.UserCtx s)
    (initial : I (vheWitness (-1))) :
    ¬ Pres I (__DecodeExecute (real := Rat) .__A64 0xd4000001#32 : SailM Unit) := by
  intro preserved
  obtain ⟨t, outcome, elevated⟩ := gb10_svc_exception_taken
  exact elevated (user t (pres_err preserved initial outcome)).el0

/-- The GB10 register-branch witness has an unaligned target in X0. -/
noncomputable def gb10BrWitness : State :=
  let s := vheWitness (-1)
  {s with regs := {s.regs with gpr := s.regs.gpr.setIfInBounds 0 1#64}}

private noncomputable def brLeavesFetchAlignment : Bool :=
  match (__DecodeExecute (real := Rat) .__A64 0xd61f0000#32 : SailM Unit) gb10BrWitness with
  | .ok _ t => t.regs.PSTATE.EL == 0#2 && t.regs._PC == 1#64
  | _ => false

/-- The model executes BR X0 at EL0 and records its next PC. The alignment test belongs to the next fetch. -/
theorem gb10_br_next_pc :
    ∃ t, (__DecodeExecute (real := Rat) .__A64 0xd61f0000#32 : SailM Unit) gb10BrWitness =
      .ok () t ∧ t.regs.PSTATE.EL = 0#2 ∧ t.regs._PC = 1#64 := by
  have observed : brLeavesFetchAlignment = true := by decide +kernel
  unfold brLeavesFetchAlignment at observed
  split at observed
  · rename_i value t eq
    cases value
    exact ⟨t, eq, by simpa using observed⟩
  · contradiction

/-- A single invariant for pre-fetch and execution cannot include this instruction state. -/
theorem gb10_br_no_single_fetch_phase {I E : State → Prop} (init : I gb10BrWitness) :
    ¬ CycleInv I I E := by
  intro inv
  obtain ⟨-, ctx, -, -, -, -, -, -, -, fetchScope, -, -, -, dec, -⟩ := (cycleInv_iff I I E).1 inv
  obtain ⟨t, outcome, _, target⟩ := gb10_br_next_pc
  have after := presCycleReady_ok (dec Rat 0xd61f0000#32) init outcome
  have atFetch := fetchScope t t.regs._PC _ after (userFetchAddr_run t (ctx t after).aarch64)
  have aligned := atFetch.ready.aligned
  change t.regs._PC.toNat % 4 = 0 at aligned
  exact (show ¬ (1#64).toNat % 4 = 0 by decide) (target ▸ aligned)

/-- The mapped GB10 witness satisfies both the cycle guards and the actual fetch scope. -/
theorem gb10_cycle_preFetch_ready : CyclePreFetchReady TranslateScope.mappedState := by
  exact (cyclePreFetchReady_iff _).2
    ⟨CycleReads.stepReady_same_regs TranslateScope.mapped_regs vheWitness_stepReady, gb10_fetch_scope⟩


end IsaWitness.Chip.GB10
end
