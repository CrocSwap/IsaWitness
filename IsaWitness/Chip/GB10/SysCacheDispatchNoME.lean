/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SysCacheDispatch
public import IsaWitness.Chip.GB10.SystemNoMEFrame
public import IsaWitness.Chip.GB10.CacheInstructionNoME
import all IsaWitness.Chip.GB10.CacheInstructionNoME
import all IsaWitness.Chip.GB10.CacheMemZeroNoME
import all IsaWitness.Chip.GB10.SysCacheQueryNoME
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFrame
import all IsaWitness.Std.Forms.AddSubShift.Core
import all IsaWitness.Chip.GB10.SystemNoMEFrame
import all IsaWitness.Chip.GB10.SysCacheDispatch
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.SystemPhaseFrame
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
public import IsaWitness.Chip.GB10.SysCacheDispatchNoMECommon
import all IsaWitness.Chip.GB10.SysCacheDispatchNoMECommon
public import IsaWitness.Chip.GB10.SysCacheDispatchNoMEChecks1
import all IsaWitness.Chip.GB10.SysCacheDispatchNoMEChecks1
public import IsaWitness.Chip.GB10.SysCacheDispatchNoMEChecks2
import all IsaWitness.Chip.GB10.SysCacheDispatchNoMEChecks2
public import IsaWitness.Chip.GB10.SysCacheDispatchNoMEChecks3
import all IsaWitness.Chip.GB10.SysCacheDispatchNoMEChecks3

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Forms.System IsaWitness.Std.SimdAccess IsaWitness.Std.Regime
open IsaWitness.Std.Exception IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Forms.AddSubShift (rd64)

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

private def cacheNoMERows : List {key : Key // CheckedNoME key} := [
  ⟨(3#3, 7#4, 4#4, 1#3), check_dc_zva⟩,
  ⟨(3#3, 7#4, 4#4, 3#3), check_dc_gva⟩,
  ⟨(3#3, 7#4, 4#4, 4#3), check_dc_gzva⟩,
  ⟨(3#3, 7#4, 5#4, 1#3), check_ic_ivau⟩,
  ⟨(3#3, 7#4, 10#4, 1#3), check_dc_cvac⟩,
  ⟨(3#3, 7#4, 10#4, 3#3), check_dc_cgvac⟩,
  ⟨(3#3, 7#4, 10#4, 5#3), check_dc_cgdvac⟩,
  ⟨(3#3, 7#4, 11#4, 1#3), check_dc_cvau⟩,
  ⟨(3#3, 7#4, 12#4, 1#3), check_dc_cvap⟩,
  ⟨(3#3, 7#4, 12#4, 3#3), check_dc_cgvap⟩,
  ⟨(3#3, 7#4, 12#4, 5#3), check_dc_cgdvap⟩,
  ⟨(3#3, 7#4, 13#4, 1#3), check_dc_cvadp⟩,
  ⟨(3#3, 7#4, 13#4, 3#3), check_dc_cgvadp⟩,
  ⟨(3#3, 7#4, 13#4, 5#3), check_dc_cgdvadp⟩,
  ⟨(3#3, 7#4, 14#4, 1#3), check_dc_civac⟩,
  ⟨(3#3, 7#4, 14#4, 3#3), check_dc_cigvac⟩,
  ⟨(3#3, 7#4, 14#4, 5#3), check_dc_cigdvac⟩]

/-- The real generated dispatcher reaches the checked cache action or its architectural trap. -/
theorem executeNoMEOfSelectedOperations (x : Sys.Fields) (s : State)
    (selected : (x.op1, x.crn, x.crm, x.op2) ∈ sysCacheKeys)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (ops : NoMESelectedOperations (x.op1, x.crn, x.crm, x.op2) x.rt s) : NoME (Sys.execute x) s := by
  have allKeys : cacheNoMERows.map Subtype.val = sysCacheKeys := rfl
  rw [← allKeys] at selected
  obtain ⟨row, _, keyed⟩ := List.mem_map.mp selected
  have ran := row.property x.rt s phase latch shape
  rw [keyed] at ran
  exact ran ops

/-- Model-error exclusion for the cache operation reached by a given selector family. -/
def NoMEOperationsFor (key : BitVec 3 × BitVec 4 × BitVec 4 × BitVec 3) (base : State) : Prop :=
  if key.2.2.1 = 4#4 then
    ∀ va kind, (kind = CacheType.CacheType_Data ∨ kind = .CacheType_Tag ∨ kind = .CacheType_Data_Tag) →
      NoMEFrom base (AArch64_MemZero va kind)
  else if key.2.2.1 = 5#4 then
    ∀ va, NoMEFrom base (AArch64_IC__1 va .CacheOpScope_PoU)
  else
    ∀ va kind op scope, (scope == CacheOpScope.CacheOpScope_SetWay) = false →
      (scope == CacheOpScope.CacheOpScope_PoE) = false → (scope == CacheOpScope.CacheOpScope_PoPA) = false →
      (op == CacheOp.CacheOp_Invalidate) = false → NoMEFrom base (AArch64_DC va kind op scope)


private theorem selectedOps_of_operations (key : Key) (rt : BitVec 5) (s : State)
    (ops : NoMEOperationsFor key s) : NoMESelectedOperations key rt s := by
  unfold NoMEOperationsFor NoMESelectedOperations at *
  dsimp only at *
  split at ops <;> rename_i zero
  · rw [ite_eq_left zero]
    have kind : selectedZeroKind key.2.2.2 = .CacheType_Data ∨
        selectedZeroKind key.2.2.2 = .CacheType_Tag ∨ selectedZeroKind key.2.2.2 = .CacheType_Data_Tag := by
      unfold selectedZeroKind
      split
      · exact Or.inl rfl
      · split
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    exact fun _ same _ => ops _ _ kind _ same
  · rw [ite_eq_right zero]
    split at ops <;> rename_i ic
    · rw [ite_eq_left ic]
      exact fun _ same _ => ops _ _ same
    · rw [ite_eq_right ic]
      intro kind op scope sw poe popa inv t same _
      exact ops _ kind op scope sw poe popa inv t same

theorem executeNoMEOfOperations (x : Sys.Fields) (s : State)
    (selected : (x.op1, x.crn, x.crm, x.op2) ∈ sysCacheKeys)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (ops : NoMEOperationsFor (x.op1, x.crn, x.crm, x.op2) s) : NoME (Sys.execute x) s :=
  executeNoMEOfSelectedOperations x s selected phase latch shape (selectedOps_of_operations _ _ _ ops)

end IsaWitness.Chip.GB10.CacheMaintenance

namespace IsaWitness.Chip.GB10
open CacheMaintenance
set_option autoImplicit false

/-- Raw SYS decode and BTI dispatch preserve NoME once the selected cache action
has its checked execution outcome and model-error exclusion at the SEE cut. -/
theorem gb10_sys_cache_noME_of_selectedOperations {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (selected : (x.op1, x.crn, x.crm, x.op2) ∈ sysCacheKeys) (ready : UserReady Sys.form s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (ops : let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
      OperationsFor (x.op1, x.crn, x.crm, x.op2) after ∧
        NoMESelectedOperations (x.op1, x.crn, x.crm, x.op2) x.rt after) :
    NoME (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  apply gb10_sys_noME_of_execute x s ready ((cycleExecReady_iff s).1 phase).1.off latch shape.hardware.full
  let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have ph := cycleExecReady_see s Sys.form.seeIndex phase
  have enc : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have cfg := vheShape_sysSee s shape
  exact ⟨executeNoMEOfSelectedOperations x after selected ph enc cfg ops.2,
    (executeOfOperations x after selected ph enc cfg ops.1).2.1⟩

/-- Raw SYS decode and BTI dispatch preserve NoME once the selected cache action
has its checked execution outcome and model-error exclusion at the SEE cut. -/
theorem gb10_sys_cache_noME_of_operations {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (selected : (x.op1, x.crn, x.crm, x.op2) ∈ sysCacheKeys) (ready : UserReady Sys.form s)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (ops : let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
      OperationsFor (x.op1, x.crn, x.crm, x.op2) after ∧
        NoMEOperationsFor (x.op1, x.crn, x.crm, x.op2) after) :
    NoME (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  apply gb10_sys_noME_of_execute x s ready ((cycleExecReady_iff s).1 phase).1.off latch shape.hardware.full
  let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have ph := cycleExecReady_see s Sys.form.seeIndex phase
  have enc : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have cfg := vheShape_sysSee s shape
  exact ⟨executeNoMEOfOperations x after selected ph enc cfg ops.2,
    (executeOfOperations x after selected ph enc cfg ops.1).2.1⟩

end IsaWitness.Chip.GB10
end
