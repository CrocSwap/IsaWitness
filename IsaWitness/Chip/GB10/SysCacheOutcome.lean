/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheTaggedMaintenancePhase
public import IsaWitness.Chip.GB10.SysAllSelectorOutcome
import all IsaWitness.Chip.GB10.InstructionCacheMaintenancePhase
import all IsaWitness.Chip.GB10.CacheMaintenancePhase
import all IsaWitness.Chip.GB10.SysCacheDispatch
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
open IsaWitness.Std.UserView.Decode.CacheWalk IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Chip.GB10
open CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 16000

/-- Source outcome of the operation selected by the SYS decoder. -/
theorem CacheMaintenance.operationsOfTranslation (key : BitVec 3 × BitVec 4 × BitVec 4 × BitVec 3) (after : State)
    (ph : CycleExecReady after) (enc : ThisInstrA64 after.regs) (cfg : VheWitnessShape after)
    (walk : ReturnedCacheFaults after ∧ TagZeroTranslation after) : OperationsFor key after := by
  unfold OperationsFor
  split
  · intro value kind choices
    rcases choices with rfl | rfl | rfl
    · exact memZeroData after value ph enc cfg walk.1
    · exact memZeroTagged after value false ph enc cfg walk.1 walk.2
    · exact memZeroTagged after value true ph enc cfg walk.1 walk.2
  split
  · intro va t same
    exact (icByVa after va ph enc cfg.hardware.full walk.1 t
      (congrArg (Footprint.restore walkWrites default) same)).1
  · intro va kind op scope byVa notPoE notPoPA notInv t same
    exact (dcByVa after va kind op scope ph enc cfg.hardware.full walk.1.dc byVa notPoE notPoPA notInv t
      (congrArg (Footprint.restore walkWrites default) same)).1

/-- The 17 allocated cache selectors use their actual translator and address descriptor. -/
theorem gb10_sysCache_outcome_of_translation {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (selected : (x.op1, x.crn, x.crm, x.op2) ∈ sysCacheKeys)
    (ready : UserReady Sys.form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s)
    (walk : let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
      ReturnedCacheFaults after ∧ TagZeroTranslation after) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  apply gb10_sys_decoderOutcome_of_execute x s ready phase latch shape.hardware.full
  let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have ph := cycleExecReady_see s Sys.form.seeIndex phase
  have enc : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have cfg := vheShape_sysSee s shape
  apply executeOfOperations x after selected ph enc cfg
  exact operationsOfTranslation _ after ph enc cfg walk

/-- Full selected SYS decoder outcome with the translation producer at the actual SEE cut. -/
theorem gb10_sys_outcome_of_translation {real : Type} [SailReal real] (x : Sys.Fields) (s : State)
    (ready : UserReady Sys.form s) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs)
    (shape : VheWitnessShape s) (gcs : Gb10ScrGcsEnRes0 s)
    (walk : (x.op1, x.crn, x.crm, x.op2) ∈ sysCacheKeys →
      let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
      ReturnedCacheFaults after ∧ TagZeroTranslation after) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s :=
  gb10_sys_outcome_of_cache x s ready phase latch shape gcs
    (fun selected => gb10_sysCache_outcome_of_translation x s selected ready phase latch shape (walk selected))

end IsaWitness.Chip.GB10
end
