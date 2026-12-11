/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheMaintenancePhase
import all IsaWitness.Chip.GB10.CacheMaintenancePhase
public import IsaWitness.Chip.GB10.SysCacheDispatch
import all IsaWitness.Chip.GB10.SysCacheDispatch
import all IsaWitness.Chip.GB10.SysDcZvaOutcome
import all IsaWitness.Std.UserView.Translate.Internal.Frames.CacheWalkFrame
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
import all IsaWitness.Chip.GB10.SystemTrapPhaseFrame
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Forms.System
open IsaWitness.Std.UserView.Decode.CacheWalk IsaWitness.Std.SimdAccess IsaWitness.Std.Exception

namespace IsaWitness.Chip.GB10
open CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

/-- All thirteen EL0 data-cache maintenance selectors, from the fetched encoding through
the generated handler, including the system access trap and data abort. -/
theorem gb10_sysDataCache_selected_of_translation {real : Type} [SailReal real]
    (x : Sys.Fields) (s : State)
    (selected : (x.op1, x.crn, x.crm, x.op2) ∈ sysCacheKeys)
    (nonzero : x.crm ≠ 4#4) (dataCache : x.crm ≠ 5#4)
    (ready : UserReady Sys.form s) (phase : CycleExecReady s)
    (latch : ThisInstrA64 s.regs) (shape : VheWitnessShape s)
    (faults : let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
      DcWalkFaults after) :
    DecoderOutcome (__DecodeExecute (real := real) .__A64 (Sys.encode x)) s := by
  apply gb10_sys_decoderOutcome_of_execute x s ready phase latch shape.hardware.full
  let after : State := {s with regs := Register.SEE.set Sys.form.seeIndex s.regs}
  have ph := cycleExecReady_see s Sys.form.seeIndex phase
  have enc : ThisInstrA64 after.regs := thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 latch)
  have cfg := vheShape_sysSee s shape
  apply executeOfOperations x after selected ph enc cfg
  simp only [OperationsFor, nonzero, dataCache, ↓reduceIte]
  intro va kind op scope byVa notPoE notPoPA notInv t same
  exact (dcByVa after va kind op scope ph enc cfg.hardware.full faults byVa notPoE notPoPA notInv t
    (congrArg (Footprint.restore walkWrites default) same)).1

end IsaWitness.Chip.GB10
end
