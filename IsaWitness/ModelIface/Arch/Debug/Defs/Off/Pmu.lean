/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Defs.Off.Base
public import IsaWitness.ModelIface.Arch.Exception.Internal.RestoreAlg
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopOk
public import IsaWitness.ModelIface.Core.Tools.FootprintProjection

/-! Definitions of `IsaWitness.ModelIface.Arch.Debug.Internal.Off.Pmu`. -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS IsaWitness.Std.Kit.StepRuntime
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

/-- The registers inside the footprint, blanked. -/
def ambOut (s : State) : Regs := Footprint.restore CycleAmbient default s.regs
/-- Memory, tags and events. -/
def memOut (s : State) := (s.mem, s.tags, s.events)
/-- The registers the user-context facts read. -/
def factsOut (s : State) :=
  (s.regs.PSTATE, s.regs.FeatureImpl, s.regs.bank_Int, Register.SCR_EL3.get s.regs)

/-- The facts the PMU walks use: EL0, AArch64, no AArch32 above EL0, AArch64 at EL0,
at most 31 counters, and a valid security encoding. -/
structure PmuFacts (r : Regs) : Prop where
  el0 : r.PSTATE.EL = 0#2
  rw : r.PSTATE.nRW = 0#1
  f1 : r.FeatureImpl[1] = false
  f2 : r.FeatureImpl[2] = false
  f3 : r.FeatureImpl[3] = false
  f4 : r.FeatureImpl[4] = true
  cnt0 : 0 ≤ r.bank_Int Bank_Int.NUM_PMU_COUNTERS
  cnt : r.bank_Int Bank_Int.NUM_PMU_COUNTERS ≤ 31
  sec : SecurityEncodingValid r

end IsaWitness.Std.Debug.Off
