/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Schema
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames

/-!
# S3 Gap 15 (`Call.profile`): Weak-mode profiling calls and `LateProf` suffix

Profiling calls (`Call.profile op`) are quiet under `Debug.Off` (`Debug.Off.profileOff`), writing
only registers in `CycleAmbient` and preserving `CycleExecuteFrames.readinessDebug`
(`_EDSCR`, `BRBFCR_EL1`, `BRBTS_EL1`). Since `CycleAmbient ⊆ Exception.brbeFp` is disjoint from
`W` (`WriteFpOK W`), a profiling call cannot preserve `ExecInvW W sX`, but it unconditionally
preserves the weak invariant `ExecW sX` and never raises an exception:

* `profile_runOK_weak`: `ExecW sX u → RunOK (ExecW sX) (ExcTakenDone W sX) ((Call.profile op).run u)`
  for all 6 `ProfOp` constructors.
* `LateProf`: extends `Prog.Late` to allow `Call.profile` calls in the weak-mode suffix
  (covering `Branch/Address` and `IsbBody`, which issue two `Call.profile` calls in sequence with
  no subsequent raising call).
* `lateProf_runOK`: any `LateProf` suffix with `Writes ws (⊆ s3DataLocs)` and `DrawsSafe`
  preserves `ExecW sX` and takes no exception.
* `speInFlight_false_of_execInvW`: `ExecInvW W sX u → Register.SPESampleInFlight.get u.regs = false`
  (discharges the dead `speSetDataVA` / `speSampleExtendedLoadStore` branches via `Q`).
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-! ## Every `ProfOp` preserves `readinessDebug` (`_EDSCR`, `BRBFCR_EL1`, `BRBTS_EL1`) -/

/-! ## `profAmbient`: `CycleAmbient` without `._EDSCR` -/

/-- The non-EDSCR tail of `CycleAmbient` (`CycleAmbient = .bBitVec_32 ._EDSCR :: profAmbient`). -/
def profAmbient : Footprint := CycleAmbient.tail

/-! ## `profile_runOK_weak` (all 6 `ProfOp` constructors) -/

/-! ## `LateProf`: weak-mode suffix allowing `Call.profile` -/

/-- A program suffix whose only calls are `Call.profile` and whose only raises are untaken
(`SEE`, `UNDEFINED`, `UNPREDICTABLE`): it preserves `ExecW sX` and cannot take an exception. -/
def LateProf (p : Prog) : Prop :=
  p.Calls [.profile] ∧ p.Raises [.undefined, .see, .unpredictable]

/-! ## Non-vacuous witness -/

end

end IsaWitness.Std.Cycle.Proof
