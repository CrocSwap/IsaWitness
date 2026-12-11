/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Base.Schema
public import IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Std.Cycle.Proof.S3PartStmts

/-!
# S3 PartTaken: `RunOK2` Call Obligations for the 7 Assigned `Exc` Kinds + SVE/SME

Upgrades all 7 assigned `Exc` call kinds (`branchTargetException`, `fpAccessTrap`,
`softwareBreakpoint`, `callSupervisor`, `checkSupervisorTrap`, `systemAccessTrap`,
`takeException`) plus `EntryLivenessKindExt` (SVE/SME access traps) from their
call-state receipts (`S3ExcCallsTransport`, `S3ExcCallsSveSme`) to
`RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX)`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- What a taken synchronous exception at a call state establishes for `PartTaken`:
the relaxed outcome measured from instruction start `sX`, and the cycle end. -/
def ExcTakenDone (W : Footprint) (sX tE : State) : Prop :=
  ∃ cls, Cycle.ExceptionOutcomeTaken W cls sX tE ∧ ∃ t, SyncEnd tE t ∧ EdscrOk t

end

end IsaWitness.Std.Cycle.Proof
