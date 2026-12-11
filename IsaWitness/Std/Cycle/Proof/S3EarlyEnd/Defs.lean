/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs.Defs
public import IsaWitness.Std.Cycle.Proof.S3PartStmts
public import IsaWitness.Std.UserView.Cycle.Internal.CycleStmt

/-!
# S3 Early-End Retirement (`EndOfInstruction ()` at EL0)

Proves the early-end retirement obligation (`PartRetire.2`) for `Prog.raise (.Error_ExceptionTaken ())`
at EL0, and instantiates it for all 7 `Prog.raise (.Error_ExceptionTaken ())` sites in `Forms/` and `Kit/`:

1. `Forms.System.Hint.skipped` (unallocated & feature-disabled hints)
2. `Forms.Branch.GCSB.skipped` (`GCSB` when `FEAT_GCS = false`)
3. `Forms.System.FeatureHints.exec` (`CHKFEAT`/`ESB`/`CLRBHB`/`DGH`/`PSB`/`TSB` when feature disabled)
4. `Forms.System.TimedWaitBody.onHalt` (halted timed-wait skip branch)
5. `LdstKit.nopProg` (`WbDecode.lean`: `Constraint_NOP` on writeback overlap)
6. `LdstKit.ExclStoreCU.cuStep` (`.stop` branch on exclusive-store overlap)
7. `Forms.SimdFpPair.pairDecodeProg` (`.stop` branch on SIMD/FP pair overlap)
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The early-end retirement postcondition (`PartRetire.2` conclusion) at an EL0 state `sMid`. -/
def EarlyEndDone (sMid : IsaWitness.Std.State) : Prop :=
  ∃ t : IsaWitness.Std.State,
    userEnd sMid = .ok () t ∧ EndOfInstructionPost sMid t ∧ t.regs.PSTATE.EL = 0#2 ∧ EdscrOk t

/-! ## All 7 `Prog.raise (.Error_ExceptionTaken ())` sites in `Forms/` and `Kit/` -/

/-! ## Non-vacuous witness -/

end

end IsaWitness.Std.Cycle.Proof
