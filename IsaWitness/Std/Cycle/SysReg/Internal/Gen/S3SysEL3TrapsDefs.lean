/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK

/-!
# Sysreg generator: the EL3 system-register trap gap

Definitions only (charter H6). `EL3SysTrap`, `EL3SysTrapsAt` (boss D1). Interim: replaced by l6-2's gap-type definitions once they exist.
-/

public section

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

/-- System-register trap to EL3 (boss D1, extends Doug decision 4): `AArch64_SystemAccessTrap` with target EL3 and
class 0x18 (MSR/MRS), 0x19 (SVE) or 0x1D (SME). The FP class 7 stays `EL3RouteTrap`'s (`S3PartTaken`). -/
def EL3SysTrap (_u : State) : Exc → Prop
  | .systemAccessTrap el ec => el = 3#2 ∧ (ec = 24 ∨ ec = 25 ∨ ec = 29)
  | _ => False

/-- The sysreg EL3 trap gap at `W sX`, the same shape as `EL3TrapsAt` (`S3PartTaken`); discharged by the assembly
like `EL3TrapsAt`. -/
def EL3SysTrapsAt (W : Footprint) (sX : State) : Prop :=
  ∀ (t : State) (e : Exc), ExecInvW W sX t → EL3SysTrap t e →
    RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) ((Call.exc e).run t)

end IsaWitness.Std.Cycle.Proof.SysGen
