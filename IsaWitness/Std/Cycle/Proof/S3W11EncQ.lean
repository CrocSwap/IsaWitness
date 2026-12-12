/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Std.Cycle.Proof.S3SysRegDispatchV2

/-!
# DISPRES W11 (decision 338): `EncQ`, the decoded field ranges at an `MRS` / `MSR` call

A census call-argument predicate over `EncRange` (`S3SysRegDispatchV2`). New file only.
-/

public section

open Sail ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

/-- The decoded field ranges at an `MRS` / `MSR` call (a census call-argument fact). -/
@[expose] def EncQ : ∀ {α : Type}, IsaWitness.Std.State → Call α → Prop
  | _, _, .sys (.read op0 op1 crn crm op2 _) => EncRange op0 op1 crn crm op2
  | _, _, .sys (.write op0 op1 crn crm op2 _) => EncRange op0 op1 crn crm op2
  | _, _, _ => True

end IsaWitness.Std.Cycle.Proof
