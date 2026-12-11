/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
public import IsaWitness.Std.Cycle.Proof.S3TerminalCall.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2

/-! Definitions of `IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken` (H6 split). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
/-- Strong to strong. -/
def Ps (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → RunOK2 (ExecInvW W sX) (ExecW sX) (ExcTakenDone W sX) (m s)

/-- Strong to weak (a terminal entry-read write). -/
def Pt (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecInvW W sX s → RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (m s)

/-- Weak to weak. -/
def Pw (W : Footprint) (sX : State) {α : Type} (m : SailM α) : Prop :=
  ∀ s, ExecW sX s → RunOK (ExecW sX) (ExcTakenDone W sX) (m s)

variable {W : Footprint} {sX : State}
end
end IsaWitness.Std.Cycle.Proof
