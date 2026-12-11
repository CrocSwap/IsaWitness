/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun

/-!
# Sysreg generator: the `G` / `GE` run predicates

Definitions only (charter H6). `G Pre Is Iw E m`: from `Pre`, every result of `m` is allowed; `GE` for early-return blocks. Lemmas: `S3SysGenProbe`.
-/

public section

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof.SysGen
set_option autoImplicit false

/-- From `Pre`, every result is allowed: normal results in `Is`, untaken errors in `Iw`, taken ones in `E`. -/
def G (Pre Is Iw E : State → Prop) {α : Type} (m : SailM α) : Prop := ∀ s, Pre s → RunOK2 Is Iw E (m s)

/-- `RunOK2` for the run of an early-return block: an early return is normal, a caught model error (`.inl`) is an
error. -/
def RunOK2E {ε α : Type} (Is Iw E : State → Prop) :
    EStateM.Result (Sail.Error exception) State (Except (Sail.Error exception ⊕ ε) α) → Prop
  | .ok (.error (.inl (.User e))) t => AllowedExc e ∧ (if IsExceptionTaken e then E t else Iw t)
  | .ok (.error (.inl _)) _ => False
  | .ok (.error (.inr _)) t => Is t
  | .ok (.ok _) t => Is t
  | .error (.User e) t => AllowedExc e ∧ (if IsExceptionTaken e then E t else Iw t)
  | .error _ _ => False

/-- `G` for an early-return block. -/
def GE (Pre Is Iw E : State → Prop) {ε α : Type} (m : SailME ε α) : Prop :=
  ∀ s, Pre s → RunOK2E Is Iw E (ExceptT.run m s)

end IsaWitness.Std.Cycle.Proof.SysGen
