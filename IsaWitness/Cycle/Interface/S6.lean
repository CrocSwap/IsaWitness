/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.EntryIesb

@[expose] public noncomputable section

/-! # Cycle.S6: foundational (statements only; text verbatim from the signed-statement reference
set, theorems restated as `Prop`s). -/

set_option autoImplicit false

-- source: new-card/SignedProps.lean (l4-fidelity thin draft)
namespace IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof

/-- **S6 (Exception entry interface).** `AArch64_TakeException` to a target EL ∈ {EL1, EL2} never
returns normally and, whenever observed, raises `Error_ExceptionTaken ()` with the
`ExceptionOutcome` receipt (ELR, SPSR, ESR, FAR, VBAR+offset). Reuses
`IsaWitness.Std.Exception.Iesb.takeException_observed`. -/
def s6_exceptionEntry_stmt : Prop :=
  ∀
    (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State)
    (hc : Exception.Iesb.EntryCtx el s) (hq : Exception.CatchQuiet s),
    (∀ v t, AArch64_TakeException el rec ret off s ≠ .ok v t) ∧
    ∀ (e : ArmFull.exception) (t : State),
      AArch64_TakeException el rec ret off s = .error (.User e) t →
      e = .Error_ExceptionTaken () ∧ ExceptionOutcome (ExceptionClass.ofException rec.exceptype) s t

end IsaWitness.Std.Cycle
