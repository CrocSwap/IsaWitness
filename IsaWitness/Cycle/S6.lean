/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Outcome

@[expose] public section

/-! # Cycle.S6: foundational (statements only; text verbatim from the
signed-statement reference set, theorems restated as `Prop`s). -/

set_option autoImplicit false

-- source: IsaWitness/Std/Cycle/Proof/S6Exception.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView.LocAlg
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- **S6 (proved from `Exception.Iesb.takeException_observed`).**
`AArch64_TakeException` to EL1 or EL2 never returns normally and, whenever observed, raises
`Error_ExceptionTaken ()` with the full `ExceptionReceiptOutcome` (target EL, `ExceptionClass`,
`ELR`, `SPSR`, `ESR`, `PC = VBAR + offset`, `PSTATE`, footprint restore, `mem`/`tags` preserved). -/
def S6Receipt : Prop :=
  ∀ (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State)
    (hc : IsaWitness.Std.Exception.Iesb.EntryCtx el s) (hq : IsaWitness.Std.Exception.CatchQuiet s),
    (∀ v t, AArch64_TakeException el rec ret off s ≠ .ok v t) ∧
    ∀ (e : ArmFull.exception) (t : State),
      AArch64_TakeException el rec ret off s = .error (.User e) t →
      e = .Error_ExceptionTaken () ∧
      ExceptionReceiptOutcome (ExceptionClass.ofException rec.exceptype) s t

/-- **S6 (FAR conjunct).**
Under the ordinary-entry context and `CatchQuiet`, an observed exception entry to EL1 or EL2:
* writes `FAR_EL1`/`FAR_EL2 = rec.vaddress` whenever `reports rec = true` and `reportsFar rec.exceptype = true`
  (covering `.instrAbort`, `.dataAbort`, `.alignment`, `.debug` watchpoint);
* preserves `FAR_EL1`/`FAR_EL2` on non-reporting entries (`reports rec = false`, i.e. IRQ/FIQ). -/
def S6Far : Prop :=
  ∀ (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s : State)
    (hc : IsaWitness.Std.Exception.Iesb.EntryCtx el s) (hq : IsaWitness.Std.Exception.CatchQuiet s)
    (e : ArmFull.exception) (t : State)
    (hrun : AArch64_TakeException el rec ret off s = .error (.User e) t),
    (IsaWitness.Std.Exception.reports rec = true →
      IsaWitness.Std.Exception.reportsFar rec.exceptype = true →
      t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) = rec.vaddress) ∧
    (IsaWitness.Std.Exception.reports rec = false →
      t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
        s.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el))

end IsaWitness.Std.Cycle.Proof
