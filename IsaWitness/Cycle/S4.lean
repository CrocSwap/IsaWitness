/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Cycle.Outcome

@[expose] public section

/-! # Cycle.S4: foundational (statements only; text verbatim from the
signed-statement reference set, theorems restated as `Prop`s). -/

set_option autoImplicit false

-- source: IsaWitness/Std/Cycle/Proof/S4Fetch.lean
namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

/-- **S4 (mapped fetch).**
When the stage-1 translation maps PC to a readable word `w`, `__FetchInstr s.regs._PC` returns
`(.__A64, w)` at `t` with exact descriptor update `t.mem = applyUpdate c.ee s.mem u` and
`InGuardedPage` set to the page's guarded bit. -/
def S4Mapped : Prop :=
  ∀ (s : State) (scope : FetchScope s) (w : BitVec 32)
    (hword : fetchWord? s s.regs._PC = some w),
    ∃ (t : State) (c : Translate.Cfg) (pa : Nat) (u : Option LeafUpdate),
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s = .ok (.__A64, w) t ∧
      cfgAt s s.regs._PC = some c ∧
      okResult (translate c (memOf s) fetchAccess s.regs._PC) = some (pa, u) ∧
      t.regs = fetchRegs s s.regs._PC ∧
      t.mem = applyUpdate c.ee s.mem u ∧
      el0FetchGuarded? s s.regs._PC = some (Register.InGuardedPage.get t.regs)

/-- **S4 (faulting fetch — restated unconditional, zero guarded implications on existential states).**
Hypotheses are ONLY about input state `s`. When every stage-1 translation alternative faults,
`__FetchInstr s.regs._PC` unconditionally raises `Error_ExceptionTaken ()` at `t` with an
instruction-abort exception-entry receipt from `evState` pinned to `s` (`evState.regs._PC = s.regs._PC`,
`evState.regs.PSTATE.EL = 0#2`, so `ELR_el = s.regs._PC` at `el ∈ {EL1, EL2}`). -/
def S4Fault : Prop :=
  ∀ (s : State) (hready : UserReadyCycle s) (scope : FetchScope s)
    (c : Translate.Cfg)
    (hcfg : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (hsync : CycleSynchronousEntryConfig s.regs),
    ∃ (t evState : State) (el : BitVec 2) (rec : ExceptionRecord),
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      evState.regs._PC = s.regs._PC ∧
      evState.regs.PSTATE.EL = 0#2 ∧
      (el = 1#2 ∨ el = 2#2) ∧
      ExceptionClass.ofException rec.exceptype = .instrAbort ∧
      t.regs.PSTATE.EL = el ∧
      Exception.Iesb.Receipt Exception.Iesb.entrySub el rec s.regs._PC 0 evState t ∧
      ExceptionReceiptOutcome .instrAbort evState t

/-- **S4, misaligned PC.** From a user-ready cycle state with a PC that is not a multiple of four,
the fetch takes a PC-alignment exception to EL1 or EL2, with the S6 receipt at the faulting PC. -/
def S4PcAlignment : Prop :=
  ∀ (s : State) (hready : UserReadyCycle s)
    (hUnaligned : s.regs._PC.toNat % 4 ≠ 0)
    (hsync : UserView.CycleSynchronousEntryConfig s.regs),
    ∃ (t evState : State) (el : BitVec 2) (rec : ExceptionRecord),
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      evState.regs._PC = s.regs._PC ∧
      evState.regs.PSTATE.EL = 0#2 ∧
      (el = 1#2 ∨ el = 2#2) ∧
      ExceptionClass.ofException rec.exceptype = .alignment ∧
      t.regs.PSTATE.EL = el ∧
      Exception.Iesb.Receipt Exception.Iesb.entrySub el rec s.regs._PC 0 evState t ∧
      ExceptionReceiptOutcome .alignment evState t

/-- **S4, illegal execution state.** From a user-ready cycle state with `PSTATE.IL = 1`, an aligned
in-scope fetch whose word view answers reads the word and then takes the Illegal State exception
to EL1 or EL2, with the S6 receipt at the fetched PC. -/
def S4IllegalState : Prop :=
  ∀ (s : State) (hready : UserReadyCycle s)
    (hAligned : s.regs._PC.toNat % 4 = 0) (hIllegal : s.regs.PSTATE.IL = 1#1)
    (hscope : ∃ (acc : AccessDescriptor) (c : Translate.Cfg),
      UserView.ifetchAcc s = some acc ∧ Translate.InScope s s.regs._PC acc c)
    (word : BitVec 32) (hword : UserView.fetchWord? s s.regs._PC = some word)
    (hsync : UserView.CycleSynchronousEntryConfig s.regs),
    ∃ (t evState : State) (el : BitVec 2) (rec : ExceptionRecord),
      (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      evState.regs._PC = s.regs._PC ∧
      evState.regs.PSTATE.EL = 0#2 ∧
      (el = 1#2 ∨ el = 2#2) ∧
      ExceptionClass.ofException rec.exceptype = .otherSync ∧
      t.regs.PSTATE.EL = el ∧
      Exception.Iesb.Receipt Exception.Iesb.entrySub el rec s.regs._PC 0 evState t ∧
      ExceptionReceiptOutcome .otherSync evState t

end IsaWitness.Std.Cycle.Proof
