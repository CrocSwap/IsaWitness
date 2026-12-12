/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
public import IsaWitness.Std.UserView.Cycle.Internal.CycleSError
public import IsaWitness.Std.Model.Regime
public import IsaWitness.Std.Base.Readiness

/-! Definitions only (charter H6). (V2, rule 7: beside `Outcome.Internal.El0User` and `SysReg.Internal.MsrNoMeTactic`.)

The EL0 system-register closure predicates with the error state pinned. An `Undefined` error leaves the registers
of the input state. A taken exception comes from a system-access trap at a state with the input registers, memory
and tags. The V1 predicates say only which exception is raised. The V2 names repeat the V1 names in the namespace
`IsaWitness.Std.UserView.Decode.V2`, so the copied segment proofs rebuild unchanged. -/

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode.V2
set_option autoImplicit false

/-- Registers, memory and tags are unchanged (one equation, so `rfl` and `Eq.trans` apply). -/
def SameRMT (s t : State) : Prop := (t.regs, t.mem, t.tags) = (s.regs, s.mem, s.tags)

/-- **`LazyCfgRegs` (D421)**: the lazily chosen debug-configuration globals. `C27cEnsureDebugConfig` (our splice,
`29-armcert-c27c.sail`) draws and writes a count still unchosen (`-1`) on first use, possibly just before an
`Undefined` or a trap. They are not in `projRegs`, not user-visible, and outside every census footprint
(`S3SysGenMdselr.dbgCountLocs` is the same list). The only registers a V2 error may change. -/
def LazyCfgRegs : List Loc := [.bInt .NUM_BREAKPOINTS, .bInt .NUM_WATCHPOINTS, .bInt .__num_ctx_breakpoints]

/-- `b` agrees with `a` outside `LazyCfgRegs` (the receipt form `restore LazyCfgRegs a b = a`). -/
def LazyCfgEq (a b : Regs) : Prop := Footprint.restore LazyCfgRegs a b = a

/-- Memory and tags unchanged, registers unchanged outside `LazyCfgRegs`. -/
def SameRMTL (s t : State) : Prop := LazyCfgEq s.regs t.regs ∧ t.mem = s.mem ∧ t.tags = s.tags

/-- The admitted system-access traps (the V1 ranges of `SysTrapSafeAt`). -/
def TrapRange (target : BitVec 2) (ec : Int) : Prop :=
  (target = EL1 ∨ target = EL2 ∨ target = EL3) ∧ (ec = 0 ∨ ec = 7 ∨ ec = 24 ∨ ec = 25 ∨ ec = 29)

/-- `t` is the taken result of an admitted system-access trap at a state agreeing with `s`. -/
def TrapFrom (s t : State) : Prop :=
  ∃ (target : BitVec 2) (ec : Int) (u : State), SameRMTL s u ∧ TrapRange target ec ∧
    AArch64_SystemAccessTrap target ec u = .error (.User (.Error_ExceptionTaken ())) t

/-- The pinned user error: `Undefined` at the input registers, or a trap from an agreeing state. -/
def ErrV2 (s : State) (e : exception) (t : State) : Prop :=
  (e = .Error_Undefined () ∧ SameRMTL s t) ∨ (e = .Error_ExceptionTaken () ∧ TrapFrom s t)

/-- `El0UserOK` with the error state pinned to `s`. -/
def El0UserOK {α : Type} (s : State) (r : EStateM.Result (Error exception) State α) : Prop :=
  match r with
  | .ok _ t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1
  | .error (.User e) t => ErrV2 s e t
  | .error _ _ => False

/-- Total read at EL0 AArch64: never fails; registers, memory and tags unchanged (for the debug-draw layer,
whose register draws leave no start state to pin an error to). -/
def KeepsEl0ReadT {α : Type} (m : SailM α) : Prop :=
  ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 →
    match m s with
    | .ok _ t => SameRMT s t
    | .error _ _ => False

/-- Read-only at EL0 AArch64: registers, memory and tags unchanged; errors pinned. -/
def KeepsEl0Read {α : Type} (m : SailM α) : Prop :=
  ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 →
    match m s with
    | .ok _ t => SameRMT s t
    | .error (.User e) t => ErrV2 s e t
    | .error _ _ => False

/-- A register-writing step at EL0 AArch64: stays at EL0 AArch64 and raises nothing. (V1 allowed errors here;
an error after a write would not be pinned to the input state.) -/
def KeepsEl0User {α : Type} (m : SailM α) : Prop :=
  ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 →
    match m s with
    | .ok _ t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1
    | .error _ _ => False

/-- Every admitted trap at a state with registers `r` is taken. -/
def SysTrapTakenAt (s : State) : Prop :=
  ∀ (target : BitVec 2) (ec : Int) (u : State), SameRMTL s u → TrapRange target ec →
    (target = EL2 → IsaWitness.Std.Regime.haveEL s.regs EL2 = true) →
    ∃ t, AArch64_SystemAccessTrap target ec u = .error (.User (.Error_ExceptionTaken ())) t

/-- The EL0 context (V1 `SysEl0Ctx` with the trap contract `SysTrapTakenAt`), at a state. -/
structure SysEl0Ctx (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = 0#2
  a64 : s.regs.PSTATE.nRW = 0#1
  noRme : featureAt s.regs .FEAT_RME = false
  pmu : PmuCountersWellFormed s.regs
  dbg : DebugResourcesWellFormed s.regs
  trapOK : SysTrapTakenAt s
  /-- EL2 is implemented (shape A of the #12 scope report; isolated here so that the guard-tracking variant,
  D411 option B, can replace it). -/
  el2 : IsaWitness.Std.Regime.haveEL s.regs EL2 = true

def KeepsSysEl0Read {α : Type} (m : SailM α) : Prop :=
  ∀ s, SysEl0Ctx s →
    match m s with
    | .ok _ t => SameRMT s t
    | .error (.User e) t => ErrV2 s e t
    | .error _ _ => False

def KeepsSysEl0Dbg {α : Type} (m : SailM α) : Prop :=
  ∀ s, s.regs.PSTATE.EL = 0#2 → s.regs.PSTATE.nRW = 0#1 → DebugResourcesWellFormed s.regs →
    match m s with
    | .ok _ t => SameRMTL s t ∧ DebugResourcesWellFormed t.regs
    | .error (.User e) t => ErrV2 s e t
    | .error _ _ => False

def KeepsSysEl0 {α : Type} (m : SailM α) : Prop :=
  ∀ s, SysEl0Ctx s → El0UserOK s (m s)

def KeepsSysEl0Seg (m : SailM Bool) : Prop :=
  ∀ s, SysEl0Ctx s →
    match m s with
    | .ok true t => SameRMT s t
    | .ok false t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1
    | .error (.User e) t => ErrV2 s e t
    | .error _ _ => False

/-- The `SailME Unit` result contract with errors pinned to `s`. -/
def El0MEOK {α : Type} (s : State)
    (r : EStateM.Result (Error exception) State (Except (Error exception ⊕ Unit) α)) : Prop :=
  match r with
  | .ok (.ok _) t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1
  | .ok (.error (.inr _)) t => t.regs.PSTATE.EL = 0#2 ∧ t.regs.PSTATE.nRW = 0#1
  | .ok (.error (.inl (.User e))) t => ErrV2 s e t
  | .ok (.error (.inl _)) _ => False
  | .error (.User e) t => ErrV2 s e t
  | .error _ _ => False

def KeepsSysEl0ME {α : Type} (m : SailME Unit α) : Prop :=
  ∀ s, SysEl0Ctx s → El0MEOK s (m s)

def KeepsSysEl0MERead {α : Type} (m : SailME Unit α) : Prop :=
  ∀ s, SysEl0Ctx s →
    match m s with
    | .ok (.ok _) t => SameRMT s t
    | .ok (.error (.inr _)) t => SameRMT s t
    | .ok (.error (.inl (.User e))) t => ErrV2 s e t
    | .ok (.error (.inl _)) _ => False
    | .error (.User e) t => ErrV2 s e t
    | .error _ _ => False

end IsaWitness.Std.UserView.Decode.V2
