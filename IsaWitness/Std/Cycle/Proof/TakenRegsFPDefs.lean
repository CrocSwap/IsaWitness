/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Std.Kit.UserView
public import IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue
public import IsaWitness.Std.Release.Boundary.Defs

/-! # D387: the projected end allowing FP cumulative-flag sets on the FP-trap exit (definitions)

A version beside `TakenRegs` (rule 7). On a taken exit whose entry syndrome has EC `0x2C` (trapped floating-point
exception), the user projection may differ from the start only in FPSR, and only by setting cumulative-flag bits
(IOC, DZC, OFC, UFC, IXC, IDC). Every other exit keeps exact `projRegs`. -/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

/-- The FPSR cumulative exception flags: IOC, DZC, OFC, UFC, IXC (bits 0-4) and IDC (bit 7). -/
@[expose] def fpsrCumulMask : BitVec 64 := 0x9F#64

/-- `b` is `a` with some cumulative flags set. -/
@[expose] def FpsrSets (a b : BitVec 64) : Prop := ∃ m : BitVec 64, m &&& ~~~fpsrCumulMask = 0#64 ∧ b = a ||| m

/-- `y` equals `x` except FPSR, which only gains cumulative flags. -/
@[expose] def ProjRegsFP (x y : UserRegs) : Prop := { y with fpStatus := x.fpStatus } = x ∧ FpsrSets x.fpStatus y.fpStatus

/-- The exit's entry syndrome is a trapped floating-point exception (EC `0x2C`). -/
@[expose] def fpTrapExit (u : State) : Prop := (Release.Boundary.entryEsr u).extractLsb' 26 6 = 0x2C#6

/-- The projected-end relation: exact, or the FP-trap exit with cumulative-flag-only FPSR sets. -/
@[expose] def ProjEndFP (r u : State) : Prop :=
  projRegs u = projRegs r ∨ (fpTrapExit u ∧ ProjRegsFP (projRegs r) (projRegs u))

/-- `TakenRegs` with `ProjEndFP` in place of exact `projRegs`. -/
@[expose] def TakenRegsFP (r u : State) : Prop :=
  u.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady u ∧ ProjEndFP r u

end
end IsaWitness.Std.Cycle.Proof
