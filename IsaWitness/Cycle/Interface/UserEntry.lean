/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Cycle.Interface.Kit

/-! Floating point register and entry projections. -/

@[expose] public noncomputable section

namespace IsaWitness.Std.Cycle.Proof
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Release
set_option autoImplicit false

/-- FPSR cumulative exception flags: IOC, DZC, OFC, UFC, IXC (bits 0-4) and IDC (bit 7). -/
def fpsrCumulMask : BitVec 64 := 0x9F#64

/-- `b` is `a` with some cumulative FP flags set. -/
def FpsrSets (a b : BitVec 64) : Prop :=
  ∃ m : BitVec 64, m &&& ~~~fpsrCumulMask = 0#64 ∧ b = a ||| m

/-- `y` equals `x` except FPSR, which only gains cumulative flags. -/
def ProjRegsFP (x y : UserRegs) : Prop :=
  { y with fpStatus := x.fpStatus } = x ∧ FpsrSets x.fpStatus y.fpStatus

/-- The exit's entry syndrome is a trapped floating-point exception (EC `0x2C`). -/
def fpTrapExit (u : State) : Prop :=
  (Release.Boundary.entryEsr u).extractLsb' 26 6 = 0x2C#6

/-- Projected-end relation: exact, or FP-trap exit with cumulative-flag-only FPSR sets. -/
def ProjEndFP (r u : State) : Prop :=
  projRegs u = projRegs r ∨ (fpTrapExit u ∧ ProjRegsFP (projRegs r) (projRegs u))

/-- Entry offset allowing FP-trap cumulative-flag sets on non-SVC exits (D387). -/
def EntryOffsetFP (s t : State) : Prop :=
  EntryOffset s t ∨
    (Boundary.cycleSvcWord s = none ∧ fpTrapExit t ∧ ProjRegsFP (projRegs s) (projRegs t))

end IsaWitness.Std.Cycle.Proof
