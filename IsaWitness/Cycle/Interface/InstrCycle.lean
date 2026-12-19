/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S3.Scope

@[expose] public noncomputable section

set_option autoImplicit false

namespace IsaWitness.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- The declared effects of every form that may execute for `w` (the decoded form, and any SEE
retry target `classifyAbove`) avoid `ls`: no declared write overlaps a location of `ls`, and every
declared call kind writes only within the declared writes. -/
def FormAvoids (inv : InventoryWitnesses) (ls : List Loc) (w : BitVec 32) : Prop :=
  ∀ d : DecodedForm inv, (classify inv w = some d ∨ ∃ see, classifyAbove inv see w = some d) →
    (∀ x ∈ d.witness.effects.writes, ∀ l ∈ ls, x.overlaps l = false) ∧
    ∀ k ∈ d.witness.effects.calls, CallFrames k d.witness.effects.writes

/-- The per-cycle hypotheses a next cycle needs from the frame (the frame-carried part of S3's
hypotheses). -/
structure CycleReadyKept (s : State) : Prop where
  ready : UserReadyCycle s
  scope : CfgScope s
  emuOff : ModelEmulatorOff s

/-- One S3 `.instr` cycle from `s` to `t` that takes no exception and stays at EL0. -/
def InstrCycle (real : Type) [SailReal real] (inv : InventoryWitnesses) (s t : State) : Prop :=
  (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧ CycleOutcome real inv s t ∧
    (∀ cls, ¬ CycleExc real inv s t cls) ∧ t.regs.PSTATE.EL = 0#2

end IsaWitness.Std.Cycle
