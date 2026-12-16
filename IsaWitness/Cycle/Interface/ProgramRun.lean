/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.Outcome
public import IsaWitness.Cycle.Interface.S3.Scope

@[expose] public noncomputable section

/-! # Cycle.ProgramRun: foundational (statements only; Doug D1743/D1746).

The two generic theorems of Phase C M1, stated as `Prop`s so that cards compile against them
before the proofs land:
- `CycleKeeps` (M1a P5): an S3 `.instr` cycle whose form's declared writes and call frames avoid
  the configuration locations `cfgLocs` keeps the cycle hypotheses (`UserReadyCycle`, `CfgScope`,
  `ModelEmulatorOff`) for the next cycle. A card's per-form obligation is `FormAvoids`, one
  `decide +kernel` per form.
- `EntryToReturn` (M1b): per-PC step facts over a code region with a decreasing rank chain into a
  run of `.instr` cycles that reaches the return address with the return invariant. The rank is a
  function of the PC and the state, so loops are covered (a loop counter in the state ranks them).
`cfgLocs` is a parameter here; P5 fixes the list (CfgLocs completeness is reviewed with P5). -/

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

/-- `n` consecutive `.instr` cycles. -/
inductive InstrRun (real : Type) [SailReal real] (inv : InventoryWitnesses) :
    Nat → State → State → Prop where
  | zero (s : State) : InstrRun real inv 0 s s
  | step {n : Nat} {s u t : State} : InstrCycle real inv s u → InstrRun real inv n u t →
      InstrRun real inv (n + 1) s t

/-- **M1a (P5) statement.** For every configuration-location list `cfgLocs` fixed by P5: a cycle
whose fetched word's form avoids `cfgLocs` keeps `CycleReadyKept`. -/
def CycleKeeps (cfgLocs : List Loc) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses) (s t : State)
    (w : BitVec 32) (sF : State),
    __FetchInstr s.regs._PC s = .ok (.__A64, w) sF →
    FormAvoids inv cfgLocs w → CycleReadyKept s → InstrCycle real inv s t → CycleReadyKept t

/-- Per-PC step facts for a code region: from an invariant state at a region PC, one `.instr`
cycle reaches an invariant state at `ret`, or at a region PC with a smaller rank of (PC, state).
`ret` is intended to lie outside the region. -/
def StepFacts (real : Type) [SailReal real] (inv : InventoryWitnesses)
    (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat) (ret : BitVec 64) : Prop :=
  ∀ pc s, inRegion pc → s.regs._PC = pc → I pc s →
    ∃ t, InstrCycle real inv s t ∧ I t.regs._PC t ∧
      (t.regs._PC = ret ∨ (inRegion t.regs._PC ∧ rank t.regs._PC t < rank pc s))

/-- **M1b (entry to return) statement.** Step facts over a region chain from the entry to `ret`:
some run of `.instr` cycles ends at `ret` with the return invariant. -/
def EntryToReturn : Prop :=
  ∀ (real : Type) [SailReal real] (inv : InventoryWitnesses) (I : BitVec 64 → State → Prop)
    (inRegion : BitVec 64 → Prop) (rank : BitVec 64 → State → Nat) (ret : BitVec 64)
    (s : State),
    StepFacts real inv I inRegion rank ret → inRegion s.regs._PC → I s.regs._PC s →
    ∃ n t, InstrRun real inv n s t ∧ t.regs._PC = ret ∧ I ret t

end IsaWitness.Std.Cycle
