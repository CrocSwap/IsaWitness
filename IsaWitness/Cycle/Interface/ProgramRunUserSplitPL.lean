/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.ProgramRunUserSplitP

@[expose] public noncomputable section

/-! # Cycle.ProgramRunUserSplitPL: foundational (statements only; D1746, D1772.1 E1).

`FormAvoidsOkP` (ProgramRunUserSplitP) quantifies its per-step writes half over every carrier
`[SailReal real]`. The census source of the per-step footprints, `CensusFpOK`
(`Cycle.Interface.S3.CensusDefs`), gives `ProgSetsSat (CensusSet …)` only for lawful carriers
`[SailReal.Laws real]`. So no card, and no witness, can discharge `FormAvoidsOkP` from the census
(l6-prove; reviewer-2 approved). The cycle uses the half only at its own lawful `real`.

`FormAvoidsOkPL` is `FormAvoidsOkP` with the writes half over lawful carriers; everything else is
verbatim. The Export proves `FormAvoidsOkP → FormAvoidsOkPL`, so `CycleKeepsUserSplitPL` implies
`CycleKeepsUserSplitP` (and `CycleKeepsUserSplit`) and supersedes it
(`docs/statements/SUPERSEDED-D1746.md`). The rest of ProgramRunUserSplitP's docstring (`framesOk`,
constructor coverage, `NonSecure` in the export's `Pcall`) applies unchanged. -/

set_option autoImplicit false

namespace IsaWitness.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- `FormAvoidsOkP` with the per-step writes half over lawful carriers. -/
def FormAvoidsOkPL (S : ∀ {α : Type}, State → Call α → Prop) (P : State → Prop)
    (inv : InventoryWitnesses) (ls : List Loc) (w : BitVec 32) : Prop :=
  ∀ d : DecodedForm inv, (classify inv w = some d ∨ ∃ see, classifyAbove inv see w = some d) →
    (∀ cs ∈ d.witness.spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real]
      (x : d.witness.spec.Fields),
      ProgSetsSat (fun _ fp => ∀ y ∈ fp, ∀ l ∈ ls, y.overlaps l = false) (cs.prog real x)) ∧
    ∀ k ∈ d.witness.effects.calls,
      ∃ ws, (CallFrames k ws ∨ CallOkUnder S P k ws) ∧ ∀ y ∈ ws, ∀ l ∈ ls, y.overlaps l = false

/-- **M1a (P5) statement**, E1 over lawful carriers: `CycleKeepsUserSplitP` with `FormAvoidsOkPL`.
`cfgLocs` does not occur in the body; it names the cycle frame the export proof uses
(`PDetermined Pcfg cfgLocs`). -/
def CycleKeepsUserSplitPL (canon : InventoryWitnesses)
    (S Scall : ∀ {α : Type}, State → Call α → Prop) (Pcfg Pcall : State → Prop)
    (cfgLocs avoidLocs : List Loc) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (t : State) (w : BitVec 32)
    (sF : State),
    S3HypFullG canon inv (seeReset s) c acc → CfgScope (seeReset s) →
    WitnessedRetry inv (seeReset s) c acc → S3RunScope real S inv (seeReset s) →
    S3RetryScope real S inv (seeReset s) →
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF →
    FormAvoidsOkPL Scall Pcall inv avoidLocs w → CycleReadyKept (seeReset s) →
    Pcfg (seeReset s) → UserCycle real inv s t → CycleReadyKept (seeReset t) ∧ Pcfg (seeReset t)

/-- Non-vacuity of `CycleKeepsUserSplitPL` at the card's `real`: as
`CycleKeepsUserSplitPWitness`, with `FormAvoidsOkPL`. -/
def CycleKeepsUserSplitPLWitness (real : Type) [SailReal real] (canon : InventoryWitnesses)
    (S Scall : ∀ {α : Type}, State → Call α → Prop) (Pcfg Pcall : State → Prop)
    (avoidLocs : List Loc) : Prop :=
  ∃ (inv : InventoryWitnesses) (s : State) (c : Translate.Cfg) (acc : AccessDescriptor)
    (w : BitVec 32) (sF : State),
    S3HypFullG canon inv (seeReset s) c acc ∧ CfgScope (seeReset s) ∧
    WitnessedRetry inv (seeReset s) c acc ∧ S3RunScope real S inv (seeReset s) ∧
    S3RetryScope real S inv (seeReset s) ∧
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF ∧
    FormAvoidsOkPL Scall Pcall inv avoidLocs w ∧ CycleReadyKept (seeReset s) ∧ Pcfg (seeReset s)

end IsaWitness.Std.Cycle
