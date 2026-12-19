/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.InstrCycle
public import IsaWitness.Cycle.Interface.SeeReset
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S3.V2

@[expose] public noncomputable section

set_option autoImplicit false

namespace IsaWitness.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- One user instruction step: an `.instr` cycle (no exception, ends at EL0) from `seeReset s`. -/
def UserCycle (real : Type) [SailReal real] (inv : InventoryWitnesses) (s t : State) : Prop :=
  InstrCycle real inv (seeReset s) t

/-- **M1a (P5) statement over the user step.** Under the hypotheses a card passes to S3 for this
cycle, at the SEE-reset state, a cycle whose fetched word's forms avoid `cfgLocs` keeps
`CycleReadyKept` at the next SEE-reset state. -/
def CycleKeepsUser (canon : InventoryWitnesses) (S : ∀ {α : Type}, State → Call α → Prop)
    (cfgLocs : List Loc) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (inv : InventoryWitnesses)
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (t : State) (w : BitVec 32)
    (sF : State),
    S3HypFullG canon inv (seeReset s) c acc → CfgScope (seeReset s) →
    WitnessedRetry inv (seeReset s) c acc → S3RunScope real S inv (seeReset s) →
    __FetchInstr (seeReset s).regs._PC (seeReset s) = .ok (.__A64, w) sF →
    FormAvoids inv cfgLocs w → CycleReadyKept (seeReset s) → UserCycle real inv s t →
    CycleReadyKept (seeReset t)

end IsaWitness.Std.Cycle
