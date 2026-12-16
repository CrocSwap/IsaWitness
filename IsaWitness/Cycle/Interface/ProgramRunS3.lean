/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Interface.ProgramRun
public import IsaWitness.Cycle.Interface.S3.Hyp
public import IsaWitness.Cycle.Interface.S4
public import IsaWitness.Arch.Interface.Facts

@[expose] public noncomputable section

/-! # Cycle.ProgramRunS3: foundational (statements only; D1746).

`CycleKeepsS3` is THE M1a (P5) statement. It supersedes `ProgramRun.CycleKeeps`, which cannot
be proved from its own hypotheses (l6-prove, D1746): the final state is tied to the cycle phases
only through S3's hypotheses and export premises, which a card holds at every cycle anyway to
apply S3. -/

set_option autoImplicit false

namespace IsaWitness.Std.Cycle
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle.Proof

/-- **M1a (P5) statement.** For the configuration-location list `cfgLocs` fixed by P5: under S3's
hypotheses (`S3HypFullG`) and export premises (`CfgAtControlLocal`, single-alternative
translation, `s4_fetchInstr_stmt`), a cycle whose fetched word's forms avoid `cfgLocs` keeps
`CycleReadyKept`. -/
def CycleKeepsS3 (cfgLocs : List Loc) : Prop :=
  ∀ (real : Type) [SailReal real] [SailReal.Laws real] (canon inv : InventoryWitnesses)
    (s : State) (c : Translate.Cfg) (acc : AccessDescriptor) (t : State) (w : BitVec 32)
    (sF : State),
    S3HypFullG canon inv s c acc → IsaWitness.Std.ArchFacts.CfgAtControlLocal →
    (∀ c mem acc va, (Translate.translate c mem acc va).residuals = [] →
      (Translate.translate c mem acc va).alts.length = 1) →
    s4_fetchInstr_stmt →
    __FetchInstr s.regs._PC s = .ok (.__A64, w) sF →
    FormAvoids inv cfgLocs w → CycleReadyKept s → InstrCycle real inv s t → CycleReadyKept t

end IsaWitness.Std.Cycle
