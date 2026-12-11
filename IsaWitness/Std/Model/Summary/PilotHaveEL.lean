module
public import IsaWitness.Std.Model.Summary.Gen
import all IsaWitness.Std.Model.Summary.Gen
import all IsaWitness.Std.Model.Summary.Laws
import all IsaWitness.Std.Model.Summary.Laws.Core
/-!
# S2 pilot 1: `HaveEL`

The generator's per-function lemmas for `HaveEL` and its callees, and the signed Phase-0 pilot statement
`pilot_HaveEL` (statement text identical to `docs/armcert/l1-summary-phase0-statements.signed.lean.txt`),
proved from the generated lemma: the generated summary of `HaveEL` is `Summary.bot`.
-/

public section

open IsaWitness.Std IsaWitness.Std.SummaryPhase0 IsaWitness.Std.SummaryPhase0.Gen

set_option Elab.async false

#sum_gen ArmFull.Functions.HaveEL

namespace IsaWitness.Std.SummaryPhase0

open IsaWitness.Std.Kit.Closure

/-- Pilot 1 (trivial): `HaveEL` only reads registers and branches. Expected `σ = Summary.bot`, which is
stated here outright. -/
theorem pilot_HaveEL : prop_stmt% @ArmFull.Functions.HaveEL (@RespectsP Summary.bot) :=
  IsaWitness.Std.SummaryAuto.ok.ArmFull.Functions.HaveEL

end IsaWitness.Std.SummaryPhase0
