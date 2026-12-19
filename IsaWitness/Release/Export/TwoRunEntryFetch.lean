/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SeeResetPair
import IsaWitness.ModelIface.Arch.Export.OutputWidth
import IsaWitness.ModelIface.Core.Export.ModelFacts

/-! Entry projection of the SEE-reset transport used in paired executions.
Apply independently to either state. No relation between the PCs is required. -/

public section
namespace IsaWitness.Release.Export.TwoRunEntryFetch
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView IsaWitness.Std.Cycle
open IsaWitness.ModelIface.Model IsaWitness.Release.TwoRun
set_option autoImplicit false

/-- Every configuration selected by the v1 model fits below the 56-bit threshold. -/
theorem outputWidth {s : State} {va : BitVec 64} {c : Cfg}
    (hc : cfgAt s va = some c) : c.oaBits < 56 :=
  Nat.lt_of_le_of_lt (IsaWitness.ModelIface.Arch.Export.OutputWidth.cfgAt_le_52 hc) (by decide)

/-- The caller supplies the actual pre-reset fetch and its translation scope.
Resetting SEE preserves both at the same PC. -/
theorem atEntry {s : State} {c : Cfg} {acc : AccessDescriptor}
    (fetch : ifetchAcc s = some acc) (scope : InScope s s.regs._PC acc c) :
    ∃ (c : Cfg) (acc : AccessDescriptor), ifetchAcc (seeReset s) = some acc ∧
    InScope (seeReset s) (seeReset s).regs._PC acc c ∧ c.oaBits < 56 :=
  ⟨c, acc, (ifetchAcc_seeReset s).trans fetch, inScope_seeReset scope, outputWidth scope.cfg⟩

end IsaWitness.Release.Export.TwoRunEntryFetch
end
