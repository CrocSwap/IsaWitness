/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.CallNoSeeDefs
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import ArmFull.DefsP.T0_3
public import ArmFull.Fn.M0000
import IsaWitness.ModelIface.Step.Cycle.Internal.CallNoSee

public section
/-! # [X] `CallNoSee` export (D989)

Exports `ModelCallsNoSee` (D812 OPEN residual) and `primNoSee_call` (discharging
`SeeRetryInv.PrimNoSee` at `Release`) with zero `[F]` edits. -/
set_option autoImplicit false

namespace IsaWitness.Export.CallNoSee
open IsaWitness.Std

abbrev ModelCallsNoSee := IsaWitness.ModelIface.Step.CallNoSee.ModelCallsNoSee

theorem primNoSee_call (hM : ModelCallsNoSee) {α : Type} (c : Call α) (hq : c.kind ≠ .query)
    (s t : State) (e : ArmFull.exception) (h : c.run s = .error (.User e) t) :
    ArmFull.Functions.IsSEE e = false :=
  IsaWitness.ModelIface.Step.CallNoSee.primNoSee_call hM c hq s t e h

end IsaWitness.Export.CallNoSee
