/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.CallNoSeeDefs
import IsaWitness.ModelIface.Step.Cycle.Internal.CallNoSee
import IsaWitness.ModelIface.Step.Cycle.Internal.ModelCallsNoSee

/-! [X] (D812 / D998): closed `ModelCallsNoSee` witness matching `Step.CallNoSee`. -/

public section
namespace IsaWitness.ModelIface.Step.Export.ModelCallsNoSee
set_option autoImplicit false

theorem modelCallsNoSee : IsaWitness.ModelIface.Step.CallNoSee.ModelCallsNoSee :=
  IsaWitness.ModelIface.Step.CallNoSee.modelCallsNoSee

end IsaWitness.ModelIface.Step.Export.ModelCallsNoSee
