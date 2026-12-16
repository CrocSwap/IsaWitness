/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormSchema

public section
/-! [X] Purity of the `AccessDescriptor` model generator, for cards (burn-3 LOW 11:15Z: a narrow
export in place of the `Forms.Kit.Draws.Rules` card-interface row). Same `rfl` proof as
`Forms.Kit.Draws.Rules.pure_AccessDescriptor`. -/
set_option autoImplicit false

namespace IsaWitness.Release.Export.DrawsPure
open IsaWitness.Std IsaWitness.ModelIface

theorem pure_AccessDescriptor : (Undef.model .AccessDescriptor).Pure := fun _ _ => ⟨_, rfl⟩

end IsaWitness.Release.Export.DrawsPure
