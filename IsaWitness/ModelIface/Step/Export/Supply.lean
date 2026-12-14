/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
import IsaWitness.ModelIface.Step.Supply.Arch.Memory.Defs.MemPlanStmt
import IsaWitness.ModelIface.Step.Supply.Arch.Memory.Internal.StoreLocal
import IsaWitness.ModelIface.Step.Supply.Arch.Translate.Internal.Draws
import IsaWitness.ModelIface.Step.Supply.Arch.Translate.Internal.Run
import IsaWitness.ModelIface.Step.Supply.Base.Decode.LdstRouting.Defs
import IsaWitness.ModelIface.Step.Supply.Base.Decode.SimdRouting
import IsaWitness.ModelIface.Step.Supply.Base.Regs.SP
import IsaWitness.ModelIface.Step.Supply.Forms.ScalarFP.Exception.Defs
import IsaWitness.ModelIface.Step.Supply.Kit.BtiEffects
import IsaWitness.ModelIface.Step.Supply.Kit.FeatureGate
import IsaWitness.ModelIface.Step.Supply.Kit.LoadStore.Ordered
import IsaWitness.ModelIface.Step.Supply.Kit.LoadStore.SIMDFP
import IsaWitness.ModelIface.Step.Supply.Kit.LoadStore.SIMDSingleStructure.Defs
import IsaWitness.ModelIface.Step.Supply.Kit.Memory.Internal.AccDescASIMD
import IsaWitness.ModelIface.Step.Supply.Kit.ReadyBtiStep
import IsaWitness.ModelIface.Step.Supply.Kit.SimdReg
import IsaWitness.ModelIface.Step.Supply.Model.Agree
import IsaWitness.ModelIface.Step.Supply.Model.AlwaysErr
import IsaWitness.ModelIface.Step.Supply.Model.BtiStep
import IsaWitness.ModelIface.Step.Supply.Model.EndOfDecode
import IsaWitness.ModelIface.Step.Supply.Model.SimdAccess

public section

/-! [X] (D904) Reachability anchor for `ModelIface.Step.Supply.*` helper modules used by
Step Half-A/B proofs. Imported only by Release (C8). -/
set_option autoImplicit false

namespace IsaWitness.Export.StepSupply

theorem ready : True := trivial

end IsaWitness.Export.StepSupply
