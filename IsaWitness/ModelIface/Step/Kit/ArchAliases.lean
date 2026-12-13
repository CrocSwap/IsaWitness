/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.Defs.StepExports
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.BigEndian.Defs

/-! v10 spellings of Arch names Step cites, as aliases (export, no new declarations) of the landed
  constants:
Arch StepExports (runtime-arch) and, for bigEndState, the Core constant ArchFacts frames are
  stated over. -/

@[expose] public section

namespace IsaWitness.Std.LdstKit
export IsaWitness.Std.LdstKit.BigEnd (bigEndState)
end IsaWitness.Std.LdstKit

namespace IsaWitness.Std.Mem.CallFootprintCore
export IsaWitness.Std.ArchExport.Mem.CallFootprintCore (allPStateLocs)
end IsaWitness.Std.Mem.CallFootprintCore

namespace IsaWitness.Std.Mem.Store
export IsaWitness.Std.ArchExport.Mem.Store (PlanOk transferAtomic)
end IsaWitness.Std.Mem.Store
