/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.S3ReachCfg
import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachCfg

public section
/-! [X] (D899): exports `ModelIface.Arch.S3ReachCfg.Facts` (closed instance). -/
set_option autoImplicit false

namespace IsaWitness.Export.S3ReachCfg

instance facts : IsaWitness.ModelIface.Arch.S3ReachCfg.Facts where
  reachExec_mdscr_pmu := IsaWitness.ModelIface.Arch.S3ReachCfg.reachExec_mdscr_pmu_pf

end IsaWitness.Export.S3ReachCfg
