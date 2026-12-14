/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.S3ReachEsb
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
import IsaWitness.ModelIface.Arch.Fetch.Internal.S3ReachEsb

public section
/-! [X] (D899): closed Arch-layer `ReachExec` ESB transport for `Step.S3ReachEsb`. -/
set_option autoImplicit false

namespace IsaWitness.Export.ArchS3ReachEsb
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]

instance : IsaWitness.ModelIface.Arch.S3ReachEsb.Facts where
  reachExec_esb_eq := IsaWitness.ModelIface.Arch.S3ReachEsb.reachExec_esb_eq_pf
  reachFetch_s4_rel := IsaWitness.ModelIface.Arch.S3ReachEsb.reachFetch_s4_rel_pf
  reachExec_dczid_eq := IsaWitness.ModelIface.Arch.S3ReachEsb.reachExec_dczid_eq_pf

end IsaWitness.Export.ArchS3ReachEsb
