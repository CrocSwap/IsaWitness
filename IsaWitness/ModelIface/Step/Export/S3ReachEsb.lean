/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3ReachEsb
public import IsaWitness.ModelIface.Step.Shims
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
public import IsaWitness.ModelIface.Arch.Interface.S3ReachEsb
import IsaWitness.ModelIface.Step.Cycle.Internal.S3ReachEsbStep

public section
/-! [X] (D899): closed Step-layer `ReachExec` ESB transport for `Cycle.Proof.S3V2.EsbRunR`. -/
set_option autoImplicit false

namespace IsaWitness.Export.S3ReachEsb
variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
  [IsaWitness.ModelIface.Arch.S3ReachEsb.Facts]

instance : IsaWitness.ModelIface.Step.S3ReachEsb.Facts where
  reachExec_esb_word := IsaWitness.ModelIface.Step.S3ReachEsb.reachExec_esb_word_pf

end IsaWitness.Export.S3ReachEsb
