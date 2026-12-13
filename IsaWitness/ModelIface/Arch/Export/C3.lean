/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Arch.Interface.Facts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.Basic
import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Flags
import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Shared
import IsaWitness.ModelIface.Arch.Translate.ArchFactsProof.C3Read

public section

/-! [X] (D780, Release input) Three of the signed C3 arch facts, stated by their Arch [F] Props
(`IsaWitness.Arch.Interface.Facts`) and proved by the landed private ModelIface proofs
(`Arch.Translate.ArchFactsProof.{Basic, C3Flags, C3Shared}`), over the `ModelFacts.ForArch` class
that those proofs take; Release supplies the instance from `Core.Export.ModelFacts`. Imported only
by Release (C8). -/
set_option autoImplicit false

namespace IsaWitness.Export.C3
variable [IsaWitness.ModelIface.ModelFacts.ForArch]

theorem walkUpdateIsFlags : IsaWitness.Std.ArchFacts.WalkUpdateIsFlags :=
  IsaWitness.Std.ArchFacts.walkUpdateIsFlags

theorem updateBytesFrame : IsaWitness.Std.ArchFacts.UpdateBytesFrame :=
  IsaWitness.Std.ArchFacts.updateBytesFrame

theorem cfgAtSharedWalkControls : IsaWitness.Std.ArchFacts.CfgAtSharedWalkControls :=
  IsaWitness.Std.ArchFacts.cfgAtSharedWalkControls

theorem walkUpdatePreservesEl0Read [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts] :
    IsaWitness.Std.ArchFacts.WalkUpdatePreservesEl0Read :=
  IsaWitness.Std.ArchFacts.walkUpdatePreservesEl0Read_of cfgAtSharedWalkControls

end IsaWitness.Export.C3
