/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
import IsaWitness.ModelIface.Core.P.Kit.UserView.ReadOk
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Reads
public section

/-! # IsaWitness.ModelIface.Core.Export.ModelFactsAdd

[X], D850: the instance of the additive `ModelFacts.Add.PairReads` class, from Core.P. In its own
namespace (as `Arch.Export.ArchFacts`, D821) so its auto-generated name cannot meet
`Core.Export.ModelFacts`'s root-level instances in Release. -/

namespace IsaWitness.Export.ModelFactsAdd

instance : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts where
  memRead_readCfg := @IsaWitness.Std.UserView.memRead_readCfg
  setX_reads := @IsaWitness.Std.LdstKit.setX_reads
  baseProg_reads := @IsaWitness.Std.LdstKit.baseProg_reads

end IsaWitness.Export.ModelFactsAdd
