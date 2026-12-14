/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.AccDescAtomicOp
import IsaWitness.ModelIface.Core.P.Kit.UserView.ReadOk
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Reads
import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescAtomicEL0
public section

/-! # IsaWitness.ModelIface.Core.Export.ModelFactsAdd

[X], D850: instances of the additive `ModelFacts.Add.*` classes, from Core.P. In its own
namespace (as `Arch.Export.ArchFacts`, D821) so its auto-generated names cannot meet
root-level instances of `Core.Export.ModelFacts` in Release. -/

namespace IsaWitness.Export.ModelFactsAdd

instance : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts where
  memRead_readCfg := @IsaWitness.Std.UserView.memRead_readCfg
  setX_reads := @IsaWitness.Std.LdstKit.setX_reads
  baseProg_reads := @IsaWitness.Std.LdstKit.baseProg_reads

instance : IsaWitness.ModelIface.ModelFacts.Add.AccDescAtomicOp.Facts where
  createAccDescAtomicOp_run := @IsaWitness.Std.Mem.createAccDescAtomicOp_run

end IsaWitness.Export.ModelFactsAdd
