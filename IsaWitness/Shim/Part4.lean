/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Tools.ShimFact
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
@[expose] public section

/-! D850: the v10 names of the additive `ModelFacts.Add.PairReads` fields (Arch Pair and LS64). -/

shim_fact IsaWitness.Shim.IsaWitness.Std.UserView.memRead_readCfg :=
  IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts.memRead_readCfg
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.setX_reads :=
  IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts.setX_reads
shim_fact IsaWitness.Shim.IsaWitness.Std.LdstKit.baseProg_reads :=
  IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts.baseProg_reads
