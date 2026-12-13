/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Reads
@[expose] public section

/-!
# IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads

[F], D850 (additive per D785/D821): the Core.P theorems that the Arch Pair and LS64 cones cite and
that no ModelFacts class restates. The generated ModelFacts classes are frozen, so these get a class
of their own; statements verbatim from `Core.P.Kit.UserView.ReadOk.Part0` (`memRead_readCfg`, a
`source_success_projection_frame`) and `Core.P.Kit.LoadStore.Reads`. The instance is in
`Core.Export.ModelFactsAdd`.
-/

/-- Core.P facts for the Arch Pair and LS64 cones (verbatim statements). -/
class IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts : Prop where
  memRead_readCfg : ∀ (va : BitVec 64) (size : Nat) (acc : ArmFull.AccessDescriptor),
      IsaWitness.Std.Kit.Core.SuccessFrame.Preserves IsaWitness.Std.UserView.readCfg
        (ArmFull.Functions.Mem_read va size acc)
  setX_reads : ∀ (d : BitVec 5) (v : BitVec 64) {k : IsaWitness.Std.Prog},
      IsaWitness.Std.Prog.Reads IsaWitness.Std.LdstKit.ldstReads k →
        IsaWitness.Std.Prog.Reads IsaWitness.Std.LdstKit.ldstReads
          (IsaWitness.Std.LdstKit.setX d v k)
  baseProg_reads : ∀ (Rn : BitVec 5) {k : BitVec 64 → IsaWitness.Std.Prog},
      (∀ (v : BitVec 64), IsaWitness.Std.Prog.Reads IsaWitness.Std.LdstKit.ldstReads (k v)) →
        IsaWitness.Std.Prog.Reads IsaWitness.Std.LdstKit.ldstReads
          (IsaWitness.Std.LdstKit.baseProg Rn k)
