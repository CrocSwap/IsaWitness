/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.AccDescAtomicOp
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.LoadStoreKits
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.LoadStoreFrames
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairBigEndCfg
import IsaWitness.ModelIface.Core.P.Kit.UserView.ReadOk
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Reads
import IsaWitness.ModelIface.Core.P.Kit.LoadStore.Ordered
import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.AccDescAtomicEL0
import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.Atomic
import IsaWitness.ModelIface.Core.P.Kit.Memory.Internal.Exclusive
import IsaWitness.ModelIface.Core.P.MemCallAcc.authD_ok_readCfg
import IsaWitness.ModelIface.Core.P.MemCallAcc.memAtomic128_bigEndCfg
import IsaWitness.ModelIface.Core.P.MemCallAcc.setExcl_bigEndCfg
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

instance : IsaWitness.ModelIface.ModelFacts.Add.LoadStoreKits.Facts where
  createAccDescAcqRel_run := @IsaWitness.Std.Mem.createAccDescAcqRel_run
  createAccDescLOR_run := @IsaWitness.Std.Mem.createAccDescLOR_run
  createAccDescLDAcqPC_run := @IsaWitness.Std.Mem.createAccDescLDAcqPC_run
  speExtendedTail_run := @IsaWitness.Std.LdstKit.speExtendedTail_run
  orderedLoad_run := @IsaWitness.Std.LdstKit.orderedLoad_run
  orderedStore_run := @IsaWitness.Std.LdstKit.orderedStore_run
  rcpcLoad_run := @IsaWitness.Std.LdstKit.rcpcLoad_run
  casSingle_run := @IsaWitness.Std.LdstKit.casSingle_run
  swpSingle_run := @IsaWitness.Std.LdstKit.swpSingle_run
  speSetDataVATail_run := @IsaWitness.Std.LdstKit.speSetDataVATail_run
  exclLoadSingle_run := @IsaWitness.Std.LdstKit.exclLoadSingle_run
  exclBaseProg_run := @IsaWitness.Std.LdstKit.exclBaseProg_run

instance : IsaWitness.ModelIface.ModelFacts.Add.LoadStoreFrames.Facts where
  authDA_ok_readCfg := @IsaWitness.ModelIface.Core.P.MemCallAcc.authDA_ok_readCfg
  authDB_ok_readCfg := @IsaWitness.ModelIface.Core.P.MemCallAcc.authDB_ok_readCfg

instance : IsaWitness.ModelIface.ModelFacts.Add.PairBigEndCfg.Facts where
  memAtomic128_bigEndCfg := @IsaWitness.ModelIface.Core.P.MemCallAcc.memAtomic128_bigEndCfg
  setExcl_bigEndCfg := @IsaWitness.ModelIface.Core.P.MemCallAcc.setExcl_bigEndCfg

end IsaWitness.Export.ModelFactsAdd
