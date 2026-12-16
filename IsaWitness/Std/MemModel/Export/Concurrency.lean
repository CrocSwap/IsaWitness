/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Interface.RunMTX
public import IsaWitness.Std.MemModel.Interface.Seqlock
public import IsaWitness.Std.MemModel.Atomic
public import IsaWitness.Std.MemModel.SeqlockReader
public import IsaWitness.Std.MemModel.OrderConsistent
public import IsaWitness.Std.MemModel.SeqlockRun
public import IsaWitness.Std.MemModel.CatEmbed
public import IsaWitness.Std.MemModel.RunMTBarRestrict
public section
/-!
# Memory-model export: concurrency at cat level (Lane CO)

* Stage C2 (`Atomic`): `rmw_no_intervening`, `rmw_reads_co_pred` (atomicity of `rmw` pairs,
  covering load/store-exclusive pairs and LSE atomics).
* Stage C3 consumer (`SeqlockReader`): `seqlock_read_snapshot`.
* Witness support (`OrderConsistent`): `consistent_of_order` (consistency from a global order).
-/
