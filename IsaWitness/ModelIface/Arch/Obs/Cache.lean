/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-!
# Cache-maintenance observation projection (v2.5)

A cache-op event carries the model's `CacheRecord`. `AArch64_DC` / `AArch64_IC__1` (and the AArch32
forms) start from
an oracle-drawn record and set only the fields their path uses (DRAW-LEAK,
census/draw-leak-summary.tsv). The scan is
path-insensitive, so the mask here is read from the model, by operation scope:

* set/way (`DC ... SW`): `setnum`, `waynum`, `level`, `cpas`, `shareability` are set;
* by address (`PoU`, `PoC`, `PoP`, `PoDP`): `vaddress`, `shareability`, `translated`,
`is_vmid_valid`,
  `is_asid_valid` are set; `vmid` / `asid` only when their valid flag is set; `paddress` and `cpas`
  only when
  `translated` (IC `PoU` without translation leaves both drawn);
* every other scope (`PoE`, `PoPA`, `ALLU`, `ALLUIS`): only the operation fields are kept.

`acctype`, `cacheop`, `opscope` and `cachetype` are set on every path. `regval` and `security` are
never kept. Keeping
fewer fields is always sound; the invariance lemmas need translation to be oracle-invariant (the
walk draws), so they
follow the L2 translation dead-draw facts.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Obs

omit hMF in
/-- The observable part of a cache-maintenance event. -/
structure CacheObs where
  acctype : AccessType
  cacheop : CacheOp
  opscope : CacheOpScope
  cachetype : CacheType
  shareability : Option Shareability
  setnum : Option Int
  waynum : Option Int
  level : Option Int
  vaddress : Option (BitVec 64)
  translated : Option Bool
  paddress : Option FullAddress
  cpas : Option CachePASpace
  vmid : Option (Option (BitVec 16))
  asid : Option (Option (BitVec 16))
  deriving BEq
omit hMF in
/-- The by-address scopes. -/
def scopeByAddress : CacheOpScope → Bool
  | .CacheOpScope_PoU | .CacheOpScope_PoC | .CacheOpScope_PoP | .CacheOpScope_PoDP => true
  | _ => false

omit hMF in
/-- Project a cache-op payload. For a by-address scope, `vmid` / `asid` are `some none` when their
  valid flag is clear. -/
def cacheObs (c : CacheRecord) : CacheObs :=
  let base : CacheObs :=
    { acctype := c.acctype, cacheop := c.cacheop, opscope := c.opscope, cachetype := c.cachetype,
      shareability := none, setnum := none, waynum := none, level := none, vaddress := none,
          translated := none,
      paddress := none, cpas := none, vmid := none, asid := none }
  match c.opscope with
  | .CacheOpScope_SetWay =>
    { base with shareability := some c.shareability, setnum := some c.setnum, waynum := some
                  c.waynum,
                level := some c.level, cpas := some c.cpas }
  | sc =>
    if scopeByAddress sc then
      { base with shareability := some c.shareability, vaddress := some c.vaddress, translated :=
                    some c.translated,
                  paddress := if c.translated then some c.paddress else none,
                  cpas := if c.translated then some c.cpas else none,
                  vmid := some (if c.is_vmid_valid then some c.vmid else none),
                  asid := some (if c.is_asid_valid then some c.asid else none) }
    else base

end IsaWitness.Std.Obs
