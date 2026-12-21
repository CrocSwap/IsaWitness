/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Fetch.L3A.TreeWalkDefs
import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.TreeBacked
import IsaWitness.ModelIface.Arch.Fetch.Internal.L3A.ChainReadOnly
public import IsaWitness.ModelIface.Arch.Fetch.FetchWordCfg

/-!
# `ModelIface.Arch.Export.UserTree`: multi-leaf tree layouts, export face

Re-exports the multi-leaf 4 KiB table layouts (`L3A.TreeWalk`: every walk reads only listed tables
and lands on a listed leaf; `L3A.TreeBacked`: `DataMemoryBacked`), with `L3A.ChainReadOnly` and
`FetchWordCfg` (`cfgAt_sameVARange`), for waypoints built on them (`Waypoint.CardEntry*`).
-/
