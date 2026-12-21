/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.OpenIgp
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
import IsaWitness.ModelIface.Arch.Translate.Internal.PropsFault
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcScope
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcLoop
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcS1
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcPerms
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcAlignment
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.DcAlt
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopFull
import IsaWitness.ModelIface.Arch.Translate.Internal.L2.TopAddr
public import IsaWitness.ModelIface.Arch.Origins.CacheWalkLogged

/-! # User Lane L3B (`M7`): `CacheWalkUpdate` — exact logged cache walk update (Row 182) -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hIgp : IsaWitness.ModelIface.Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts]
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
set_option linter.unusedSectionVars false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate.Loop.StageLoopBodies

namespace IsaWitness.ModelIface.Arch.Export.UserCacheWalkUpdate

/-- **D1167 `CacheWalkUpdate` (Row 182)**: extract the exact memory change of the real
`AArch64_TranslateAddress` cache walk under `DcScope` into at most one optional `LeafUpdate`
(`u.mem = applyUpdate c.ee s.mem up`) directly from `DcScope` (with no `S3DcTranslate.Facts`
assumption), showing that the appended event delta `evs` logs the exact walk descriptor reads and
optional descriptor CAS read+write (`memAccesses evs = accessesOf R up`), and when `up = some lu`,
`lu.addr` lies in `R.reads` and both `(false, lu.addr, 8)` and `(true, lu.addr, 8)` appear in
`memAccesses evs`. -/
public theorem cache_walk_update_logged {s : State} {va : BitVec 64}
    {acc : AccessDescriptor} {c : Cfg} (I : DcScope s va acc c) (size : Int) :
    let R := translate c (memOf s) (accessOf acc true) va
    ∃ ad u, AArch64_TranslateAddress va acc true size s = .ok ad u ∧
      ∃ o up evs, Agrees s va acc c o ad ∧ u.regs = s.regs ∧
        u.mem = applyUpdate c.ee s.mem up ∧ u.tags = s.tags ∧
        u.events.toList = s.events.toList ++ evs ∧
        (u.events.extract s.events.size u.events.size).toList = evs ∧
        memAccesses evs = accessesOf R up ∧
        DcEvidence c (memOf s) acc va o up ∧
        (∀ lu, up = some lu →
          lu.addr ∈ R.reads ∧
          (false, lu.addr, 8) ∈ memAccesses evs ∧
          (true, lu.addr, 8) ∈ memAccesses evs) :=
  IsaWitness.ModelIface.Arch.Origins.CacheWalkLogged.cache_walk_update_logged I size

end IsaWitness.ModelIface.Arch.Export.UserCacheWalkUpdate
