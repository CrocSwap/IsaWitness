/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.L6.L2M11.TlbiObs
public import IsaWitness.Cycle.Proof.L6.L2M11.TlbiVaObs
public import IsaWitness.Cycle.Proof.L6.L2M11.TlbiRangeProps
public import IsaWitness.Cycle.Proof.L6.L2M11.TlbDiscipline
public import IsaWitness.Cycle.Proof.L6.L2M11.MaintenanceEvents
public import IsaWitness.Cycle.Proof.L6.L2M11.CacheMaintEvents
public import IsaWitness.Cycle.Proof.L6.L2M11.CacheDescProps
public import IsaWitness.Cycle.Proof.L6.L2M11.SysCacheSummary

/-!
# [X] L6 Lane L2 M11 (`SysCache`) exports (D1149)

Exports `TlbiObs`, `TlbiVaObs`, `TlbiRangeProps`, `TlbDiscipline`, `MaintenanceEvents`,
`CacheMaintEvents`, `CacheDescProps`, and `SysCacheSummary`.
-/

namespace IsaWitness.Cycle.Export.L6SysCacheM11
open IsaWitness.Cycle.Proof.L6.L2M11
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.L6.L2M11 (
  TlbiField tlbiDrawn TlbiObs keepIf tlbiObs
  vaRec vaRec_obs_indep vaa_obs_drawn_asid vmall_obs_drawn
  tlbiRangeVA_aligned tlbiRangeLen_pos asidCovers_none vaCovers_none armArchInv_all_covers
  archTlbBounded_repeat archTlbBounded_broadcast tlbTag_matches_refl
  tlbWalkRecord_paFor_add tlbiEvent_sameOp_refl tlbiEvent_sameOp_symm
  isMaintEvent resultStateM MaintFreeRun MaintFreeRun.of_events_eq
  MaintFreeRun.pure MaintFreeRun.throw MaintFreeRun.bind MaintFreeRun.ite
  isMemAccessEvent maint_disjoint_memAccess memAccess_not_maint maintList_no_memAccess
  isCacheMaintAccType isCacheMaintAccType_dc isCacheMaintAccType_ic
  cacheMaintAccType_ne_gpr cacheMaintAccType_ne_asimd cacheMaintAccType_ne_ifetch
  tlbiRange_wellFormed
)
end

end IsaWitness.Cycle.Export.L6SysCacheM11
