/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Maintenance.TlbiObs
public import IsaWitness.Cycle.Proof.User.Maintenance.TlbiVaObs
public import IsaWitness.Cycle.Proof.User.Maintenance.TlbiRangeProps
public import IsaWitness.Cycle.Proof.User.Maintenance.TlbDiscipline
public import IsaWitness.Cycle.Proof.User.Maintenance.MaintenanceEvents
public import IsaWitness.Cycle.Proof.User.Maintenance.CacheMaintEvents
public import IsaWitness.Cycle.Proof.User.Maintenance.CacheDescProps
public import IsaWitness.Cycle.Proof.User.Maintenance.SysCacheSummary

/-!
# [X] User Lane L2 M11 (`SysCache`) exports (D1149)

Exports `TlbiObs`, `TlbiVaObs`, `TlbiRangeProps`, `TlbDiscipline`, `MaintenanceEvents`,
`CacheMaintEvents`, `CacheDescProps`, and `SysCacheSummary`.
-/

namespace IsaWitness.Cycle.Export.UserSysCacheM11
open IsaWitness.Cycle.Proof.User.Maintenance
set_option autoImplicit false

public section
export IsaWitness.Cycle.Proof.User.Maintenance (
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

end IsaWitness.Cycle.Export.UserSysCacheM11
