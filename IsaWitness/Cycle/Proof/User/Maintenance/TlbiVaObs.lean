/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Maintenance.TlbiVaRecord
public import IsaWitness.Cycle.Proof.User.Maintenance.TlbiObs
public import IsaWitness.Cycle.Proof.User.Effects.TlbiDecode

@[expose] public noncomputable section

/-! # User Lane L2 M11 (`SysCache`): `TlbiVaObs` — `TLBI VA` oracle-draw independence (D1149) -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Tlb

namespace IsaWitness.Cycle.Proof.User.Maintenance
set_option autoImplicit false

/-- `tlbiObs` of `vaRec` is completely independent of the three oracle-drawn fields. -/
theorem vaRec_obs_indep (ip ip' ea ea' tg tg' sec reg vmid lv attr xt) (sh : Shareability) :
    tlbiObs { rec' := vaRec ip ea tg sec reg vmid lv attr xt, shareability := sh } =
      tlbiObs { rec' := vaRec ip' ea' tg' sec reg vmid lv attr xt, shareability := sh } := by
  simp only [tlbiObs, vaRec, tlbiDrawn, keepIf]
  simp [List.mem_cons]

/-- `TLBI VAA` observation also drops `asid`, `ipaspace`, `end_address_name`, and `tg`. -/
theorem vaa_obs_drawn_asid (i : TLBIInfo)
    (hop : i.rec'.op = .TLBIOp_VAA) (h64 : i.rec'.from_aarch64 = true) :
    (tlbiObs i).asid = none ∧ (tlbiObs i).ipaspace = none ∧
    (tlbiObs i).end_address_name = none ∧ (tlbiObs i).tg = none := by
  simp [tlbiObs, hop, h64, tlbiDrawn, keepIf]

/-- `TLBI VMALL` observation drops `asid`, `address`, `ipaspace`, `end_address_name`, `tg`. -/
theorem vmall_obs_drawn (i : TLBIInfo)
    (hop : i.rec'.op = .TLBIOp_VMALL) (h64 : i.rec'.from_aarch64 = true) :
    (tlbiObs i).asid = none ∧ (tlbiObs i).address = none ∧ (tlbiObs i).ipaspace = none := by
  simp [tlbiObs, hop, h64, tlbiDrawn, keepIf]

end IsaWitness.Cycle.Proof.User.Maintenance
