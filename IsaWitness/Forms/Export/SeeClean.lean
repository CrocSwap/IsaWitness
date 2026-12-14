/- SPDX-License-Identifier: Apache-2.0 -/
module

public import IsaWitness.Forms.Table.SeeCleanRaisers

/-!
# [X] Forms SEE-clean export (D989)

Exports for `Release` consumption (C8/C14, zero `[F]` edits):
- `all_noQuery`: every form in `fullData` avoids `CallKind.query`.
- `nonRaiser_raiseKinds_seeFree`: every form outside `seeRaiserForms18` has
  `raiseKinds ⊆ seeFreeKinds`.
- `fullData_raisers_seeClean`: all 18 forms in `seeRaiserForms18` satisfy `ProgSeeClean`.
Together these discharge `SeeRetryInv.CanonSeeClean` for all 785/785 forms in `fullData`.
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Export.SeeClean
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Table.SeeCleanData
open IsaWitness.Forms.Table.SeeCleanRaisers

public section

abbrev seeRaiserForms18 := IsaWitness.Forms.Table.SeeCleanData.seeRaiserForms18
abbrev seeFreeKinds := IsaWitness.Forms.Table.SeeCleanData.seeFreeKinds
abbrev ProgNoSee := IsaWitness.Forms.Table.SeeCleanRaisers.ProgNoSee
abbrev ProgSeeClean := IsaWitness.Forms.Table.SeeCleanRaisers.ProgSeeClean

theorem nonRaiser_raiseKinds_seeFree (f : Form) (d : FormData f) (hd : fullData f = some d)
    (hNR : f ∉ seeRaiserForms18) : ∀ k ∈ d.raiseKinds, k ∈ seeFreeKinds :=
  IsaWitness.Forms.Table.SeeCleanData.nonRaiser_raiseKinds_seeFree f d hd hNR

theorem all_noQuery (f : Form) (d : FormData f) (hd : fullData f = some d) :
    CallKind.query ∉ d.calls :=
  IsaWitness.Forms.Table.SeeCleanData.all_noQuery f d hd

theorem fullData_raisers_seeClean (f : Form) (d : FormData f)
    (hR : f ∈ seeRaiserForms18) (hd : fullData f = some d) :
    d.AllProgs ProgSeeClean :=
  IsaWitness.Forms.Table.SeeCleanRaisers.fullData_raisers_seeClean f d hR hd

end

end IsaWitness.Forms.Export.SeeClean
