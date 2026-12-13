/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Table.CensusData

/-!
# [X] Forms census data export (D879)

Re-exports the pure data census theorems over `Forms.Export.data` for `Release` consumption
(C8/C14).
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Export.CensusData
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Exception
open IsaWitness.Forms.Table.CensusData

public section

theorem raiseKinds_partTaken_ok (f : Form) (d : FormData f) (hd : Export.data f = some d) :
    ∀ k ∈ d.raiseKinds, k ∈ ptKinds :=
  IsaWitness.Forms.Table.CensusData.raiseKinds_partTaken f d hd

theorem ls64_calls_ok (f : Form) (d : FormData f) (hd : Export.data f = some d) :
    ∀ k ∈ ls64Kinds, k ∈ d.calls → f ∈ ls64Forms :=
  IsaWitness.Forms.Table.CensusData.ls64_calls_ok f d hd

theorem callWrites_censusLocs_ok (f : Form) (d : FormData f) (hd : Export.data f = some d) :
    ∀ l ∈ callWrites d.calls, l ∈ censusCallLocs :=
  IsaWitness.Forms.Table.CensusData.callWrites_censusLocs f d hd

theorem censusWritesFp_disj_nodup_ok (f : Form) (d : FormData f) (hd : Export.data f = some d) :
    (censusWritesFpData d).Pairwise Exception.Disj ∧ (censusWritesFpData d).Nodup :=
  IsaWitness.Forms.Table.CensusData.censusWritesFp_disj_nodup f d hd

end

end IsaWitness.Forms.Export.CensusData
