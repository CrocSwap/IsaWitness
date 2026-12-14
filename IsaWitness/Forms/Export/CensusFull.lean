/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Table.SeeCleanData
public import IsaWitness.Forms.Table.CensusFullData
public import IsaWitness.Forms.Table.CensusWrites

/-!
# [X] Full 785-form `census_enc_v2` discharge export (D1009)

Exports the three `Forms.Api.Instance` obligations required by `Cycle.Export.S3.census_of_instance`
over all 785 forms in `Forms.Table.SeeCleanData.fullData` (definitionally equal to
`Forms.Export.Inventory.fullData` at `Release`):
- `fullData_censusFpOK`
- `fullData_raiseKinds_partTaken`
- `fullData_ls64_calls_ok`
-/

set_option autoImplicit false
namespace IsaWitness.Forms.Export.CensusFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Forms.Table.SeeCleanData
open IsaWitness.Forms.Table.CensusFullData
open IsaWitness.Forms.Table.CensusWrites

public section

theorem fullData_raiseKinds_partTaken (f : Form) (d : FormData f)
    (hd : fullData f = some d) :
    ∀ k ∈ d.raiseKinds,
      k ∈ ([.undefined, .see, .exceptionTaken, .unpredictable] : List RaiseKind) :=
  Forms.Table.CensusFullData.fullData_raiseKinds_partTaken f d hd

theorem fullData_ls64_calls_ok (f : Form) (d : FormData f)
    (hd : fullData f = some d) :
    ∀ k ∈ ([CallKind.load64B, .store64B, .store64BRet] : List CallKind),
      k ∈ d.calls → f ∈ ls64Forms :=
  Forms.Table.CensusFullData.fullData_ls64_calls_ok f d hd

theorem fullData_censusFpOK
    {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
    (f : Form) (d : FormData f) (hd : fullData f = some d)
    (hv : FormValid d Q V) :
    CensusFpOK hv.toWitness := by
  have hCall : ∀ l ∈ callWrites hv.toWitness.effects.calls, l ∈ censusCallLocs :=
    fullData_callWrites_censusLocs f d hd
  have ⟨hDisj, hNodup⟩ :
      (censusWritesFp hv.toWitness).Pairwise Exception.Disj ∧
      (censusWritesFp hv.toWitness).Nodup :=
    fullData_censusWritesFp_disj_nodup f d hd
  refine ⟨?_, hCall, censusDedup hCall hDisj hNodup, hDisj, hNodup⟩
  rcases fullData_census_writes f d hd with hS3 | ⟨hC, hBtt⟩
  · intro real _ _ cs hcs fields
    exact censusSets_of_s3DataLocs (hv.writes_ok cs hcs real fields) (hS3 cs hcs real fields)
  · intro real _ _ cs hcs fields
    exact censusSets_of_branch (hv.writes_ok cs hcs real fields) (hC cs hcs real fields)
      (hBtt cs hcs real fields)

end
end IsaWitness.Forms.Export.CensusFull
