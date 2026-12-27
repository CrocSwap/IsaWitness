/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.D2049.SvebKit24Defs
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Chip.Interface.Discharge
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.L3A.ChainWalk
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.L3A.TreeBacked
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly
public import IsaWitness.ModelIface.Arch.Export.UserChainWalk
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Step.Export.MappedWitness
public import IsaWitness.ModelIface.Step.Export.UserDebugRegisters
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.Retry
public import IsaWitness.Release.Export.FormInventory
public import IsaWitness.Release.Export.TwoRunCardNoRetryG
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.D2049.RatCarrier
/-!
# `Release.Export.D2049.SvebKit24`: D2049 witnesses for `noSee_of_nonRaiser(G)` (D2189 P1)

A real non-SEE program error: the hinted conditional branch `BC.cond` (`Forms.Branch.BCCond`),
which is not a SEE raiser, run in its `FEAT_BTI = false` case at `W11.st`. W11's chip does not
implement `FEAT_HBC`, so the program sets SEE, takes the `FEAT_HBC` test's else branch and raises
`Error_Undefined` (an UNDEFINED, not a SEE). The form's witness is the inventory's own entry
(`fullInventory`, and `canon I0 hI0` for the generic statement via `SvebM1b.canon_eq_full`).
-/
@[expose] public noncomputable section
open IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.SveV1Closed
open IsaWitness.Release.Export.SvebM1b
set_option autoImplicit false

namespace IsaWitness.Release.Export.D2049.SvebKit24
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Forms.Impl
open IsaWitness.Release.Export.Retry

/-- `BC.cond`'s inventory entry is its form data's witness. -/
theorem fullInventory_bcCond : fullInventory Forms.Branch.BCCond.form =
    some (fullInstance.valid Forms.Branch.BCCond.form Forms.Branch.BCCond.data rfl).toWitness := by
  have eq : fullInstance.data Forms.Branch.BCCond.form = some Forms.Branch.BCCond.data := rfl
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory
  split
  · rename_i d' hd
    cases Option.some.inj (hd.symm.trans eq)
    rfl
  · rename_i hd
    rw [eq] at hd
    cases hd

/-- The `FEAT_BTI = false` case is one of `BC.cond`'s cases. -/
theorem caseOff_mem : IsaWitness.Std.EodCases.caseB Forms.Branch.BCCond.body
    Forms.Branch.BCCond.form.seeIndex [] false ∈
    (fullInstance.valid Forms.Branch.BCCond.form Forms.Branch.BCCond.data
      rfl).toWitness.spec.cases :=
  List.mem_cons_self

/-- `BC.cond` is not a SEE raiser. -/
theorem bcCond_notRaiser :
    Forms.Branch.BCCond.form ∉ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18 := by
  decide

end IsaWitness.Release.Export.D2049.SvebKit24
