/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export
public import IsaWitness.ModelIface.Decode.Export.FormsStepSveCntd
public import IsaWitness.ModelIface.Core.Export.ModelFacts

/-!
# `Release.FormsStep.SveCntd`: `FormData.Step` for `CNTD_R_S__` (D1078)
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option maxRecDepth 8192

open IsaWitness.Forms.Impl
open IsaWitness.Export.FormsStep.SveCntd

namespace IsaWitness.Release.FormsStep.SveCntd

private theorem bti_cases_split {F : Type} {body : Bool → F → IsaWitness.Std.Prog}
    {see : Int} {occs : List Nat} {c : IsaWitness.Std.Case F}
    {r : IsaWitness.ModelIface.Model.Regs}
    (hc : c ∈ EodCases.cases body see occs) (hctx : c.ctx.Holds r) :
    (c = EodCases.caseB body see occs false ∧
      IsaWitness.Std.featureAt r .FEAT_BTI = false) ∨
    (c = EodCases.caseB body see occs true ∧
      IsaWitness.Std.featureAt r .FEAT_BTI = true) := by
  rcases List.mem_cons.1 hc with rfl | hc
  · left; exact ⟨rfl, by simpa [IsaWitness.Std.Atom.holds] using hctx _ (List.Mem.head _)⟩
  rcases List.mem_cons.1 hc with rfl | hc
  · right; exact ⟨rfl, by simpa [IsaWitness.Std.Atom.holds] using hctx _ (List.Mem.head _)⟩
  cases hc

private theorem body_eq (bti : Bool) (x : Forms.Sve.Cntd.Fields) :
    IsaWitness.ModelIface.Decode.FormsStep.SveCntd.body bti x.imm4 x.pattern x.rd =
      Forms.Sve.Cntd.body bti x := rfl

public theorem step_cntd_form : Forms.Sve.Cntd.data.Step := by
  dsimp only [IsaWitness.Std.FormData.Step]
  intro c hc real _ x pc s ready hctx
  rcases bti_cases_split hc hctx with ⟨rfl, hb⟩ | ⟨rfl, hb⟩ <;> (
    exact step_cntd x.imm4 x.pattern x.rd pc s _ ready hb
      (IsaWitness.Forms.Export.encode_mask _ _ rfl x))

end IsaWitness.Release.FormsStep.SveCntd
