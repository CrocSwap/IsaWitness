module
public import IsaWitness.Forms.Api
public import IsaWitness.Forms.Export.Raises

/-!
# IsaWitness.Forms.Export: the Forms instance (D852)

`Export.instance : Forms.Api.Instance Q V` over the Forms data table `Export.data`. The `FormValid`
fields that are proved for every form come from the per-form theorems (`Export.raiseKinds_ok`,
`Export.raises_ok`); the others are the fields of the class `Open Q V`, the state of the work
(D664): each is discharged here as its per-form proofs land, and leaves `Open`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
namespace IsaWitness.Forms
open IsaWitness.Std

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}

/-- The `FormValid` fields not yet proved per form (D852), over the Forms table. -/
class Open (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop) : Prop where
  encode_mask : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    ∀ x, d.encode x &&& f.mask = f.value
  encode_inj : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    Function.Injective d.encode
  encode_onto : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    ∀ w, w &&& f.mask = f.value → (∀ c ∈ f.reserved, w &&& c.1 ≠ c.2) → ∃ x, d.encode x = w
  sat : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    ∀ c ∈ d.cases, ∃ s : State, UserReady f s ∧ c.ctx.Holds s.regs
  covers : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    ∀ s : State, UserReady f s → ∃ c ∈ d.cases, c.ctx.Holds s.regs
  reads_ok : ∀ (f : Form) (d : FormData f), Export.data f = some d → d.AllProgs (·.Reads d.reads)
  lawful_fp : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    d.lawful = true → f.isFP = true
  step : ∀ (f : Form) (d : FormData f), Export.data f = some d → d.Step
  writes_ok : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    d.AllProgs (·.Writes d.writes)
  calls_ok : ∀ (f : Form) (d : FormData f), Export.data f = some d → d.AllProgs (·.Calls d.calls)
  choices_ok : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    d.AllProgs (·.ChoiceSites d.choices)
  invisible_sub : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    ∀ i ∈ d.invisible, i ∈ d.choices
  drawsSafe_ok : ∀ (f : Form) (d : FormData f), Export.data f = some d → d.AllProgs (·.DrawsSafe)
  callArgs_ok : ∀ (f : Form) (d : FormData f), Export.data f = some d →
    d.AllProgs (·.CallArgs Q (fun _ => True))
  viewQuiet_ok : ∀ (f : Form) (d : FormData f), Export.data f = some d → d.AllProgs V
  framesOk : ∀ (f : Form) (d : FormData f), Export.data f = some d → d.AllProgs (·.FramesOK)

/-- The Forms instance: the table `Export.data`, valid given the open fields. -/
def Export.instance [h : Open Q V] : Api.Instance Q V where
  data := Export.data
  valid f d hd :=
    { encode_mask := h.encode_mask f d hd
      encode_inj := h.encode_inj f d hd
      encode_onto := h.encode_onto f d hd
      sat := h.sat f d hd
      covers := h.covers f d hd
      reads_ok := h.reads_ok f d hd
      lawful_fp := h.lawful_fp f d hd
      step := h.step f d hd
      writes_ok := h.writes_ok f d hd
      calls_ok := h.calls_ok f d hd
      choices_ok := h.choices_ok f d hd
      raises_ok := Export.raises_ok f d hd
      raiseKinds_ok := Export.raiseKinds_ok f d hd
      invisible_sub := h.invisible_sub f d hd
      drawsSafe_ok := h.drawsSafe_ok f d hd
      callArgs_ok := h.callArgs_ok f d hd
      viewQuiet_ok := h.viewQuiet_ok f d hd
      framesOk := h.framesOk f d hd }

end IsaWitness.Forms
end
