module
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.Base.Interface.Classify
public import IsaWitness.Forms.Family

/-!
# IsaWitness.Forms.Api ([F], ct-1, D578/D585/D697)

The whole foundational interface of Forms. Definitions only, no theorems (C7). Form data and
programs are private to Forms (D585): consumers see `FormData` abstractly and use `FormValid`
facts. `Forms.Export` supplies one `Instance` (the [X] theorem); every other namespace states its
results over a variable `I : Forms.Api.Instance Q V` (D697: Step cites `I.valid f d h` and its
fields `step`, `calls_ok`, `framesOk`, …; no separate StepFacts class, D699). `Family` and
`familyOf` (generated, `Forms.Family`) index per-class theorems.
-/

@[expose] public section
set_option autoImplicit false
namespace IsaWitness.Forms.Api
open IsaWitness.Std

/-- A form table with its validity. `Q`/`V` are Cycles call and view predicates (FormValid). -/
structure Instance (Q : ∀ {α : Type}, State → Call α → Prop) (V : Prog → Prop) where
  data : (f : Form) → Option (FormData f)
  valid : ∀ f d, data f = some d → FormValid d Q V

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}

/-- The forms the table covers. -/
def Instance.supported (I : Instance Q V) (f : Form) : Bool := (I.data f).isSome

/-- The table as a list over Base's `Cycle.allForms`. -/
def Instance.supportedForms (I : Instance Q V) : List Form := Cycle.allForms.filter I.supported

/-- The signed inventory of an instance: `FormValid.toWitness` on each entry (projection only). -/
def Instance.inventory (I : Instance Q V) : (f : Form) → Option (FormWitness f) := fun f =>
  match h : I.data f with
  | some d => some (I.valid f d h).toWitness
  | none => none

end IsaWitness.Forms.Api
