/-
lane-c DRAFT (D578): the data/Prop split of a form and its projection onto the signed `FormWitness`.
Built on the re-rooted signed text `IsaWitness.Base.Interface.FormSchema` (ModelIface F names;
draft, D582). No theorems (C7): definitions and structures only.
-/
module
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.ModelIface.Core.Interface.Model

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
namespace IsaWitness.Std
open IsaWitness.ModelIface

/-! ## NEW (D582): vocabulary for the two new validity fields (statements only) -/

/-- Every value draw (`choose`) the program makes is safe. (Verbatim v10
`Cycle.Kit.Step.Defs.RunOK2`.) -/
def Prog.DrawsSafe : Prog → Prop
  | .done => True
  | .setRegs _ _ k => Prog.DrawsSafe k
  | .bump _ k => Prog.DrawsSafe k
  | .skip _ k => Prog.DrawsSafe k
  | .peek _ k => ∀ v, Prog.DrawsSafe (k v)
  | .choose _ u k => u.Safe ∧ ∀ v, Prog.DrawsSafe (k v)
  | .test _ t e => Prog.DrawsSafe t ∧ Prog.DrawsSafe e
  | .call _ k => ∀ v, Prog.DrawsSafe (k v)
  | .raise _ => True

/-- Every call meets `Q` in every state the path can reach, where `G` is what the path has recorded
about the registers. (Verbatim v10 `Cycle.Kit.Step.Defs.RunOK2`.) -/
def Prog.CallArgs (Q : ∀ {α : Type}, State → Call α → Prop) : (Regs → Prop) → Prog → Prop
  | _, .done => True
  | G, .setRegs g _ k => Prog.CallArgs Q (fun r => ∃ s : State, G s.regs ∧ r = g s s.regs) k
  | G, .bump _ k => Prog.CallArgs Q G k
  | G, .skip _ k => Prog.CallArgs Q G k
  | G, .peek f k => ∀ v, Prog.CallArgs Q (fun r => G r ∧ f r = v) (k v)
  | G, .choose _ _ k => ∀ v, Prog.CallArgs Q G (k v)
  | G, .test c t e =>
      Prog.CallArgs Q (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = true) t ∧
        Prog.CallArgs Q (fun r => G r ∧ ∃ s : State, s.regs = r ∧ c s = false) e
  | G, .call c k => (∀ s, G s.regs → Q s (c s)) ∧
      ∀ v, Prog.CallArgs Q (fun r => ∃ s t, G s.regs ∧ (c s).run s = .ok v t ∧ t.regs = r) (k v)
  | _, .raise _ => True

/-! ## NEW (D578/D585): a form as data plus validity; the signed `FormWitness` is a projection -/

/-- A form's specification and effects, data only: no proof fields. The names are those of
`FormSpec` and `FormEffects`, so `toWitness` is projection. -/
structure FormData (form : Form) where
  Fields : Type
  encode : Fields → BitVec 32
  cases : List (Case Fields)
  reads : List Loc
  lawful : Bool
  writes : List Loc
  calls : List CallKind
  choices : List Nat
  raises : Bool
  /-- Precise: emitted by the generator, never the `RaiseKind.all` default. -/
  raiseKinds : List RaiseKind
  invisible : List Nat

/-- `StepTheorem`, stated over data (same body; `FormSpec.Step` of `toSpec` unfolds to it). -/
def FormData.Step {form : Form} (d : FormData form) : Prop :=
  if d.lawful then
    ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : d.Fields) (pc : Int)
      (s : State),
      UserReady form s → c.ctx.Holds s.regs →
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = (c.prog real x).run s
  else
    ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields) (pc : Int) (s : State),
      UserReady form s → c.ctx.Holds s.regs →
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = (c.prog real x).run s

/-- A per-case program fact, the shape every family lemma proves. -/
abbrev FormData.AllProgs {form : Form} (d : FormData form) (P : Prog → Prop) : Prop :=
  ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields), P (c.prog real x)

/-- Everything `FormWitness` demands of a `FormData`, plus three program facts for Cycle
(`drawsSafe_ok`, `callArgs_ok`, `viewQuiet_ok`; lane-c D578, cycle-design §4.2, D611). `Q` and `V`
are parameters because their definitions live in Cycle [F], above Base. -/
structure FormValid {form : Form} (d : FormData form) (Q : ∀ {α : Type}, State → Call α → Prop)
    (V : Prog → Prop) : Prop where
  encode_mask : ∀ x, d.encode x &&& form.mask = form.value
  encode_inj : Function.Injective d.encode
  encode_onto : ∀ w, w &&& form.mask = form.value → (∀ c ∈ form.reserved, w &&& c.1 ≠ c.2) →
    ∃ x, d.encode x = w
  sat : ∀ c ∈ d.cases, ∃ s : State, UserReady form s ∧ c.ctx.Holds s.regs
  covers : ∀ s : State, UserReady form s → ∃ c ∈ d.cases, c.ctx.Holds s.regs
  reads_ok : d.AllProgs (·.Reads d.reads)
  lawful_fp : d.lawful = true → form.isFP = true
  step : d.Step
  writes_ok : d.AllProgs (·.Writes d.writes)
  calls_ok : d.AllProgs (·.Calls d.calls)
  choices_ok : d.AllProgs (·.ChoiceSites d.choices)
  raises_ok : d.raises = false → d.AllProgs (·.NoRaise)
  raiseKinds_ok : d.AllProgs (·.Raises d.raiseKinds)
  invisible_sub : ∀ i ∈ d.invisible, i ∈ d.choices
  /-- NEW (D582; not in the signed text, needs Doug's OK): every draw is safe. -/
  drawsSafe_ok : d.AllProgs (·.DrawsSafe)
  /-- NEW (D582; not in the signed text, needs Doug's OK): every call meets `Q` (Forms.Api fixes
  `Q := ExcArgsOK`, Cycle [F] `IsaWitness.Cycle.S3.Calls`). -/
  callArgs_ok : d.AllProgs (·.CallArgs Q (fun _ => True))
  /-- NEW (D611; not in the signed text): every program meets `V` (Forms.Api fixes
  `V := (·.ViewQuietTS Exception.Iesb.entryReadLocs PartTakenTerm)`, Cycle [F]
  `IsaWitness.Cycle.S3.Calls`; census field 4). -/
  viewQuiet_ok : d.AllProgs V
  /-- NEW (D623 e, D651; replaces the signed `frames` field of `Prog.setRegs`): every register
  update restores its footprint. -/
  framesOk : d.AllProgs (·.FramesOK)

variable {form : Form} {d : FormData form} {Q : ∀ {α : Type}, State → Call α → Prop}
  {V : Prog → Prop}

/-- Projection onto the signed `FormSpec`. -/
def FormValid.toSpec (h : FormValid d Q V) : FormSpec form where
  Fields := d.Fields
  encode := d.encode
  encode_mask := h.encode_mask
  encode_inj := h.encode_inj
  encode_onto := h.encode_onto
  cases := d.cases
  sat := h.sat
  covers := h.covers
  reads := d.reads
  reads_ok := h.reads_ok
  lawful := d.lawful
  lawful_fp := h.lawful_fp

/-- Projection onto the signed `FormEffects`. -/
def FormValid.toEffects (h : FormValid d Q V) : FormEffects h.toSpec where
  writes := d.writes
  writes_ok := h.writes_ok
  calls := d.calls
  calls_ok := h.calls_ok
  choices := d.choices
  choices_ok := h.choices_ok
  raises := d.raises
  raises_ok := h.raises_ok
  raiseKinds := d.raiseKinds
  raiseKinds_ok := h.raiseKinds_ok
  invisible := d.invisible
  invisible_sub := h.invisible_sub

/-- Projection onto the signed `FormWitness`. No proof: the step field is `h.step`, unfolded. -/
def FormValid.toWitness (h : FormValid d Q V) : FormWitness form where
  spec := h.toSpec
  step := h.step
  effects := h.toEffects

end IsaWitness.Std
end
