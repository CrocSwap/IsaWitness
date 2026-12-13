/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Frame.Internal.LatchedCycleBtt
public import IsaWitness.ModelIface.Step.Cycle.Internal.ThisInstrA64
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.BtiNoME
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false

/-- One form with the operand-specific source prerequisites for its exact decoder. -/
structure BranchDecodeForm (context : State → Prop) where
  form : Form
  fields : Type
  encode : fields → BitVec 32
  cfg : fields → State → Prop
  keeps : ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : fields) (s : State),
    UserReady form s → StepReady s → ThisInstrA64 s.regs → context s → cfg x s →
    KeepsBtt (__DecodeExecute (real := real) .__A64 (encode x)) s

/-- Exact BTI entry for the decoder prefix and instruction latched at EL0. -/
abbrev BranchBtiScope (context : State → Prop) : Prop :=
  ∀ {form : Form} (sites : List Nat) (s : State), UserReady form s →
    Debug.Off s → ThisInstrA64 s.regs → context s →
    TakenBtiEdge (BtiStep.bumpsState sites {s with regs := Register.SEE.set form.seeIndex s.regs})

@[expose] def scopedBranchForm {context : State → Prop} {F : Type} (form : Form)
    (enc : F → BitVec 32)
    (scope : F → State → Prop)
    (keeps : ∀ (real : Type) [SailReal real] (x : F) (s : State), UserReady form s → StepReady s →
      ThisInstrA64 s.regs → context s → scope x s →
      KeepsBtt (__DecodeExecute (real := real) .__A64 (enc x)) s) : BranchDecodeForm context where
  form := form
  fields := F
  encode := enc
  cfg := scope
  keeps real _ _ x s ready step latch configured inScope :=
    keeps real x s ready step latch configured inScope

/-- A selected release instruction carries the decoded operands and the
form's source prerequisites at the actual latched state. -/
@[expose] def branchDecodeSelected {context : State → Prop}
    (rows : List (BranchDecodeForm context)) (s : State) : Prop :=
  ∃ row ∈ rows, ∃ x : row.fields,
    row.encode x = Register.«__ThisInstr».get s.regs ∧ UserReady row.form s ∧
      context s ∧ row.cfg x s

theorem selectedDecodeKeepsBtt {real : Type} [SailReal real] [SailReal.Laws real]
    {context : State → Prop} {rows : List (BranchDecodeForm context)}
    (s : State) (step : StepReady s) (encoding : ThisInstrA64 s.regs)
        (selected : branchDecodeSelected rows s) :
    KeepsBtt (__DecodeExecute (real := real) .__A64 (Register.«__ThisInstr».get s.regs)) s := by
  obtain ⟨row, _, x, word, ready, matched, cfg⟩ := selected
  rw [← word]
  exact row.keeps real x s ready step encoding matched cfg

theorem selectedCycleKeepsBtt {real : Type} [SailReal real] [SailReal.Laws real]
    {context : State → Prop} {rows : List (BranchDecodeForm context)}
    {P I E : State → Prop} (inv : LatchedCycleInv P I E (branchDecodeSelected rows)) (s : State)
        (live : P s) :
    BttNotReset
        (Kit.Core.ObservationFrame.stateOf ((__TopLevel (real := real) () : SailM Unit) s)).regs :=
  Btt.bttPreserved_at_latchedKeeps inv
    (fun t ready selected encoding => selectedDecodeKeepsBtt t (inv.stepReady ready) encoding
     selected) s live


end IsaWitness.Std.UserView.Decode
end
