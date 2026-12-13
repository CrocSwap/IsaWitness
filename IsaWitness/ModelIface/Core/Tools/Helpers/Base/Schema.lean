/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Base.Interface.FormSchema
import IsaWitness.Base.Interface.FormSchema
public import ArmFull
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.FormClass
public meta import Lean

@[expose] public noncomputable section

/-!
# Per-form step schema (v2.5)

A form is an inventory decode root (`Form`, generated). Its encoding pattern, decode clause index,
retry floor
and earlier overlapping clauses are definitional. A `FormSpec form` supplies the encoding fields, an
encoder
that is injective and onto the form's word space, and a list of cases. Each case pairs a context
hypothesis
with an effect program. `StepTheorem` says: for every real carrier, every encoding, every pc and
every state that
* is user-ready for the form (EL0, AArch64, SEE where the model decodes the form), and
* satisfies the case's context atoms,
running the model's decoder on the encoding equals running the case's program (`Prog.run`). The
equality
covers the full result: outcome, value and every state component.

The pieces are closed by construction:
* **Context.** A hypothesis is a list of `Atom`s over feature bits and named system registers. No
GPR, memory
  or model run can appear. Data-dependent conditions (BTI, SP alignment, FP enable, condition codes)
  are
  `Prog.test` branches. Every case is satisfiable (`sat`), and the cases cover every user-ready
  state (`covers`).
* **Effects.** `call` takes the fixed `Call` vocabulary: VA memory, exception entry, barrier events,
and opaque
  system-register operations, which are flagged as having no step content. `raise` takes
  architectural (`User`)
  exceptions only.
* **Draws.** `choose` takes an `Undef`: a Sail primitive draw or one of the model's own
`undefined_T` generators
  (the closed `ModelGen` list). `bump` is a draw whose value is unused; `skip` advances a
  register-dependent list of
  such draws (v2.3.1).
* **Encoding.** `encode` lands in the form's pattern, is injective, and is onto the pattern minus
the earlier
  overlapping clauses.
* **Frames.** Every `setRegs` carries a canonical `Footprint` (disjoint `Loc`s); `Prog.FramesOK`
  (D623e) states that restoring it gives back the whole register file. Memory, tags and events
  change only inside calls.
* **Reads.** `reads` lists the locations the program's functions may read (`Prog.Reads`).
* **Outcomes.** An ok result is normal completion; `.error (.User e)` is an exception; a value that
depends on a
  `choose` draw is a named residual. `Prog.Safe` gives the per-path conditions under which no
  model-internal
  error occurs. Each call has a class (`Call.cls`), and the status of that class's L1 facts is
  `CallClass.l1` in `IsaWitness.Std.Arch.L1.Status`; a proved status carries its theorem.
-/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std
set_option autoImplicit false

theorem Call.kind_cls {α : Type} (c : Call α) : c.kind.cls = c.cls := by
  cases c with
  | mem m => cases m <;> rfl
  | exc e => cases e <;> rfl
  | sys op => cases op <;> rfl
  | userSys op => cases op <;> rfl
  | _ => rfl

theorem eventCallsOnlyLog : EventCallsOnlyLog := by
  -- generalised over the result type: `cases` on `Call Unit` cannot refute the `Call (BitVec 64)`
  -- constructors
  have key : ∀ {α : Type} (c : Call α) (s : State), c.cls = .event →
      ∃ v s', c.run s = .ok v s' ∧ s'.regs = s.regs ∧ s'.mem = s.mem ∧ s'.tags = s.tags ∧
        s'.choiceState = s.choiceState ∧ s'.choiceOcc = s.choiceOcc := by
    intro α c s h
    cases c with
    | barrier b => exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | barrierExt b => exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | _ => simp [Call.cls] at h
  intro c s h
  obtain ⟨v, s', h1, h2⟩ := key c s h
  cases v
  exact ⟨s', h1, h2⟩

theorem RaiseKind.mem_all (k : RaiseKind) : k ∈ RaiseKind.all := by cases k <;> simp [RaiseKind.all]

/-- Every program raises only kinds in `RaiseKind.all`. -/
theorem Prog.raises_all (p : Prog) : p.Raises RaiseKind.all := by
  induction p with
  | done => exact .done
  | setRegs _ _ _ ih => exact .setRegs ih
  | bump _ _ ih => exact .bump ih
  | skip _ _ ih => exact .skip ih
  | peek _ _ ih => exact .peek ih
  | choose _ _ _ ih => exact .choose ih
  | test _ _ _ iht ihe => exact .test iht ihe
  | call _ _ ih => exact .call ih
  | raise _ => exact .raise fun _ => RaiseKind.mem_all _

/-- (v2.5) A model-defect call never ends in a normal or exception outcome: it is a named residual
(`ModelDefect`),
reported by the census as a FINDING. -/
theorem modelDefect_error (d : ModelDefect) (s : State) : Outcome.of ((Call.defect d).run s) =
    none := by
  cases d <;> rfl

theorem Case.ofLawful_prog {Fields : Type} (ctx : Ctx)
    (progL : (real : Type) → [SailReal real] → [SailReal.Laws real] → Fields → Prog)
        (fallback : Prog)
    (real : Type) [SailReal real] [h : SailReal.Laws real] (x : Fields) :
    (Case.ofLawful ctx progL fallback).prog real x = progL real x := by
  simp [Case.ofLawful, h]

/-- Nonvacuity: every specification has fields, since the form's generated witness word must be
encoded. -/
theorem FormSpec.fields_nonempty {form : Form} (S : FormSpec form) : Nonempty S.Fields := by
  have h := form.witness_ok
  simp only [Form.witnessOk, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨x, _⟩ := S.encode_onto form.witness h.1 h.2
  exact ⟨x⟩

theorem StepTheorem.lawful {form : Form} {f : FormSpec form} (h : StepTheorem f) : StepTheoremLawful
    f :=
  fun c hc real _ _ x pc s hr hx => h c hc real x pc s hr hx

end IsaWitness.Std
