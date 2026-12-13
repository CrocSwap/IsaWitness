/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Kit.UserView.Liftable.Defs
import IsaWitness.ModelIface.Step.Kit.UserView.Liftable.Defs
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.ModelIface.Step.Kit.UserView
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-!
# Liftability of a form to the user view

`liftable P S E` decides whether the generic projection theorem applies to the form specification
    `S` with
effects `E` (v2.3.1 `FormEffects`): every location a program reads is a user-view location, a
    location named by
one of `S`'s context atoms, or a configuration location of the profile `P`; every location it writes
    is a
user-view location or a kept location of `P`; every call has a kind `P` allows. It is a `Bool` over
    the lists
`S.reads`, `E.writes` and `E.calls`, so the gate computes it per form. `liftable_sound` turns `=
    true` into the
program facts (`Prog.Reads`, `Prog.Writes`, `Prog.Calls`) over the named lists.

Calls: `liftable` checks only that each call's kind is allowed. A call's register effect is not in
    `E.writes`; it is
the call interpretation's obligation (`Interp.call` in `ProjStep`: congruence on agreeing states),
    not a
`CallFootprint`. The schema's remark that a form whose calls lack a `CallFootprint` "is not
    liftable" refers to a
footprint-based notion; this one discharges calls through the interpretation instead.

Clause 4 (residuals) is the ledger's residual classification. Clause 5 (exceptions) is the profile's
    allowed
exception call kinds: each one an entry the L1 exception library consumes.

`v1Profile` is the profile proposed from the liftability run over the ledger's 154 proved and
    residual forms
(2026-12-04). It names every non-user location those forms touch; see its docstring for each class.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std
set_option autoImplicit false

/-! ## Monotonicity of the program facts -/

theorem agree_mono {ls ls' : List Loc} (h : ∀ l ∈ ls, l ∈ ls') {r r' : Regs} (a : Agree ls' r r') :
    Agree ls r r' :=
  fun l hl => a l (h l hl)

theorem Prog.Reads.mono {ls ls' : List Loc} (h : ∀ l ∈ ls, l ∈ ls') {p : Prog} (hp : p.Reads ls) :
    p.Reads ls' := by
  induction hp with
  | done => exact .done
  | setRegs hg _ ih => exact .setRegs (fun s s' r r' a b => hg s s' r r' (agree_mono h a)
                                       (agree_mono h b)) ih
  | bump _ ih => exact .bump ih
  | skip hks _ ih => exact .skip (fun r r' a => hks r r' (agree_mono h a)) ih
  | peek hf _ ih => exact .peek (fun r r' a => hf r r' (agree_mono h a)) ih
  | choose _ ih => exact .choose ih
  | test hc _ _ iht ihe => exact .test (fun r r' a => hc r r' (agree_mono h a)) iht ihe
  | call hc _ ih => exact .call (fun s s' a => hc s s' (agree_mono h a)) ih
  | raise he => exact .raise (fun s s' a => he s s' (agree_mono h a))

theorem Prog.Writes.mono {ws ws' : List Loc} (h : ∀ l ∈ ws, l ∈ ws') {p : Prog} (hp : p.Writes ws) :
    p.Writes ws' := by
  induction hp with
  | done => exact .done
  | setRegs hfp _ ih => exact .setRegs (fun l hl => h l (hfp l hl)) ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call _ ih => exact .call ih
  | raise => exact .raise

theorem Prog.Calls.mono {cs cs' : List CallKind} (h : ∀ k ∈ cs, k ∈ cs') {p : Prog}
    (hp : p.Calls cs) :
    p.Calls cs' := by
  induction hp with
  | done => exact .done
  | setRegs _ ih => exact .setRegs ih
  | bump _ ih => exact .bump ih
  | skip _ ih => exact .skip ih
  | peek _ ih => exact .peek ih
  | choose _ ih => exact .choose ih
  | test _ _ iht ihe => exact .test iht ihe
  | call hc _ ih => exact .call (fun s => h _ (hc s)) ih
  | raise => exact .raise

theorem liftable_sound (P : LiftProfile) {form : Form} (S : FormSpec form) (E : FormEffects S)
    (h : liftable P S E = true) : Lifts P S := by
  simp only [liftable, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hr, hw⟩, hc⟩ := h
  exact ⟨fun c hc' real _ x => Prog.Reads.mono hr (S.reads_ok c hc' real x),
    fun c hc' real _ x => Prog.Writes.mono hw (E.writes_ok c hc' real x),
    fun c hc' real _ x => Prog.Calls.mono hc (E.calls_ok c hc' real x)⟩

end IsaWitness.Std.UserView
