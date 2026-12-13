/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Step.Kit.UserView
public import IsaWitness.ModelIface.Step.Interface.Ready

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
@[expose] public section

/-!
# Liftability of a form to the user view

`liftable P S E` decides whether the generic projection theorem applies to the form specification `S` with
effects `E` (v2.3.1 `FormEffects`): every location a program reads is a user-view location, a location named by
one of `S`'s context atoms, or a configuration location of the profile `P`; every location it writes is a
user-view location or a kept location of `P`; every call has a kind `P` allows. It is a `Bool` over the lists
`S.reads`, `E.writes` and `E.calls`, so the gate computes it per form. `liftable_sound` turns `= true` into the
program facts (`Prog.Reads`, `Prog.Writes`, `Prog.Calls`) over the named lists.

Calls: `liftable` checks only that each call's kind is allowed. A call's register effect is not in `E.writes`; it is
the call interpretation's obligation (`Interp.call` in `ProjStep`: congruence on agreeing states), not a
`CallFootprint`. The schema's remark that a form whose calls lack a `CallFootprint` "is not liftable" refers to a
footprint-based notion; this one discharges calls through the interpretation instead.

Clause 4 (residuals) is the ledger's residual classification. Clause 5 (exceptions) is the profile's allowed
exception call kinds: each one an entry the L1 exception library consumes.

`v1Profile` is the profile proposed from the liftability run over the ledger's 154 proved and residual forms
(2026-12-04). It names every non-user location those forms touch; see its docstring for each class.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.UserView
open IsaWitness.Std
set_option autoImplicit false

/-! ## Location classes -/

/-- The findings: reads, writes and calls outside the profile's classes. -/
def liftFindings (P : LiftProfile) {form : Form} (S : FormSpec form) (E : FormEffects S) :
    List Loc × List Loc × List CallKind :=
  (S.reads.filter (· ∉ readClass P S), E.writes.filter (· ∉ writeClass P), E.calls.filter (· ∉ P.calls))

/-- The reads outside the read class (computable from the specification alone, before effects are supplied). -/
def readsOutside (P : LiftProfile) {form : Form} (S : FormSpec form) : List Loc :=
  S.reads.filter (· ∉ readClass P S)

/-! ## Soundness -/

/-- What `liftable` delivers: every case program of `S` reads only the read class, writes only the write class
and makes only the profile's calls. -/
structure Lifts (P : LiftProfile) {form : Form} (S : FormSpec form) : Prop where
  reads : ∀ c ∈ S.cases, ∀ (real : Type) [SailReal real] (x : S.Fields), (c.prog real x).Reads (readClass P S)
  writes : ∀ c ∈ S.cases, ∀ (real : Type) [SailReal real] (x : S.Fields), (c.prog real x).Writes (writeClass P)
  calls : ∀ c ∈ S.cases, ∀ (real : Type) [SailReal real] (x : S.Fields), (c.prog real x).Calls P.calls

/-! ## The v1 profile (proposed) -/

end IsaWitness.Std.UserView
