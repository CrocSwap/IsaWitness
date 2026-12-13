/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.ProjStep
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.UserView
open IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false

/-- The projection statement supplied for a liftable form and its chosen call profile. -/
abbrev ProjectedForm (P : LiftProfile) {form : Form} (S : FormSpec form) : Prop :=
  ∀ {V : List Loc} (I : Interp V P.calls),
    (∀ l ∈ readClass P S, l ∈ V) → OverlapOK V (writeClass P) →
    ∀ c ∈ S.cases, ∀ (real : Type) [SailReal real] (x : S.Fields) (s s' : State),
      Agree V s.regs s'.regs → I.M s s' →
      ResRel V I.M (Prog.runWith I.H (c.prog real x) s) (Prog.runWith I.H (c.prog real x) s')

end IsaWitness.Std.UserView
