/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.StepLift
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.UserView

open LocAlg
set_option autoImplicit false
set_option maxHeartbeats 4000000

private def wholeLocation : Loc → Bool
  | .vlow _ => false
  | _ => true

/-- Only a low-half write could overlap a whole-register agreement without preserving it. The v1
write class includes the whole vector locations. -/
theorem v1_writeClass_overlap (V : List Loc) : OverlapOK V (writeClass v1Profile) := by
  have whole : (writeClass v1Profile).all wholeLocation = true := by decide +kernel
  intro l _ w hw hov
  have hw' := List.all_eq_true.mp whole w hw
  cases l <;> cases w <;> simp_all [overlap, wholeLocation, beq_iff_eq]

/-- Compose a form's read class with the handler's additional reads. Release profiles sharing
the v1 write class admit every such extension of the agreement list. -/
theorem witness_extProjStep (P : LiftProfile) (hW : writeClass P = writeClass v1Profile)
    {form : Form} (W : FormWitness form)
    (lift : liftable P W.spec W.effects = true)
    (hfr : ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
      (c.prog real x).FramesOK)
    (extra : List Loc)
    (I : Interp (readClass P W.spec ++ extra) P.calls)
    (hH : ∀ {α : Type} (c : Call α), I.H c = c.run) :
    ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : W.spec.Fields)
        (pc : Int)
      (s s' : State), UserReady form s → UserReady form s' → c.ctx.Holds s.regs → c.ctx.Holds
          s'.regs →
      Agree (readClass P W.spec ++ extra) s.regs s'.regs → I.M s s' →
      ResRel (readClass P W.spec ++ extra) I.M
        ((__DecodeA64 (real := real) pc (W.spec.encode x) : SailM Unit) s)
        ((__DecodeA64 (real := real) pc (W.spec.encode x) : SailM Unit) s') :=
  witness_projStep P W lift hfr I hH (fun _ h => List.mem_append_left _ h)
    (hW.symm ▸ v1_writeClass_overlap _)

/-- Use the form's read class and the handler's additional agreement locations for the sequential
projection. The read-inclusion and overlap obligations follow from the choice of agreement list. -/
theorem witness_v1ProjStep {form : Form} (W : FormWitness form)
    (lift : liftable v1Profile W.spec W.effects = true)
    (hfr : ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] (x : W.spec.Fields),
      (c.prog real x).FramesOK)
    (extra : List Loc)
    (I : Interp (readClass v1Profile W.spec ++ extra) v1Profile.calls)
    (hH : ∀ {α : Type} (c : Call α), I.H c = c.run) :
    ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : W.spec.Fields)
        (pc : Int)
      (s s' : State), UserReady form s → UserReady form s' → c.ctx.Holds s.regs → c.ctx.Holds
          s'.regs →
      Agree (readClass v1Profile W.spec ++ extra) s.regs s'.regs → I.M s s' →
      ResRel (readClass v1Profile W.spec ++ extra) I.M
        ((__DecodeA64 (real := real) pc (W.spec.encode x) : SailM Unit) s)
        ((__DecodeA64 (real := real) pc (W.spec.encode x) : SailM Unit) s') :=
  witness_extProjStep v1Profile rfl W lift hfr extra I hH


end IsaWitness.Std.UserView
