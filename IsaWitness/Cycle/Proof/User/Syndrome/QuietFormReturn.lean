/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Proof.User.Effects.ReturnsOfNil
public import IsaWitness.Base.Interface.FormValid

@[expose] public noncomputable section

/-! # User Lane L5C (`M3` A40): `QuietFormReturn` — forms with no calls/raises always return -/

open Sail ArmFull
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle.Proof
open IsaWitness.Cycle.Proof.User.Effects

namespace IsaWitness.Cycle.Proof.User.Syndrome
set_option autoImplicit false

/-- Any draw-safe program with no calls and no raises always returns (`QuietFormReturn`). -/
theorem quietProg_return {p : Prog} (hc : p.Calls []) (hr : p.Raises []) (hs : p.DrawsSafe) :
    Prog.Returns p :=
  Prog.returns_of_nil hc hr hs

/-- A draw-safe program with no calls and no raises can never produce an error state. -/
theorem quietProg_no_error {p : Prog} (hc : p.Calls []) (hr : p.Raises []) (hs : p.DrawsSafe)
    (u : State) (e : Sail.Error exception) (t : State) :
    p.run u ≠ .error e t := by
  obtain ⟨_, eq⟩ := Prog.returns_of_nil hc hr hs u
  rw [eq]
  intro bad
  cases bad

/-- Any draw-safe form case with `calls = []` and `raises = []` always returns. -/
theorem quietCase_return {f : Form} {d : FormData f} {cs : Case d.Fields}
    (hcalls : ∀ (real : Type) [SailReal real] (x : d.Fields), (cs.prog real x).Calls [])
    (hraises : ∀ (real : Type) [SailReal real] (x : d.Fields), (cs.prog real x).Raises [])
    (hsafe : ∀ (real : Type) [SailReal real] (x : d.Fields), (cs.prog real x).DrawsSafe)
    (real : Type) [SailReal real] (x : d.Fields) :
    Prog.Returns (cs.prog real x) :=
  Prog.returns_of_nil (hcalls real x) (hraises real x) (hsafe real x)

end IsaWitness.Cycle.Proof.User.Syndrome
