/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Cycle.Proof.PilotAddImm
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import Sail.AbstractRealRat

/-!
# S7: the classifier agrees with the A64 decoder

`classify` returns a witnessed inventory form and the fields that encode the word (S7a,
`s7_classify_sound`). The form's step theorem then says that `__DecodeA64` on that word runs the
case program on those fields. The forms whose step theorem assumes a lawful real carrier
(`FormSpec.lawful`) are why the carrier hypothesis includes `SailReal.Laws`.

Decoder order: `allForms` lists every overlapping pair of forms in the order `__DecodeA64` tests
them (ascending `seeIndex`), so `classifyForm` returns the form whose decode body `__DecodeA64`
runs.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Forms.AddSubImm

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

public section

/-- **S7 decoder agreement.** A word classified as `d` decodes, under `__DecodeA64`, to exactly the
run of `d`'s case program on `d`'s fields, in any state user-ready for `d.form` that satisfies the
case's context. -/
theorem s7_classify_decode_agrees (inv : InventoryWitnesses) (w : BitVec 32) (d : DecodedForm inv)
    (h : classify inv w = some d) (c : Case d.witness.spec.Fields) (hc : c ∈ d.witness.spec.cases)
    (real : Type) [SailReal real] [SailReal.Laws real] (pc : Int) (s : State)
    (hready : UserReady d.form s) (hctx : c.ctx.Holds s.regs) :
    (__DecodeA64 (real := real) pc w : SailM Unit) s = (c.prog real d.fields).run s := by
  have hw := s7_classify_sound inv w d h
  subst hw
  have hstep := d.witness.step
  unfold FormSpec.Step at hstep
  split at hstep
  · exact hstep c hc real d.fields pc s hready hctx
  · exact hstep c hc real d.fields pc s hready hctx

/-- Satisfiability of the full hypothesis set of `s7_classify_decode_agrees`: the ADD (immediate)
pilot word, classified under an inventory holding the ADD witness, with the pilot reference state
and the `Rat` carrier. -/
theorem s7_classify_decode_agrees_sat :
    ∃ (inv : InventoryWitnesses) (w : BitVec 32) (d : DecodedForm inv) (_ : classify inv w = some d)
      (c : Case d.witness.spec.Fields) (_ : c ∈ d.witness.spec.cases) (s : State),
      UserReady d.form s ∧ c.ctx.Holds s.regs := by
  classical
  let inv : InventoryWitnesses := fun f =>
    if hf : f = addImmForm then some (hf ▸ Add.witness) else none
  have hinv : inv addImmForm = some Add.witness := by
    first | (simp [inv]; done) | (simp [inv]; exact rfl)
  obtain ⟨s, x, hyp⟩ := pilot_addImm_hyp_sat
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, d, _, _, _, _, _, _, _, hClass, hForm, _⟩ :=
    pilot_addImm_topLevel_clean (real := Rat) inv hinv x s hyp
  have hReady := hyp.ready
  have hUR : UserReady addImmForm s := {
    el0 := hReady.el0
    aarch64 := hReady.aarch64
    aa64el0 := hReady.aa64el0
    seeLt := by
      have hsee : Register.SEE.get s.regs < 0 := hReady.seeClean
      have hidx : (addImmForm.seeIndex : Int) = 18 := rfl
      omega
    seeGe := fun _ hf => by cases hf
    noAArch32Above := hReady.noAArch32Above
    implementationParameters := hReady.implementationParameters
    securityEncoding := hReady.securityEncoding
    census := hReady.census
  }
  have hURd : UserReady d.form s := hForm ▸ hUR
  obtain ⟨c, hc, hctx⟩ := d.witness.spec.covers s hURd
  exact ⟨inv, Add.encode x, d, hClass, c, hc, s, hURd, hctx⟩

/-- The witness is a genuine instance: the theorem applies to it. -/
example : True := by
  obtain ⟨inv, w, d, h, c, hc, s, hready, hctx⟩ := s7_classify_decode_agrees_sat
  have _ := s7_classify_decode_agrees inv w d h c hc Rat 0 s hready hctx
  trivial

end


end IsaWitness.Std.Cycle.Proof
