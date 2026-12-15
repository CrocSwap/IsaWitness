/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.BtiStep
public import IsaWitness.Base.Interface.FormValid

/-!
# `Forms.TwoRun.Decode`: from program two-run facts to the model's decoder (D1634)

A form's step theorem (`FormData.Step`) says the model's `__DecodeA64` on the form's encoding runs
the program of the case whose context holds. When the case contexts are decided by public
registers, both runs take the same case, so a two-run fact for every case program is a two-run
fact for the decoder, for every field value and every instruction address (`decode_pair`).
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.Impl
set_option autoImplicit false

variable {er : Event → Event}

/-- The two-run rule for the decoder of a form whose cases have two-run facts. -/
theorem decode_pair {form : Form} (d : FormData form) (hl : d.lawful = false) (hstep : d.Step)
    (hcov : ∀ s : State, UserReady form s → ∃ c ∈ d.cases, c.ctx.Holds s.regs)
    {L Le L' : Lab}
    (hctx : ∀ c ∈ d.cases, ∀ s s' : State, Low L s s' → c.ctx.Holds s.regs →
      c.ctx.Holds s'.regs)
    (real : Type) [SailReal real] (x : d.Fields)
    (hpair : ∀ c ∈ d.cases, ProgPair er L Le L' (c.prog real x) (c.prog real x))
    (pc : Int) {s s' : State}
    (hu : UserReady form s) (hu' : UserReady form s') (hs : Low L s s') :
    PairAt er Le L' (fun _ _ => True) (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' := by
  obtain ⟨c, hc, hh⟩ := hcov s hu
  have hh' := hctx c hc s s' hs hh
  have hst : ∀ c ∈ d.cases, ∀ (real : Type) [SailReal real] (x : d.Fields) (pc : Int)
      (s : State), UserReady form s → c.ctx.Holds s.regs →
        (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit) s = (c.prog real x).run s := by
    simpa only [FormData.Step, hl, Bool.false_eq_true, ↓reduceIte] using hstep
  unfold PairAt
  rw [hst c hc real x pc s hu hh, hst c hc real x pc s' hu' hh']
  exact hpair c hc s s' hs

/-- Every location is `SEE` or misses it. -/
theorem see_or_misses (l : Loc) :
    l ∈ BtiStep.seeFootprint ∨ ∀ w ∈ BtiStep.seeFootprint, w.overlaps l = false := by
  by_cases h : Loc.bInt .SEE = l
  · left; subst h; simp [BtiStep.seeFootprint]
  · right
    intro w hw
    simp only [BtiStep.seeFootprint, List.mem_singleton] at hw
    subst hw
    simp [Loc.overlaps, h]

/-- The `BtiStep` case contexts (FEAT_BTI on or off) are decided by the public feature field. -/
theorem btiCases_ctx {F : Type} (E : BtiStep.ExecSpec F) (see : Int) (ks : List Nat) {L : Lab}
    (hf : Loc.field .FeatureImpl ∈ L.pub) :
    ∀ c ∈ BtiStep.cases E see ks, ∀ s s' : State, Low L s s' → c.ctx.Holds s.regs →
      c.ctx.Holds s'.regs := by
  intro c hc s s' hs h a ha
  have he := FeatureGate.feature_agree .FEAT_BTI hs.regs hf
  have h₀ := h a ha
  simp only [BtiStep.cases, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;>
    simp only [BtiStep.caseOff, BtiStep.caseOn, List.mem_singleton] at ha <;> subst ha <;>
    simpa only [Atom.holds, he] using h₀

end IsaWitness.Forms.TwoRun
