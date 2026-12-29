/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.FpValuePaths
public import IsaWitness.Release.Export.TwoRunSimdGate

/-! From a floating-point program to a run of the machine: if every path returns a value with `P`, the run goes on with such a value, and of the
state only FPSR and the count of the choices may have changed. Main theorem: `lower_run`. -/
@[expose] public section
namespace IsaWitness.Release.Export.FpValue
open IsaWitness.Std IsaWitness.Forms.Impl IsaWitness.Forms.Impl.Forms.ScalarFP
open IsaWitness.Std.Simd
set_option autoImplicit false
set_option maxRecDepth 20000
/-- `t` is `s` with perhaps another FPSR and another count of the choices made. Every other field is the same: registers, memory, events, output, cycle count. -/
def SameButFpsr (s t : State) : Prop :=
  ∃ f o, t = { s with regs := { s.regs with FPSR := f }, choiceOcc := o }

/-- Nothing changed. -/
theorem SameButFpsr.refl (s : State) : SameButFpsr s s := ⟨s.regs.FPSR, s.choiceOcc, rfl⟩
theorem SameButFpsr.trans {s t u : State} (a : SameButFpsr s t) (b : SameButFpsr t u) : SameButFpsr s u := by
  obtain ⟨f, o, rfl⟩ := a
  obtain ⟨g, p, rfl⟩ := b
  exact ⟨g, p, rfl⟩
theorem SameButFpsr.bump (site : Nat) (s : State) : SameButFpsr s (bumpState site s) := ⟨s.regs.FPSR, _, rfl⟩
theorem SameButFpsr.regs {s t : State} (h : SameButFpsr s t) : ∃ f : BitVec 64, t.regs = { s.regs with FPSR := f } := by
  obtain ⟨f, o, rfl⟩ := h; exact ⟨f, rfl⟩
theorem SameButFpsr.mem {s t : State} (h : SameButFpsr s t) : t.mem = s.mem := by
  obtain ⟨f, o, rfl⟩ := h; rfl

theorem fullQuery (k : Bool → Prog) (m : State) :
    ∃ (b : Bool) (t : State), (IsaWitness.Forms.Impl.SimdAccess.askFullA64 k).run m = (k b).run t ∧ SameButFpsr m t := by
  let P : Prog → Prop := fun p => ∀ s : State, ∃ (b : Bool) (t : State), p.run s = (k b).run t ∧ SameButFpsr s t
  have closed : IsaWitness.Forms.Impl.SimdControlFacts.ControlClosed P := by
    refine ⟨fun yes no s => ?_, fun next s => ?_⟩
    · rw [IsaWitness.Std.Prog.run_test]
      split
      · exact yes s
      · exact no s
    · rw [IsaWitness.Std.Prog.run_bump]
      obtain ⟨b, t, eq, same⟩ := next (bumpState _ s)
      exact ⟨b, t, eq, (SameButFpsr.bump _ s).trans same⟩
  exact IsaWitness.Forms.Impl.SimdControlFacts.askFullA64 closed (fun b s => ⟨b, s, rfl, .refl s⟩) m

theorem lower_run {α : Type} (m : Effects α) (k : α → Prog) (P : α → Prop) (h : EveryPath m P) :
    ∀ s : State, ∃ v t, P v ∧ SameButFpsr s t ∧ (m.lower k).run s = (k v).run t := by
  induction m with
  | pure a => exact fun s => ⟨a, s, h, .refl s, rfl⟩
  | alternate next ih =>
    intro s
    obtain ⟨v, t, p, same, go⟩ := ih _ (h (featureAt s.regs .FEAT_AFP)) s
    refine ⟨v, t, p, same, ?_⟩
    rw [Effects.lower, IsaWitness.Std.Prog.run_peek]
    exact go
  | query q next ih =>
    intro s
    cases q with
    | aarch32 => exact ih _ (h false) s
    | streaming =>
      obtain ⟨v, t, p, same, go⟩ := ih _ (h (IsaWitness.Forms.Impl.SimdAccess.streaming s.regs)) s
      refine ⟨v, t, p, same, ?_⟩
      rw [Effects.lower, ControlQuery.lower, IsaWitness.Std.Prog.run_peek]
      exact go
    | fullA64 =>
      obtain ⟨b, u, eq, first⟩ := fullQuery (fun a => (next a).lower k) s
      obtain ⟨v, t, p, same, go⟩ := ih b (h b) u
      exact ⟨v, t, p, first.trans same, eq.trans go⟩
  | ufc next ih =>
    intro s
    obtain ⟨v, t, p, same, go⟩ := ih h { s with regs := setUfc s.regs }
    refine ⟨v, t, p, SameButFpsr.trans ⟨_, s.choiceOcc, rfl⟩ same, ?_⟩
    rw [Effects.lower, IsaWitness.Std.Prog.run_setRegs]
    exact go
  | tinyRound f next ih =>
    intro s
    cases f with
    | false => exact ih h s
    | true =>
      obtain ⟨v, t, p, same, go⟩ := ih h { s with regs := setUfc s.regs }
      refine ⟨v, t, p, SameButFpsr.trans ⟨_, s.choiceOcc, rfl⟩ same, ?_⟩
      rw [Effects.lower, ite_eq_left rfl, IsaWitness.Std.Prog.run_setRegs]
      exact go
  | bump site next ih =>
    intro s
    obtain ⟨v, t, p, same, go⟩ := ih h (bumpState site s)
    refine ⟨v, t, p, (SameButFpsr.bump site s).trans same, ?_⟩
    rw [Effects.lower, IsaWitness.Std.Prog.run_bump]
    exact go
  | choose site g pureDraw rec next ih =>
    intro s
    obtain ⟨x, hx⟩ := pureDraw (nextLabel site s) (bumpState site s)
    obtain ⟨v, t, p, same, go⟩ := ih x (h x) (bumpState site s)
    refine ⟨v, t, p, (SameButFpsr.bump site s).trans same, ?_⟩
    rw [Effects.lower, IsaWitness.Std.Prog.run_choose]
    simp only [hx]
    exact go
  | fpException e f next ih =>
    intro s
    obtain ⟨off, h⟩ := h
    let u : State := { bumpState 890 s with regs := setCumulative e s.regs }
    obtain ⟨v, t, p, same, go⟩ := ih h u
    refine ⟨v, t, p, SameButFpsr.trans (t := u) ⟨_, _, rfl⟩ same, ?_⟩
    rw [Effects.lower, processException, IsaWitness.Std.Prog.run_bump, exceptionGate, off, ite_eq_right (by decide), setFlag,
      IsaWitness.Std.Prog.run_setRegs]
    exact go
  | raise e => exact h.elim

end IsaWitness.Release.Export.FpValue
end
