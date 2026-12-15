/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.Public
public import IsaWitness.Forms.TwoRun.Decode
public import IsaWitness.Forms.Table.Reads
public import IsaWitness.Forms.Table.Frames
public import IsaWitness.Forms.Table.Writes
public import IsaWitness.Forms.Table.Calls
public import IsaWitness.Forms.Table.BasicFields

/-!
# `Forms.TwoRun.PublicForm`: the decoder two-run rule for any form with a public read set (D1634)

For every inventory form `f` (its data `Export.data f = some d`) whose declared read set `d.reads`
is public, the model's decoder on any encoding of `f` is two-run related and keeps the label.
Every program fact it needs is a table fact proved for all 774 forms (`reads_ok`, `framesOk`,
`writes_ok`, `calls_ok`, `covers`); what remains is the step theorem, that the case contexts are
public, and the two-run premises of the form's call kinds (`CallsPair`) and of value draws
(`UndefPair`). This is the class rule for direct branches, conditional branches on public flags or
registers, and returns to a public link register.
-/

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false

variable [A : Facts] {er : Event → Event}

theorem publicForm_decode_pair (f : Form) (d : FormData f) (hd : Export.data f = some d)
    (hl : d.lawful = false) (hstep : d.Step) {L : Lab}
    (hR : ∀ l ∈ d.reads, l ∈ L.pub)
    (hclosed : ∀ l ∈ L.pub, ∀ w ∈ d.writes, w.overlaps l = true → w = l)
    (hinv : ∀ (g : Regs → Regs) (fp : Footprint), fp.Frames g → (∀ w ∈ fp, w ∈ d.writes) →
      ∀ r, L.inv r → L.inv (g r))
    (hcall : CallsPair er d.calls L) (hundef : UndefPair er L)
    (hctx : ∀ c ∈ d.cases, ∀ s s' : State, Low L s s' → c.ctx.Holds s.regs →
      c.ctx.Holds s'.regs)
    (real : Type) [SailReal real] (x : d.Fields) (pc : Int) {s s' : State}
    (hu : UserReady f s) (hu' : UserReady f s') (hs : Low L s s') :
    PairAt er L L (fun _ _ => True) (__DecodeA64 (real := real) pc (d.encode x) : SailM Unit)
      (__DecodeA64 (real := real) pc (d.encode x)) s s' :=
  decode_pair d hl hstep (Export.covers f d hd) hctx real x
    (fun c hc => pair_public hR hclosed hinv hcall hundef
      (Export.reads_ok f d hd c hc real x) (Export.framesOk f d hd c hc real x)
      (Export.writes_ok f d hd c hc real x) (Export.calls_ok f d hd c hc real x))
    pc hu hu' hs

omit A in
/-- No location partially overlaps another unless it is a `z`/`vlow` pair. -/
theorem overlaps_eq {w l : Loc} (h : w.overlaps l = true) :
    w = l ∨ (∃ i, w = .z i ∧ l = .vlow i) ∨ (∃ i, w = .vlow i ∧ l = .z i) := by
  unfold Loc.overlaps at h
  split at h
  · right; left; simp only [beq_iff_eq] at h; subst h; exact ⟨_, rfl, rfl⟩
  · right; right; simp only [beq_iff_eq] at h; subst h; exact ⟨_, rfl, rfl⟩
  · left; simpa only [beq_iff_eq] using h

/-- Is the location the low 128 bits of a vector register? -/
@[expose] def isVlow : Loc → Bool
  | .vlow _ => true
  | _ => false

omit A in
/-- `hclosed` when neither the public set nor the write set holds a `vlow` location. -/
theorem closed_of_noVlow {pub W : List Loc} (hp : ∀ l ∈ pub, isVlow l = false)
    (hw : ∀ w ∈ W, isVlow w = false) :
    ∀ l ∈ pub, ∀ w ∈ W, w.overlaps l = true → w = l := by
  intro l hl w hwm h
  rcases overlaps_eq h with e | ⟨i, _, e⟩ | ⟨i, e, _⟩
  · exact e
  · have := hp l hl; subst e; simp [isVlow] at this
  · have := hw w hwm; subst e; simp [isVlow] at this

end IsaWitness.Forms.TwoRun
