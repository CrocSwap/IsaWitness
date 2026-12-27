/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.InstructionData.LoadStore.Data3
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.Release.Export.SvebRegForm

/-!
# `Release.Export.SvebLdp`: the 64-bit signed-offset load pair, run (Doug D1746; M1b B1b-1a)

`ldp Xt, Xt2, [Xn, #imm]` with `Xn ≠ SP`, `Xt ≠ Xt2` and `FEAT_LSE2`: after the decode prefix and
the branch-target check, the program draws the access descriptor, reads the base, does ONE paired
16-byte read (`Mem.Call.readP`), writes `Xt` and `Xt2` from its halves (endianness from the
registers after the read) and runs the SPE tail. The read call's outcome is a hypothesis
(`hcall`), stated at every state with the pre-call registers and memory.
-/

@[expose] public noncomputable section
namespace IsaWitness.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Forms.Impl
set_option autoImplicit false

/-- Step lemmas for `Prog.run`. -/
theorem run_bump (k : Nat) (s : State) : ∃ s', (∀ p : Prog, (Prog.bump k p).run s = p.run s') ∧
    s'.regs = s.regs ∧ s'.mem = s.mem :=
  ⟨{ s with choiceOcc := s.choiceOcc.insert k (s.choiceOcc.getD k 0 + 1) }, fun _ => rfl, rfl,
    rfl⟩

theorem skipSites_run (ks : List Nat) (s : State) : ∃ s', skipSites ks s = .ok () s' ∧
    s'.regs = s.regs ∧ s'.mem = s.mem := by
  induction ks generalizing s with
  | nil => exact ⟨s, rfl, rfl, rfl⟩
  | cons k ks ih =>
    obtain ⟨s', h, e, m⟩ :=
      ih { s with choiceOcc := s.choiceOcc.insert k (s.choiceOcc.getD k 0 + 1) }
    exact ⟨s', h, e, m⟩

theorem run_skip (ks : Regs → List Nat) (s : State) : ∃ s',
    (∀ p : Prog, (Prog.skip ks p).run s = p.run s') ∧ s'.regs = s.regs ∧ s'.mem = s.mem := by
  obtain ⟨s', h, e, m⟩ := skipSites_run (ks s.regs) s
  refine ⟨s', fun p => ?_, e, m⟩
  show (do let s ← get; skipSites (ks s.regs); p.run) s = p.run s'
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get, h]

theorem run_choose {α : Type} (site : Nat) (u : Undef α) (hu : u.Pure)
    (s : State) : ∃ v s', (∀ k : α → Prog, (Prog.choose site u k).run s = (k v).run s') ∧
      s'.regs = s.regs ∧ s'.mem = s.mem := by
  let s1 : State := { s with choiceOcc := s.choiceOcc.insert site (s.choiceOcc.getD site 0 + 1) }
  have hl : (PreSail.occLabel site : SailM ChoiceLabel) s = .ok (.occ site (s.choiceOcc.getD site
      0)) s1 :=
    rfl
  obtain ⟨v, hv⟩ := hu (.occ site (s.choiceOcc.getD site 0)) s1
  refine ⟨v, s1, fun k => ?_, rfl, rfl⟩
  show (do let l ← PreSail.occLabel site; let v ← u.run l; (k v).run) s = (k v).run s1
  simp only [bind, EStateM.bind, hl, hv]

theorem run_peek {α : Type} (f : Regs → α) (k : α → Prog) (s : State) :
    (Prog.peek f k).run s = (k (f s.regs)).run s := rfl

theorem run_setRegs (g : State → Regs → Regs) (fp : Footprint) (k : Prog) (s : State) :
    (Prog.setRegs g fp k).run s = k.run { s with regs := g s s.regs } := rfl

theorem run_test (c : State → Bool) (p q : Prog) (s : State) :
    (Prog.test c p q).run s = if c s then p.run s else q.run s := by
  show (do let s ← get; if c s then p.run else q.run) s = _
  simp only [bind, EStateM.bind, get, getThe, MonadStateOf.get, EStateM.get]
  split <;> rfl

end IsaWitness.Release.Export.SvebM1b
