/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.InstructionFetchV3
public import IsaWitness.Std.Cycle.Proof.S3SeeRetry
public import IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import all IsaWitness.Std.Cycle.Proof.S3SeeRetry
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Core
import all IsaWitness.Std.Model.Run
public import IsaWitness.Std.Base.Draw

public import IsaWitness.Std.Cycle.Proof.EntryNoDataV3
public import IsaWitness.Std.Cycle.Proof.S3SeeCleanTable
public import IsaWitness.Std.Cycle.Proof.S3SeeRetryV2F
import all IsaWitness.Std.Cycle.Proof.S3SeeClean
import all IsaWitness.Std.Cycle.Proof.S3PartStmts
import all IsaWitness.Std.Cycle.Proof.S3PartSeeRetryV2
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Base.Inventory.Defs
public import IsaWitness.Std.Kit.UserView
import all IsaWitness.Std.Kit.UserView.Defs
import all IsaWitness.Std.Base.Schema.Defs
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Leak
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

private theorem restore_proj {s : State} {g : Regs → Regs}
    (fr : Footprint.Frames [.bInt .SEE] g) :
    (projRegs { s with regs := g s.regs }, (g s.regs)._PC) = (projRegs s, s.regs._PC) := by
  have h := congrArg (fun r => (projRegs { s with regs := r }, r._PC)) (fr s.regs)
  exact h

private theorem clean_projection (hP : PrimNoSee) {p : Prog} (hp : Prog.SeeClean p) :
    p.DrawsSafe → ∀ {s t : State} {e : exception}, p.run s = .error (.User e) t →
      IsSEE e = true → (projRegs t, t.regs._PC) = (projRegs s, s.regs._PC) := by
  induction hp with
  | done => intro _ s t e h; simp at h
  | setRegsSee hfr _ ih =>
    intro hD s t e h hs; rw [Prog.run_setRegs] at h
    have same := ih hD h hs
    exact same.trans (restore_proj (s := s) (hfr s))
  | setRegs hk =>
    intro hD s t e h hs; rw [Prog.run_setRegs] at h
    exact absurd hs (by rw [hk.run hP hD h]; decide)
  | bump _ ih =>
    intro hD s t e h hs; rw [Prog.run_bump] at h
    have same := ih hD h hs
    exact same
  | @skip ks k _ ih =>
    intro hD s t e h hs; rw [Prog.run_skip] at h
    have q := congrArg (fun r => (projRegs { s with regs := r }, r._PC)) (skipState_regs (ks s.regs) s)
    exact (ih hD h hs).trans q
  | peek _ ih => intro hD s t e h hs; rw [Prog.run_peek] at h; exact ih _ (hD _) h hs
  | @choose α site u k _ ih =>
    intro hD s t e h hs
    simp only [Prog.DrawsSafe] at hD
    -- a safe draw is pure: it succeeds and leaves the (bumped) state unchanged
    obtain ⟨v0, hv0⟩ := undef_pure u hD.1 (nextLabel site s) (bumpState site s)
    rw [Prog.run_choose, hv0] at h
    exact ih v0 (hD.2 v0) (s := bumpState site s) h hs
  | test _ _ iht ihe =>
    intro hD s t e h hs; simp only [Prog.DrawsSafe] at hD; rw [Prog.run_test] at h
    split at h
    · exact iht hD.1 h hs
    · exact ihe hD.2 h hs
  | @call α c k hq hk =>
    intro hD s t e h hs
    rw [Prog.run_call] at h
    cases hc : (c s).run s with
    | ok v s' => rw [hc] at h; exact absurd hs (by rw [(hk v).run hP (hD v) h]; decide)
    | error e' t' => rw [hc] at h; cases h; exact absurd hs (by rw [hP.call (c s) (hq s) _ _ _ hc]; decide)
  | raise => intro _ s t e h _; rw [Prog.run_raise] at h; cases h; rfl


public section

/-- A SEE raise happens before any primitive call, with only SEE writes. -/
theorem seeRaised_projection {real : Type} [SailReal real] [SailReal.Laws real]
    {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    (H : S3HypBase inv s c acc) {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (hc : cs ∈ d.witness.spec.cases) {x r : State} {e : exception}
    (hrun : (cs.prog real d.fields).run x = .error (.User e) r) (see : IsSEE e = true) :
    projRegs r = projRegs x ∧ r.regs._PC = x.regs._PC := by
  have canon := H.invCanon _ _ d.inInv
  exact Prod.mk.inj (clean_projection (CallNoSee.primNoSee_of CallNoSee.modelCallsNoSee)
    (S3SeeCleanTable.seeClean_fullInventory _ _ canon real cs hc d.fields)
    (S3PartTakenCensusV2.drawsSafe_fullInventory_free _ _ canon real cs hc d.fields) hrun see)

end
end IsaWitness.Std.Cycle.Proof
