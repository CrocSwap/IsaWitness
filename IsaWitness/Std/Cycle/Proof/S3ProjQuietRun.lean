/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Cycle.Proof.S3ProjAgree
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2

/-!
# Generic PreGuard run: calls before any projected write see the start projection (burn-5, pipeline D367)

`prog_runOK_projQuiet`: `prog_runOK_execInv` with the read set widened from `entryReadLocs` to
`entryReadLocs ++ userLocs`. A program that is `ViewQuiet` there writes no projected location before its last call or
taken raise (after such a write only `Late` code runs: no calls, untaken raises only). Every call and taken raise then
happens at a state `s` with `projRegs s = projRegs sX`, which the obligations receive. The footprint `W` is unchanged
(the census footprint works); the strong invariant is `ExecInvW W sX ∧ Agree userLocs sX.regs`. This generalizes the
SVC exact-footprint run (`SvcExactRun`) to every form whose program is `ViewQuiet (entryReadLocs ++ userLocs)`.
-/

open Sail ArmFull IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The strong invariant: the execution invariant plus agreement with the start on the projected locations. -/
@[expose] def ExecInvP (W : Footprint) (sX s : State) : Prop := ExecInvW W sX s ∧ Agree userLocs sX.regs s.regs

theorem execInvP_start {W : Footprint} {sX : State} (h : ExecInvW W sX sX) : ExecInvP W sX sX :=
  ⟨h, fun l _ => UserView.LocAlg.copy_self l sX.regs⟩

theorem projRegs_of_execInvP {W : Footprint} {sX s : State} (h : ExecInvP W sX s) : projRegs s = projRegs sX :=
  projRegs_of_agree h.2

private theorem agree_of_disjointP {ls fp : List Loc} {g : Regs → Regs} (fr : Footprint.Frames fp g)
    (hd : ∀ k ∈ ls, ∀ l ∈ fp, UserView.LocAlg.overlap k l = false) (r : Regs) : Agree ls r (g r) :=
  fun k hk => UserView.LocAlg.agreeAt_symm (UserView.LocAlg.frames_unchanged fr (hd k hk) r)

/-- **The generic PreGuard run.** -/
theorem prog_runOK_projQuiet {E : State → Prop} {ws : List Loc} {cs : List CallKind} {rks : List RaiseKind}
    {Q : ∀ {α : Type}, State → Call α → Prop} (sX : State) (W : Footprint)
    (hWd : W.Pairwise Exception.Disj) (hwW : ∀ l ∈ ws, l ∈ W) (hws : ∀ l ∈ ws, l ∈ s3DataLocs)
    (hCall : ∀ {α : Type} (c : Call α) s, c.kind ∈ cs → ExecInvP W sX s → projRegs s = projRegs sX → Q s c →
      RunOK2 (ExecInvP W sX) (ExecW sX) E ((c.run : SailM α) s))
    (hRaise : ∀ (e : exception) s, RaiseKind.of e ∈ rks → ExecInvP W sX s → projRegs s = projRegs sX →
      RunOK2 (ExecInvP W sX) (ExecW sX) E (.error (.User e) s : EStateM.Result _ State Unit))
    (p : Prog) (hQ : p.ViewQuiet (Exception.Iesb.entryReadLocs ++ userLocs)) (hW : p.Writes ws) (hC : p.Calls cs)
    (hR : p.Raises rks) (hCh : p.DrawsSafe) (hA : p.CallArgs Q (fun _ => True)) :
    ∀ s, ExecInvP W sX s → RunOK (ExecW sX) E (p.run s) := fun s hs =>
  prog_runOK_quiet_args (Is := ExecInvP W sX) (Iw := ExecW sX) (R := Exception.Iesb.entryReadLocs ++ userLocs)
    (ws := ws)
    (fun _ h => h.1.1.1)
    (fun g fp hfp hd fr s hs =>
      ⟨execInvW_set W hWd g fp (fun l hl => hwW l (hfp l hl)) (fun l hl => hws l (hfp l hl))
        (fun r hr => hd r (List.mem_append_left _ hr)) fr s hs.1,
       fun k hk => UserView.LocAlg.agreeAt_trans (hs.2 k hk)
        (agree_of_disjointP (fr s) (fun r hr => hd r (List.mem_append_right _ hr)) s.regs k hk)⟩)
    (fun g fp hfp fr s hs => execW_set g fp (fun l hl => hws l (hfp l hl)) fr s hs)
    (fun _ _ hr hm ht h => ⟨execInvW_same hr hm ht h.1, by rw [hr]; exact h.2⟩)
    (fun _ _ hr hm ht h => execW_same hr hm ht h)
    (fun c s hk hs hq => hCall c s hk hs (projRegs_of_execInvP hs) hq)
    (fun e s hk hs => hRaise e s hk hs (projRegs_of_execInvP hs))
    p hQ hW hC hR hCh _ hA s hs trivial

/-- Widening the read set: `ViewQuiet` at a superset of locations implies it at the subset. -/
theorem viewQuiet_mono {R R' : List Loc} (h : ∀ r ∈ R, r ∈ R') : ∀ p : Prog, p.ViewQuiet R' → p.ViewQuiet R := by
  intro p
  induction p with
  | done => intro _; trivial
  | setRegs _ _ _ _ ih =>
    intro hp
    rcases hp with ⟨hd, hk⟩ | hl
    · exact Or.inl ⟨fun r hr => hd r (h r hr), ih hk⟩
    · exact Or.inr hl
  | bump _ _ ih => exact ih
  | skip _ _ ih => exact ih
  | peek _ _ ih => exact fun hp v => ih v (hp v)
  | choose _ _ _ ih => exact fun hp v => ih v (hp v)
  | test _ _ _ iht ihe => exact fun hp => ⟨iht hp.1, ihe hp.2⟩
  | call _ _ ih => exact fun hp v => ih v (hp v)
  | raise _ => intro _; trivial

end

end IsaWitness.Std.Cycle.Proof
