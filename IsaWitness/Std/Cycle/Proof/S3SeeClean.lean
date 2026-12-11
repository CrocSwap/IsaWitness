/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3SeeRetry
public import IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import all IsaWitness.Std.Cycle.Proof.S3SeeRetry
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall
import all IsaWitness.Std.Cycle.Proof.S3TimedWaitCall.Core
import all IsaWitness.Std.Model.Run
public import IsaWitness.Std.Base.Draw

/-!
# S3 Gap 1c: SEE-retry `ExecInvW [SEE]` preservation, uniformly over all forms (decision 113) — DRAFT

`Error_See` is thrown only by `decode_*` model functions (356, none execute-side), so a form program raises
`Error_See` only from its own `raise` leaves. `Prog.SeeClean p`: every path to a `raise` that may be `See` passes
no `call` and writes only `SEE` (`setRegs` framed by `[.bInt .SEE]`); after a call or another write, the rest is
`Prog.NoSee`. Soundness (`Prog.SeeClean.execInvW`) needs the two model-side facts bundled in `PrimNoSee`
(calls and draws never raise `See`), proved by `#prop_gen NoSeeRaise` over the call roots.
Per-form `SeeClean` is proved by `see_clean` (constructor-directed), in chunks.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- A program none of whose raises (own or through a call / draw, given `PrimNoSee`) is `Error_See`. -/
inductive Prog.NoSee : Prog → Prop where
  | done : Prog.NoSee .done
  | setRegs {g fp fr k} : Prog.NoSee k → Prog.NoSee (.setRegs g fp fr k)
  | bump {site k} : Prog.NoSee k → Prog.NoSee (.bump site k)
  | skip {ks k} : Prog.NoSee k → Prog.NoSee (.skip ks k)
  | peek {α : Type} {f : Regs → α} {k : α → Prog} : (∀ v, Prog.NoSee (k v)) → Prog.NoSee (.peek f k)
  | choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog} : (∀ v, Prog.NoSee (k v)) →
      Prog.NoSee (.choose site u k)
  | test {c t e} : Prog.NoSee t → Prog.NoSee e → Prog.NoSee (.test c t e)
  | call {α : Type} {c : IsaWitness.Std.State → Call α} {k : α → Prog} : (∀ s, (c s).kind ≠ .query) →
      (∀ v, Prog.NoSee (k v)) → Prog.NoSee (.call c k)
  | raise {e : IsaWitness.Std.State → exception} : (∀ s, IsSEE (e s) = false) → Prog.NoSee (.raise e)

/-- A program whose `See` raises happen before any call, after writes to `SEE` only. -/
inductive Prog.SeeClean : Prog → Prop where
  | done : Prog.SeeClean .done
  | setRegsSee {g fp fr k} : (∀ s, Footprint.Frames [.bInt .SEE] (g s)) → Prog.SeeClean k →
      Prog.SeeClean (.setRegs g fp fr k)
  | setRegs {g fp fr k} : Prog.NoSee k → Prog.SeeClean (.setRegs g fp fr k)
  | bump {site k} : Prog.SeeClean k → Prog.SeeClean (.bump site k)
  | skip {ks k} : Prog.SeeClean k → Prog.SeeClean (.skip ks k)
  | peek {α : Type} {f : Regs → α} {k : α → Prog} : (∀ v, Prog.SeeClean (k v)) → Prog.SeeClean (.peek f k)
  | choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog} : (∀ v, Prog.SeeClean (k v)) →
      Prog.SeeClean (.choose site u k)
  | test {c t e} : Prog.SeeClean t → Prog.SeeClean e → Prog.SeeClean (.test c t e)
  | call {α : Type} {c : IsaWitness.Std.State → Call α} {k : α → Prog} : (∀ s, (c s).kind ≠ .query) →
      (∀ v, Prog.NoSee (k v)) → Prog.SeeClean (.call c k)
  | raise {e : IsaWitness.Std.State → exception} : Prog.SeeClean (.raise e)

/-- Model-side fact: no non-query call raises `Error_See` (`S3CallNoSee`). Draws are handled by `Prog.DrawsSafe`:
a safe draw is pure (`undef_pure`), so it neither fails nor changes the state. -/
structure PrimNoSee : Prop where
  call : ∀ {α : Type} (c : Call α), c.kind ≠ .query → ∀ (s t : IsaWitness.Std.State) (e : exception),
    c.run s = .error (.User e) t → IsSEE e = false

/-- The raise kinds of ct-1's `allowedKinds` other than `.see`. -/
@[expose] def seeFreeKinds : List RaiseKind := [.undefined, .exceptionTaken, .unpredictable]

theorem seeFreeKinds_eq : seeFreeKinds = [.undefined, .exceptionTaken, .unpredictable] := rfl

theorem see_not_mem_seeFreeKinds : RaiseKind.see ∉ seeFreeKinds := by decide

/-- `Raises ks` without `.see` and `Calls cs` without `.query` give `NoSee` (calls and draws are `PrimNoSee`'s
business; a `RegQuery` call is an arbitrary model action, so it is excluded by kind). -/
theorem Prog.NoSee.of_raises_calls {ks : List RaiseKind} {cs : List CallKind} (hks : RaiseKind.see ∉ ks)
    (hcs : CallKind.query ∉ cs) {p : Prog} (h : p.Raises ks) (hC : p.Calls cs) : Prog.NoSee p := by
  induction h with
  | done => exact .done
  | setRegs _ ih => cases hC with | setRegs h => exact .setRegs (ih h)
  | bump _ ih => cases hC with | bump h => exact .bump (ih h)
  | skip _ ih => cases hC with | skip h => exact .skip (ih h)
  | peek _ ih => cases hC with | peek h => exact .peek fun v => ih v (h v)
  | choose _ ih => cases hC with | choose h => exact .choose fun v => ih v (h v)
  | test _ _ iht ihe => cases hC with | test h1 h2 => exact .test (iht h1) (ihe h2)
  | call _ ih => cases hC with | call hk h => exact .call (fun s hq => hcs (hq ▸ hk s)) fun v => ih v (h v)
  | @raise e hr =>
    refine .raise fun s => ?_
    have h1 := hr s
    cases hE : e s <;> rw [hE] at h1 <;> first | rfl | exact absurd h1 hks

/-- Every `NoSee` program is `SeeClean`. -/
theorem Prog.SeeClean.of_noSee {p : Prog} (h : Prog.NoSee p) : Prog.SeeClean p := by
  cases h with
  | done => exact .done
  | setRegs hk => exact .setRegs hk
  | bump hk => exact .bump (Prog.SeeClean.of_noSee hk)
  | skip hk => exact .skip (Prog.SeeClean.of_noSee hk)
  | peek hk => exact .peek fun v => Prog.SeeClean.of_noSee (hk v)
  | choose hk => exact .choose fun v => Prog.SeeClean.of_noSee (hk v)
  | test ht he => exact .test (Prog.SeeClean.of_noSee ht) (Prog.SeeClean.of_noSee he)
  | call hq hk => exact .call hq hk
  | raise _ => exact .raise

theorem Prog.NoSee.run (hP : PrimNoSee) {p : Prog} (hp : Prog.NoSee p) : p.DrawsSafe →
    ∀ {s t : IsaWitness.Std.State} {e : exception}, p.run s = .error (.User e) t → IsSEE e = false := by
  induction hp with
  | done => intro _ s t e h; simp at h
  | setRegs _ ih => intro hD s t e h; rw [Prog.run_setRegs] at h; exact ih hD h
  | bump _ ih => intro hD s t e h; rw [Prog.run_bump] at h; exact ih hD h
  | skip _ ih => intro hD s t e h; rw [Prog.run_skip] at h; exact ih hD h
  | peek _ ih => intro hD s t e h; rw [Prog.run_peek] at h; exact ih _ (hD _) h
  | @choose α site u k _ ih =>
    intro hD s t e h
    simp only [Prog.DrawsSafe] at hD
    obtain ⟨v0, hv0⟩ := undef_pure u hD.1 (nextLabel site s) (bumpState site s)
    rw [Prog.run_choose, hv0] at h
    exact ih v0 (hD.2 v0) h
  | test _ _ iht ihe =>
    intro hD s t e h; simp only [Prog.DrawsSafe] at hD; rw [Prog.run_test] at h
    split at h
    · exact iht hD.1 h
    · exact ihe hD.2 h
  | @call α c k hq _ ih =>
    intro hD s t e h
    rw [Prog.run_call] at h
    cases hc : (c s).run s with
    | ok v s' => rw [hc] at h; exact ih v (hD v) h
    | error e' t' => rw [hc] at h; cases h; exact hP.call (c s) (hq s) _ _ _ hc
  | raise he => intro _ s t e h; rw [Prog.run_raise] at h; cases h; exact he s

private theorem see_disj_ready :
    ∀ a ∈ readyLocs, ∀ b ∈ ([.bInt .SEE] : Footprint), LocAlg.overlap a b = false := by decide +kernel
private theorem see_disj_exec :
    ∀ a ∈ execFrameLocs, ∀ b ∈ ([.bInt .SEE] : Footprint), LocAlg.overlap a b = false := by decide +kernel
private theorem see_disj_kmc :
    ∀ a ∈ kmcLocs, ∀ b ∈ ([.bInt .SEE] : Footprint), LocAlg.overlap a b = false := by decide +kernel
private theorem see_disj_tr :
    ∀ a ∈ ArchFacts.translationControlLocs, ∀ b ∈ ([.bInt .SEE] : Footprint), LocAlg.overlap a b = false := by
  decide +kernel
private theorem see_disj_entry :
    ∀ a ∈ Iesb.entryReadLocs, ∀ b ∈ ([.bInt .SEE] : Footprint), LocAlg.overlap a b = false := by
  unfold Iesb.entryReadLocs; decide +kernel
private theorem see_disj_it :
    ∀ b ∈ ([.bInt .SEE] : Footprint), LocAlg.overlap (.field .ShouldAdvanceIT) b = false := by decide +kernel

/-- Setting `SEE` keeps `ExecInvW [SEE] sX` (the proof of `execInvW_set_waitLoc`, for the location `SEE`). -/
theorem execInvW_set_see {sX u : IsaWitness.Std.State} (g : Regs → Regs)
    (hfr : Footprint.Frames [.bInt .SEE] g) (hI : ExecInvW [.bInt .SEE] sX u) :
    ExecInvW [.bInt .SEE] sX { u with regs := g u.regs } := by
  let loc : Loc := .bInt .SEE
  let fp : Footprint := [loc]
  have hl : loc ∈ ([.bInt .SEE] : Footprint) := List.mem_singleton_self _
  have hWd : ([.bInt .SEE] : Footprint).Pairwise Exception.Disj := List.pairwise_singleton _ _
  have agreeOf : ∀ {ls : List Loc}, (∀ k ∈ ls, LocAlg.overlap k loc = false) →
      Agree ls u.regs (g u.regs) := by
    intro ls hd k hk
    exact LocAlg.agreeAt_symm (LocAlg.frames_unchanged hfr (fun l' hl' => by
      simp only [List.mem_singleton] at hl'; rw [hl']; exact hd k hk) u.regs)
  obtain ⟨hEI, hres⟩ := execInvW_iff.1 hI
  obtain ⟨hEW, hAgree⟩ := execInv_iff.1 hEI
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := execW_iff.1 hEW
  have h1' : CycleExecReady { u with regs := g u.regs } :=
    cycleExecReady_frames_disjoint fp g hfr u
      (fun k hk l' hl' => by
        simp only [fp, List.mem_singleton] at hl'; rw [hl']; exact see_disj_ready k hk loc hl) h1
  have h2' : ExecFrame (g u.regs) :=
    execFrame_frames_disjoint fp g hfr
      (fun k hk l' hl' => by
        simp only [fp, List.mem_singleton] at hl'; rw [hl']; exact see_disj_exec k hk loc hl) u.regs h2
  have h3' : KernelMaintainedCfg (g u.regs) :=
    kmc_of_agree (agreeOf (fun k hk => see_disj_kmc k hk loc hl)) h3
  have h4' : Register.ShouldAdvanceIT.get (g u.regs) = false := by
    have ag := LocAlg.frames_unchanged hfr (fun l' hl' => by
      simp only [List.mem_singleton] at hl'; rw [hl']; exact see_disj_it loc hl) u.regs
    have eq := congrArg Register.ShouldAdvanceIT.get ag
    simpa [Loc.copy] using eq.trans h4
  have h5' : ∀ va, Translate.cfgAt { u with regs := g u.regs } va = Translate.cfgAt sX va := fun va =>
    (ArchFacts.cfgAtControlLocal u { u with regs := g u.regs } va
      (agreeOf (fun k hk => see_disj_tr k hk loc hl))).trans (h5 va)
  have h6' : TakenInv sX { u with regs := g u.regs } := IsaWitness.Std.Cycle.takenInv_congr (e := u) rfl rfl h6
  have hAg' : Agree Iesb.entryReadLocs sX.regs (g u.regs) := fun k hk =>
    LocAlg.agreeAt_trans (hAgree k hk) (agreeOf (fun k' hk' => see_disj_entry k' hk' loc hl) k hk)
  have hRes' : Footprint.restore [.bInt .SEE] sX.regs (g u.regs) = sX.regs :=
    Exception.restore_trans hWd _ _ _ hres
      (restore_mono_dup fp [.bInt .SEE] (fun l' hl' => (List.mem_singleton.1 hl') ▸ hl)
        hWd u.regs (g u.regs) (hfr u.regs))
  exact execInvW_iff.2 ⟨execInv_iff.2 ⟨execW_iff.2 ⟨h1', h2', h3', h4', h5', h6'⟩, hAg'⟩, hRes'⟩

private theorem skipState_same' (ks : List Nat) (s : IsaWitness.Std.State) :
    (skipState ks s).regs = s.regs ∧ (skipState ks s).mem = s.mem ∧ (skipState ks s).tags = s.tags := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

theorem Prog.SeeClean.execInvW (hP : PrimNoSee) {sX : IsaWitness.Std.State} {p : Prog} (hp : Prog.SeeClean p) :
    p.DrawsSafe → ∀ {s t : IsaWitness.Std.State} {e : exception}, ExecInvW [.bInt .SEE] sX s →
      p.run s = .error (.User e) t → IsSEE e = true → ExecInvW [.bInt .SEE] sX t := by
  induction hp with
  | done => intro _ s t e _ h; simp at h
  | setRegsSee hfr _ ih =>
    intro hD s t e hI h hs; rw [Prog.run_setRegs] at h
    exact ih hD (execInvW_set_see _ (hfr s) hI) h hs
  | setRegs hk =>
    intro hD s t e _ h hs; rw [Prog.run_setRegs] at h
    exact absurd hs (by rw [hk.run hP hD h]; decide)
  | bump _ ih =>
    intro hD s t e hI h hs; rw [Prog.run_bump] at h
    exact ih hD (execInvW_of_same (v := bumpState _ s) hI rfl rfl rfl) h hs
  | @skip ks k _ ih =>
    intro hD s t e hI h hs; rw [Prog.run_skip] at h
    have hS := skipState_same' (ks s.regs) s
    exact ih hD (execInvW_of_same (v := skipState (ks s.regs) s) hI hS.1 hS.2.1 hS.2.2) h hs
  | peek _ ih => intro hD s t e hI h hs; rw [Prog.run_peek] at h; exact ih _ (hD _) hI h hs
  | @choose α site u k _ ih =>
    intro hD s t e hI h hs
    simp only [Prog.DrawsSafe] at hD
    -- a safe draw is pure: it succeeds and leaves the (bumped) state unchanged
    obtain ⟨v0, hv0⟩ := undef_pure u hD.1 (nextLabel site s) (bumpState site s)
    rw [Prog.run_choose, hv0] at h
    exact ih v0 (hD.2 v0) (execInvW_of_same (v := bumpState site s) hI rfl rfl rfl) h hs
  | test _ _ iht ihe =>
    intro hD s t e hI h hs; simp only [Prog.DrawsSafe] at hD; rw [Prog.run_test] at h
    split at h
    · exact iht hD.1 hI h hs
    · exact ihe hD.2 hI h hs
  | @call α c k hq hk =>
    intro hD s t e _ h hs
    rw [Prog.run_call] at h
    cases hc : (c s).run s with
    | ok v s' => rw [hc] at h; exact absurd hs (by rw [(hk v).run hP (hD v) h]; decide)
    | error e' t' => rw [hc] at h; cases h; exact absurd hs (by rw [hP.call (c s) (hq s) _ _ _ hc]; decide)
  | raise => intro _ s t e hI h _; rw [Prog.run_raise] at h; cases h; exact hI

/-- **Gap 1c**, from per-form `SeeClean` (`S3SeeRaises*`), `PrimNoSee` (`S3CallNoSee`) and the census's
`drawsSafe` discharge. -/
theorem seeRetryInv_of_seeClean (hP : PrimNoSee)
    (hClean : ∀ {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses} (d0 : DecodedForm inv)
      (c0 : Case d0.witness.spec.Fields), c0 ∈ d0.witness.spec.cases → Prog.SeeClean (c0.prog real d0.fields))
    (hDraws : ∀ {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses} (d0 : DecodedForm inv)
      (c0 : Case d0.witness.spec.Fields), c0 ∈ d0.witness.spec.cases → (c0.prog real d0.fields).DrawsSafe)
    {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {w : BitVec 32} {sX sExec : IsaWitness.Std.State} {d0 : DecodedForm inv}
    {c0 : Case d0.witness.spec.Fields} {e : exception}
    (_hcl : classify inv w = some d0) (hc0 : c0 ∈ d0.witness.spec.cases) (_hctx : c0.ctx.Holds sX.regs)
    (hrun : (c0.prog real d0.fields).run sX = .error (.User e) sExec) (hsee : IsSEE e = true)
    (hEI : ExecInv sX sX) : ExecInvW [.bInt .SEE] sX sExec :=
  (hClean d0 c0 hc0).execInvW hP (hDraws d0 c0 hc0) ⟨hEI, Exception.restore_self _ _⟩ hrun hsee

end
end IsaWitness.Std.Cycle.Proof
