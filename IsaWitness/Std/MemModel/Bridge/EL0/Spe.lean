/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.EL0.Cone.C000
public noncomputable section
/-!
# Statistical profiling is off at `EL0` (D2720)

With the profiling buffer disabled (`PMBLIMITR_EL1.E = 0`, part of `EL0`), `ProfilingBufferEnabled`
and so `StatisticalProfilingEnabled` return `false` whenever they return. `zp_speOff_bind` is the
rule `EL0/Gen.lean` uses for `StatisticalProfilingEnabled () >>= k`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)

set_option Elab.async false
set_option maxRecDepth 100000

namespace IsaWitness.Std.MemModel.Bridge.EL0

theorem e_beq (x : BitVec 1) (h : x = 0#1) : (x == 1#1) = false := by subst h; decide

open Lean Elab Tactic Meta in
/-- Beta-reduce the run in `h`. -/
elab "zbeta" : tactic => withMainContext do
  let some ld := (← getLCtx).findFromUserName? `h | throwError "zbeta: no h"
  let ty ← instantiateMVars ld.type
  let some (α, l, r) := ty.eq? | throwError "zbeta: not an equation"
  let g ← getMainGoal
  let g ← g.replaceLocalDeclDefEq ld.fvarId (← mkEq l.headBeta r)
  let _ := α
  replaceMainGoal [g]

set_option hygiene false in
open Lean Elab Tactic Meta in
/-- `split at h` when the run in `h` is an `if` or a `match` at its head. -/
elab "zsplit" : tactic => withMainContext do
  let some ld := (← getLCtx).findFromUserName? `h | throwError "zsplit: no h"
  let ty ← instantiateMVars ld.type
  let some (_, l, _) := ty.eq? | throwError "zsplit: not an equation"
  let f := l.getAppFn
  if f.isConstOf ``Bool.rec && l.getAppNumArgs ≥ 4 then
    -- an `if` on a Boolean `x = true`, unfolded: case on `x`
    let major := l.getArg! 3
    let some (_, x, _) := (major.getArg! 0).eq? | throwError "zsplit: Bool.rec major {major}"
    unless x.isFVar do throwError "zsplit: Bool.rec on {x}"
    let gs ← (← getMainGoal).cases x.fvarId!
    replaceMainGoal (gs.map (·.mvarId)).toList
    evalTactic (← `(tactic| all_goals (try dsimp (config := { decide := true }) only at h)))
    return
  if f.isConstOf ``ite || f.isConstOf ``dite then
    -- case on the condition and rewrite, so the branches keep their binds
    let c := l.getArg! 1
    let rest := (← getGoals).tail
    let (g1, g2) ← (← getMainGoal).byCases c `hc
    let (pos, neg) := if f.isConstOf ``ite then (``if_pos, ``if_neg) else (``dif_pos, ``dif_neg)
    setGoals [g1.mvarId]
    evalTactic (← `(tactic| rw [$(mkIdent pos):ident hc] at h))
    let gs1 ← getGoals
    setGoals [g2.mvarId]
    evalTactic (← `(tactic| rw [$(mkIdent neg):ident hc] at h))
    let gs2 ← getGoals
    setGoals (gs1 ++ gs2 ++ rest)
    return
  let ok ← match f with
    | .const n _ => isMatcher n
    | _ => pure false
  unless ok do throwError "zsplit: head {f}"
  evalTactic (← `(tactic| split at h))

set_option hygiene false in
/-- Split an `ok` run at its first bind, keeping `EL0` at the intermediate state. -/
macro "zstep" : tactic => `(tactic| (
  obtain ⟨_, _, h1, h⟩ := ok_bind h
  have hs := zp_ok (B := EL0) (by z_prove) hs h1
  clear h1
  try dsimp only at h))

set_option hygiene false in
/-- `zstep`, beta-reducing only: split an `ok` run at its first bind, keeping `EL0` at the intermediate state. -/
macro "zstepB" : tactic => `(tactic| (
  obtain ⟨_, _, h1, h⟩ := ok_bind h
  have hs := zp_ok (B := EL0) (by z_prove) hs h1
  clear h1
  zbeta))

set_option hygiene false in
/-- The read of `PMBLIMITR_EL1.E` at an `EL0` state: it is `0`. -/
macro "pmbstep" : tactic => `(tactic| (
  obtain ⟨v, _, h1, h⟩ := ok_bind h
  have hv : v = false := by
    obtain ⟨_, _, h2, h1⟩ := ok_bind h1
    cases h2
    cases h1
    exact e_beq _ hs.2.2.2
  subst hv
  zbeta))

set_option hygiene false in
/-- Run `h` to its returns, keeping `EL0`. -/
macro "zrun" : tactic => `(tactic| (
  repeat (first
    | zsplit
    | pmbstep
    | zstep)
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | (simp_all; done)
    | (cases h; simp_all)))

set_option maxHeartbeats 2000000 in
theorem pbe_false (s : St) (hs : EL0 s) (a : Bool) (t : St)
    (h : (ProfilingBufferEnabled () : M Bool) s = .ok a t) : a = false := by
  unfold ProfilingBufferEnabled at h
  zstep; zstep; zstep
  split at h
  · cases h; rfl
  zstep
  split at h
  all_goals zrun

set_option hygiene false in
/-- A call of `ProfilingBufferEnabled` from `EL0`: it returns `false`. -/
macro "pbestep" : tactic => `(tactic| (
  obtain ⟨_, _, h1, h⟩ := ok_bind h
  have hv := pbe_false _ hs _ _ h1
  have hs := zp_ok (B := EL0) (by z_prove) hs h1
  clear h1
  subst hv
  zbeta))

set_option hygiene false in
/-- `zrun`, with `ProfilingBufferEnabled` known to return `false`. -/
macro "zrun2" : tactic => `(tactic| (
  repeat (first
    | zsplit
    | pmbstep
    | pbestep
    | zstepB)
  all_goals first
    | (cases h; done)
    | (cases h; rfl)
    | (simp_all; done)
    | (cases h; simp_all)))

set_option maxHeartbeats 2000000 in
theorem spe_false (s : St) (hs : EL0 s) (a : Bool) (t : St)
    (h : (StatisticalProfilingEnabled () : M Bool) s = .ok a t) : a = false := by
  unfold StatisticalProfilingEnabled at h
  obtain ⟨_, _, h1, h⟩ := ok_bind h
  cases h1
  unfold StatisticalProfilingEnabled__1 at h
  zstep; zstep
  obtain ⟨v, _, h1, h⟩ := ok_bind h
  have hv : v = true := by
    clear h
    have h := h1
    clear h1
    obtain ⟨_, _, h2, h⟩ := ok_bind h
    have hs := zp_ok (B := EL0) (by z_prove) hs h2
    clear h2
    zbeta
    obtain ⟨_, _, h2, h⟩ := ok_bind h
    cases h2
    zbeta
    zsplit
    · obtain ⟨_, _, h2, h⟩ := ok_bind h
      cases h2
      zbeta
      zsplit
      · cases h; rfl
      · simp at hc
    · obtain ⟨_, _, h2, h⟩ := ok_bind h
      have hs := zp_ok (B := EL0) (by z_prove) hs h2
      clear h2
      zbeta
      zsplit
      · cases h; rfl
      · obtain ⟨_, _, h3, h⟩ := ok_bind h
        have := pbe_false _ hs _ _ h3
        subst this
        cases h; rfl
  have hs := zp_ok (B := EL0) (by z_prove) hs h1
  clear h1
  subst hv
  zbeta
  zrun

/-- The rule `EL0/Gen.lean` uses for `StatisticalProfilingEnabled () >>= k` from `EL0`. -/
theorem zp_speOff_bind {B : St → Prop} {β : Type} (k : Bool → M β)
    (hq : ZPS EL0 EL0 (StatisticalProfilingEnabled () : M Bool)) (hk : ZPS EL0 B (k false)) :
    ZPS EL0 B ((StatisticalProfilingEnabled () : M Bool) >>= k) :=
  zp_speEnabled_bind k spe_false hq hk

end IsaWitness.Std.MemModel.Bridge.EL0
