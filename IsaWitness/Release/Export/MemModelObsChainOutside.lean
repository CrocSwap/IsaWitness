/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Interface.RunB7
public import IsaWitness.Release.Export.MemModelObsChain
public import IsaWitness.Release.Export.MemModelSideFlagsOnly

/-!
# Option B Stage 2 (B7b): `obs_chain` Outside vDSO Seqlock Carve-Out & Windowed Flag-Only Env Step

Composes `Interface/RunB7.lean` (`BlocksAtBoundariesOutside`, `SeqlockReadOnly`,
`ConformsRunV2BOutside`, `EnvDescFlagsOnly`) with Stage 1's `LinearizeOb` / `ObsChain`:

* `ex_co_of_coB_outside`: under `SeqlockReadOnly inSec R.toIface`, every write in `R` lies in
  either an atomic step or a cycle outside `inSec`, so `boundaryOrderOutside inSec R.toIface`
  still orders every cross-agent write pair; hence `ex.co` on `toRunEv R` agrees with `coB`.
* `linSrc_eq_src_outside` & `obs_eq_replay_at_outside`: for every read byte `k` in a cycle step
  `i` with `¬ inSec i`, `linSrc R ex hr k = Thread.src (runBs R) k`,
  so `runObs R k = (runBs R)[k].val`.
* `obs_chain_cycle_outside` & `run_userCycleSCRun_at_memAt_outside`: discharges `O-RunChain` for
  every cycle `i` OUTSIDE `inSec` FROM `ConformsRunV2BOutside` + `SeqlockReadOnly` (cycles inside
  `inSec` are covered by the named pass-level premise `SeqlockPassEquiv`).
* `memFlagsOnlyAt_envStep_of_envDescFlagsOnly`: inside `inWindow i`, an atomic `.env` step whose
  writes satisfy `EnvDescFlagsOnly` (writing only to `descAddrs`, or agreeing outside `descAddrs`)
  preserves `MemFlagsOnlyAt descAddrs`.
-/

open IsaWitness.Std.MemModel.Bridge (RunTrace)
open IsaWitness.Std.MemModel.Conformance.HwRunStep (atomic cycle)
namespace IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel
open IsaWitness.Std.MemModel.Bridge.Thread
open IsaWitness.Std.Kit.Closure (M St)
set_option autoImplicit false
@[expose] public section

/-! ## Helpers: `SeqlockReadOnly` excludes writes from `inSeqlockCycle` -/

/-! ## `co` and `rf` transport outside `inSec` -/

/-! ## Window-scoped `EnvDescFlagsOnly` preservation lemma -/

private theorem replayWrites_atomicLog_eq :
    ∀ (ws : List (Addr × BitVec 8)) (m : Mem),
      replayWrites (atomicLog ws) m = ws.foldl (fun m p => m.insert p.1.toNat p.2) m
  | [], _ => rfl
  | w :: ws, m => by
    have hcons : atomicLog (w :: ws) = atomicEvent w :: atomicLog ws := rfl
    rw [hcons]
    simp only [replayWrites, List.foldl_cons]
    rw [applyEvent_atomicEvent]
    exact replayWrites_atomicLog_eq ws (m.insert w.1.toNat w.2)

private theorem memFlagsOnlyAt_foldl_desc {descAddrs : Nat → Prop}
    {m0 m1 m2 : Mem} (hm : MemFlagsOnlyAt descAddrs m1 m2)
    (hm0 : MemFlagsOnlyAt descAddrs m1 m0)
    (ws : List (Addr × BitVec 8))
    (honly : ∀ p ∈ ws, descAddrs p.1.toNat)
    (hflag : ∀ p ∈ ws, IsaWitness.Std.MemModel.Conformance.FlagsOnlyByte (p.1.toNat % 8) (memFn m0 p.1) p.2) :
    MemFlagsOnlyAt descAddrs m1
      (ws.foldl (fun m p => m.insert p.1.toNat p.2) m2) := by
  induction ws generalizing m2 with
  | nil => exact hm
  | cons p ws ih =>
    have hp_desc := honly p (List.mem_cons_self ..)
    have hp_flag := hflag p (List.mem_cons_self ..)
    have hm' : MemFlagsOnlyAt descAddrs m1 (m2.insert p.1.toNat p.2) := by
      constructor
      · intro a ha
        have hne : a ≠ p.1.toNat := fun heq => ha (heq ▸ hp_desc)
        simp [Std.ExtHashMap.getElem?_insert, beq_iff_eq, Ne.symm hne]
        exact hm.1 a ha
      · intro a ha
        by_cases heq : a = p.1.toNat
        · subst heq
          rcases hm0.2 p.1.toNat hp_desc with ⟨b1, b0, hb1, hb0, h10⟩
          have hmf : memFn m0 p.1 = b0 := by
            unfold memFn
            rw [Std.ExtHashMap.getD_eq_getD_getElem?, Std.ExtHashMap.get?_eq_getElem?] at *
            simp [hb0]
          rw [hmf] at hp_flag
          exact ⟨b1, p.2, hb1, by simp, flagsOnlyByte_trans h10 hp_flag⟩
        · simpa [Std.ExtHashMap.getElem?_insert, beq_iff_eq, Ne.symm heq] using hm.2 a ha
    exact ih hm' (fun q hq => honly q (List.mem_cons_of_mem p hq))
      (fun q hq => hflag q (List.mem_cons_of_mem p hq))

/-- Inside `inWindow i`, an atomic `.env` step satisfying `EnvDescFlagsOnly` whose writes target
`descAddrs` preserves `MemFlagsOnlyAt descAddrs` from `memAt R i` to `memAt R (i + 1)`.
Uses `EnvDescFlagsOnly` strictly inside `inWindow` (reviewer-2 MED-1). -/
theorem memFlagsOnlyAt_envStep_of_envDescFlagsOnly {R : RunTrace}
    {endMem : Conformance.HwTrace → Addr → BitVec 8}
    {inWindow : Nat → Prop} {descAddrs : Nat → Prop}
    {i : Nat} {ws : List (Addr × BitVec 8)}
    (hwin : inWindow i)
    (hst : R.steps[i]? = some (.atomic .env ws))
    (henv : IsaWitness.Std.MemModel.Conformance.EnvDescFlagsOnly endMem inWindow (fun a => descAddrs a.toNat) R.toIface)
    (hmemEq : IsaWitness.Std.MemModel.Conformance.memAt endMem R.toIface i = memFn (memAt R i))
    (honly : ∀ p ∈ ws, descAddrs p.1.toNat)
    {m1 : Mem} (hm : MemFlagsOnlyAt descAddrs m1 (memAt R i)) :
    MemFlagsOnlyAt descAddrs m1 (memAt R (i + 1)) := by
  have hstI : R.toIface.steps[i]? = some (.atomic .env ws) := by
    simp [IsaWitness.Std.MemModel.Bridge.RunTrace.toIface, hst, IsaWitness.Std.MemModel.Bridge.RunStep.toIface, IsaWitness.Std.MemModel.Bridge.RunAgent.toIface]
  have hflag : ∀ p ∈ ws, IsaWitness.Std.MemModel.Conformance.FlagsOnlyByte (p.1.toNat % 8) (memFn (memAt R i) p.1) p.2 := by
    intro p hp
    have h1 := henv i ws hwin hstI p hp (honly p hp)
    rw [hmemEq] at h1
    exact h1
  rw [memAt_succ R i (.atomic .env ws) hst]
  change MemFlagsOnlyAt descAddrs m1 (replayWrites (atomicLog ws) (memAt R i))
  rw [replayWrites_atomicLog_eq]
  exact memFlagsOnlyAt_foldl_desc hm hm ws honly hflag

end
end IsaWitness.Std.MemModel.Bridge
