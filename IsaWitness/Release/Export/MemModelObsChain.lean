/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelConformance
open IsaWitness.Std.MemModel.Bridge (RunTrace)
public section
open IsaWitness.Release
/-! The run predicate sees the full fetch log. Replay uses the collapsed graph
only after consistency and boundary order have been checked with optional writes. -/

open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Kit.Closure (M St)

namespace IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open IsaWitness.Std.MemModel.Bridge.Thread

/-- **B5 run-level theorem**: `ConformsRunV2B C ExecutesRun` (as the sole memory-model premise,
plus `Covered armCls` / `InRange` on cycle logs) implies whole-run and per-cycle
observation-equals-replay from `memAt R i`. -/
theorem obs_chain_of_conformsRunV2B (C : ChipMemConfig)
    (ExecutesRun : RunTrace → Prop)
    (hconf : IsaWitness.Std.MemModel.Conformance.ConformsRunV2B C ExecutesRun)
    (R : RunTrace) (hR : ExecutesRun R)
    (hcov : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, Covered armCls e)
    (hrange : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, InRange e) :
    (asTrace R).bs.map rv = obsList (asTrace R) ∧
      ∀ (i : Nat) (x : HwTrace), R.steps[i]? = some (.cycle x) →
        (bytesOfLog armCls x.log (memAt R i) 0 0).map rv = obsList x := by
  obtain ⟨ex, hr, hc, hf⟩ := WriteBack.One.inputs (hconf R hR)
  exact ⟨WriteBack.linearize_obs_eq_replay_MT_internal R ex hr hc hf hcov hrange,
    fun i x hst => WriteBack.obs_chain_cycle_MT_internal R ex hr hc hf hcov hrange i x hst⟩

/-- **B5 → B6 bridge**: discharges `O-RunChain` for explicit accesses from `ConformsRunV2B`
(named premise); walk-read agreement with `memAt R i` (`hside`) remains an input (B7). Under
`ConformsRunV2B`, `ReadLogged p`, the log/obs conjuncts of `HwISA`, and `hside`, Sail's run of
`p` from `{s0 with mem := memAt R i}` matches the hardware run (ending with `memAt R (i + 1)`)
and logs `x.log`. -/
theorem run_userCycleSCRun_at_memAt {α : Type} (p : M α) (hp : ReadLogged p)
    (C : ChipMemConfig) (ExecutesRun : RunTrace → Prop)
    (hconf : IsaWitness.Std.MemModel.Conformance.ConformsRunV2B C ExecutesRun)
    (R : RunTrace) (hR : ExecutesRun R)
    (hcov : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, Covered armCls e)
    (hrange : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, InRange e)
    (i : Nat) (x : HwTrace) (hst : R.steps[i]? = some (.cycle x))
    (s0 : St) (m' : Mem)
    (hlog : newEvents {s0 with mem := m'} (p {s0 with mem := m'}) = x.log)
    (hobs : (bytesOfLog armCls x.log m' 0 0).map rv = obsList x)
    (hside : Side armCls m' (memAt R i) x.log) :
    p {s0 with mem := memAt R i} = withMem (memAt R (i + 1)) (p {s0 with mem := m'}) ∧
      newEvents {s0 with mem := memAt R i} (p {s0 with mem := memAt R i}) = x.log := by
  have hchain := (obs_chain_of_conformsRunV2B C ExecutesRun hconf R hR hcov hrange).2 i x hst
  let s : St := {s0 with mem := m'}
  have hagree : ReadsAgree s.mem (memAt R i) (newEvents s (p s)) := by
    rw [hlog]
    exact readsAgree_of_rv armCls x.log m' (memAt R i) 0 0 (hobs.trans hchain.symm) hside
  have hrun := hp.2 s (memAt R i) hagree
  rw [hlog] at hrun
  have hnext : replayWrites x.log (memAt R i) = memAt R (i + 1) :=
    (memAt_succ R i (.cycle x) hst).symm
  rw [hnext] at hrun
  refine ⟨hrun, ?_⟩
  rw [hrun]
  unfold newEvents
  rw [finSt_withMem]
  exact hlog

end IsaWitness.Std.MemModel.Bridge
