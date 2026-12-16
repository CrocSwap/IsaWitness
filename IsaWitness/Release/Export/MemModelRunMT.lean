/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelRunB
public import IsaWitness.Std.MemModel.Bridge.Export.Concurrency
public section
/-!
# Release Export: N-thread run-level memory consumer (Lane CO, stage C1)

Generalises Option B's B6 consumer (`MemModelRunB.seqAArch64_memory_of_run_B`) from one user
thread to N user threads sharing one candidate execution. A run is a `SailRunB` plus the user
thread `thr i` of each cycle step; the conclusion is Option B's `SeqRunMemB` unchanged (every
cycle of every thread runs Sail's `__TopLevel` from the chained sequential memory `memAt`).

* `seqRunMemB_of_crossAgentForward`: the generic form, from ANY family of realising executions
  that are `Cat.Consistent` and satisfy `CrossAgentForward` (stage C3 supplies one from data-race
  freedom and an hb-compatible step order).
* `seqAArch64_memory_of_run_MT`: from the N-thread boundary premise `ConformsRunMTB`.

Trust accounting as in B6: `SideAt` (walk-read agreement) and `OSAtomicObligation` stay explicit;
`O-RunChain` for explicit accesses is discharged from the named N-thread premise.
-/

namespace IsaWitness.Release.Export.MemModelRunMT
set_option autoImplicit false
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
open IsaWitness.Release.Export.MemModelRunB

/-- Executed N-thread generic runs of an executed-run predicate over (`SailRunB`, thread map). -/
@[expose] def RunOfMT (ExecutesRun : SailRunB → (Nat → Nat) → Prop)
    (R' : Conformance.HwRunTraceMT) : Prop :=
  ∃ R thr, ExecutesRun R thr ∧ R' = ⟨R.toIface, thr⟩

/-- Executed generic runs (threads forgotten), for the OS/environment atomicity obligation. -/
@[expose] def RunOfMTRun (ExecutesRun : SailRunB → (Nat → Nat) → Prop)
    (R' : Conformance.HwRunTrace) : Prop :=
  ∃ R thr, ExecutesRun R thr ∧ R' = R.toIface

/-- **Generic N-thread consumer**: any `Cat.Consistent` N-thread realisation satisfying
`CrossAgentForward` gives `SeqRunMemB` for every executed run. -/
theorem seqRunMemB_of_crossAgentForward {real : Type} [Sail.SailReal real] (v : Variant)
    (ExecutesRun : SailRunB → (Nat → Nat) → Prop)
    (StepOK : Conformance.HwRunTrace → Nat → Prop)
    (hex : ∀ R thr, ExecutesRun R thr →
      ∃ ex : CandidateExec (Conformance.RunEv R.toBridge.toIface),
        Conformance.RealizesRunMT v R.toBridge.toIface thr ex ∧ Cat.Consistent v ex ∧
          Conformance.CrossAgentForward R.toBridge.toIface thr ex)
    (hlog : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') →
      newEvents {s0 with mem := m'}
        (ArmFull.Functions.__TopLevel (real := real) () {s0 with mem := m'}) = x.log)
    (hobs : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') →
      (Thread.bytesOfLog Thread.armCls x.log m' 0 0).map rv = obsList x)
    (hside : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') → SideAt R i x m')
    (hcov : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') → ∀ e ∈ x.log, Thread.InRange e)
    (hos : Conformance.OSAtomicObligation (RunOfMTRun ExecutesRun) StepOK) :
    ∀ R thr, ExecutesRun R thr → SeqRunMemB (real := real) StepOK R := by
  intro R thr hR i st hst
  obtain ⟨ex, hr, hc, hfwd⟩ := hex R thr hR
  have hcovB : ∀ x, RunStep.cycle x ∈ R.toBridge.steps →
      ∀ e ∈ x.log, Thread.Covered Thread.armCls e := by
    intro x hx
    rcases List.mem_map.1 hx with ⟨st', hst', heq⟩
    cases st' with
    | atomic _ _ => simp [SailStepB.toBridge] at heq
    | cycle x' s0' m'' =>
      simp only [SailStepB.toBridge, RunStep.cycle.injEq] at heq
      subst heq
      rcases List.getElem_of_mem hst' with ⟨j, hj, hget⟩
      have hget? : R.steps[j]? = some (SailStepB.cycle x' s0' m'') := by
        rw [List.getElem?_eq_getElem hj, hget]
      exact hcov R thr hR j x' s0' m'' hget?
  have hrangeB : ∀ x, RunStep.cycle x ∈ R.toBridge.steps →
      ∀ e ∈ x.log, Thread.InRange e := by
    intro x hx
    rcases List.mem_map.1 hx with ⟨st', hst', heq⟩
    cases st' with
    | atomic _ _ => simp [SailStepB.toBridge] at heq
    | cycle x' s0' m'' =>
      simp only [SailStepB.toBridge, RunStep.cycle.injEq] at heq
      subst heq
      rcases List.getElem_of_mem hst' with ⟨j, hj, hget⟩
      have hget? : R.steps[j]? = some (SailStepB.cycle x' s0' m'') := by
        rw [List.getElem?_eq_getElem hj, hget]
      exact hrange R thr hR j x' s0' m'' hget?
  cases st with
  | cycle x s0 m' =>
    have hstB : R.toBridge.steps[i]? = some (.cycle x) := by
      simp [SailRunB.toBridge, hst, SailStepB.toBridge]
    exact run_userCycleSCRun_at_memAt_MT (ArmFull.Functions.__TopLevel (real := real) ())
      (topLevel_readLogged ()) R.toBridge ex hr hc hfwd hcovB hrangeB i x hstB s0 m'
      (hlog R thr hR i x s0 m' hst) (hobs R thr hR i x s0 m' hst) (hside R thr hR i x s0 m' hst)
  | atomic who ws =>
    have hstB : R.toBridge.steps[i]? = some (.atomic (atomicAgentToBridge who) ws) := by
      simp [SailRunB.toBridge, hst, SailStepB.toBridge]
    have hwho : (atomicAgentToBridge who).toIface = who := by cases who <;> rfl
    have hstepI : R.toIface.steps[i]? = some (.atomic who ws) := by
      simp [SailRunB.toIface, RunTrace.toIface, SailRunB.toBridge, hst, SailStepB.toBridge,
        RunStep.toIface, hwho]
    refine ⟨?_, hos _ ⟨R, thr, hR, rfl⟩ i who ws hstepI⟩
    rw [Bridge.memAt_succ R.toBridge i _ hstB]
    exact memFn_replayWrites_atomicLog ws (Bridge.memAt R.toBridge i)

/-- **C1.3 N-thread Release consumer**: from the N-thread boundary premise `ConformsRunMTB`
(the run's step order is an instruction-granularity interleaving that no hardware `ob` cycle
contradicts), every cycle of every user thread runs Sail's `__TopLevel` from the chained
sequential memory. -/
theorem seqAArch64_memory_of_run_MT {real : Type} [Sail.SailReal real] (C : ChipMemConfig)
    (ExecutesRun : SailRunB → (Nat → Nat) → Prop)
    (StepOK : Conformance.HwRunTrace → Nat → Prop)
    (hC2 : Conformance.ConformsRunMTB C (RunOfMT ExecutesRun))
    (hlog : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') →
      newEvents {s0 with mem := m'}
        (ArmFull.Functions.__TopLevel (real := real) () {s0 with mem := m'}) = x.log)
    (hobs : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') →
      (Thread.bytesOfLog Thread.armCls x.log m' 0 0).map rv = obsList x)
    (hside : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') → SideAt R i x m')
    (hcov : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') →
      ∀ e ∈ x.log, Thread.Covered Thread.armCls e)
    (hrange : ∀ R thr, ExecutesRun R thr → ∀ (i : Nat) x s0 m',
      R.steps[i]? = some (SailStepB.cycle x s0 m') → ∀ e ∈ x.log, Thread.InRange e)
    (hos : Conformance.OSAtomicObligation (RunOfMTRun ExecutesRun) StepOK) :
    ∀ R thr, ExecutesRun R thr → SeqRunMemB (real := real) StepOK R := by
  refine seqRunMemB_of_crossAgentForward C.variant ExecutesRun StepOK ?_ hlog hobs hside hcov
    hrange hos
  intro R thr hR
  obtain ⟨ex, hr, hc, hbb⟩ := hC2 ⟨R.toIface, thr⟩ ⟨R, thr, hR, rfl⟩
  exact ⟨ex, hr, hc, crossAgentForward_of_blocks hr hbb⟩

end IsaWitness.Release.Export.MemModelRunMT
