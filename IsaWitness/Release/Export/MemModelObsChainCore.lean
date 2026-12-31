/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.MemModelLinearizeOb
open IsaWitness.Std.MemModel.Bridge (RunTrace)
public section
open Sail Sail.ConcurrencyInterfaceV1
open IsaWitness.Std.Kit.Closure (M St)

namespace IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel IsaWitness.Std.MemModel.Bridge
set_option autoImplicit false
open IsaWitness.Std.MemModel.Bridge.Thread

/-- `(bytesOfLog cls log m acc inst).map rv` is independent of the access and instruction
counters `acc` and `inst`. -/
theorem bytesOfLog_rv_indep_acc_inst (cls : AccCls) :
    ∀ (log : List Sail.ConcurrencyInterfaceV1.Event) (m : Std.ExtHashMap Nat (BitVec 8))
      (acc1 acc2 inst1 inst2 : Nat),
      (bytesOfLog cls log m acc1 inst1).map rv = (bytesOfLog cls log m acc2 inst2).map rv
  | [], _, _, _, _, _ => rfl
  | e :: es, m, acc1, acc2, inst1, inst2 => by
    cases e with
    | memRead pa size va kd tag =>
      cases kd with
      | AK_ifetch u =>
        exact bytesOfLog_rv_indep_acc_inst cls es m acc1 acc2 (inst1 + 1) (inst2 + 1)
      | _ =>
        simp only [bytesOfLog]
        split
        · rw [List.map_append, List.map_append, rv_reads_both, rv_reads_both,
            bytesOfLog_rv_indep_acc_inst cls es m (acc1 + 1) (acc2 + 1) inst1 inst2]
        · exact bytesOfLog_rv_indep_acc_inst cls es m acc1 acc2 inst1 inst2
    | memWrite pa size va kd val tag =>
      cases val with
      | none => exact bytesOfLog_rv_indep_acc_inst cls es m acc1 acc2 inst1 inst2
      | some v =>
        simp only [bytesOfLog]
        split
        · rw [List.map_append, List.map_append, rv_writes_scalable, rv_writes_scalable,
            bytesOfLog_rv_indep_acc_inst cls es (applyEvent m _) (acc1 + 1) (acc2 + 1) inst1 inst2]
        · exact bytesOfLog_rv_indep_acc_inst cls es (applyEvent m _) acc1 acc2 inst1 inst2
    | _ => exact bytesOfLog_rv_indep_acc_inst cls es m acc1 acc2 inst1 inst2

/-- **B5 per-cycle restriction**: under `RealizesRunV2`, `Cat.Consistent`, and
`BlocksAtBoundaries` (plus `Covered armCls` and `InRange` on every cycle log), cycle `i`'s
observed bytes equal the replay values of `x.log` starting from the chained sequential memory
`memAt R i`. -/
theorem obs_chain_cycle {v : Variant} (R : RunTrace)
    (ex : CandidateExec (IsaWitness.Std.MemModel.Conformance.RunEv R.toIface))
    (hr : IsaWitness.Std.MemModel.Conformance.RealizesRunV2 v R.toIface ex)
    (hc : Cat.Consistent v ex)
    (hbb : IsaWitness.Std.MemModel.Conformance.BlocksAtBoundaries v R.toIface ex)
    (hcov : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, Covered armCls e)
    (hrange : ∀ x, IsaWitness.Std.MemModel.Bridge.RunStep.cycle x ∈ R.steps → ∀ e ∈ x.log, InRange e)
    (i : Nat) (x : HwTrace) (hst : R.steps[i]? = some (.cycle x)) :
    (bytesOfLog armCls x.log (memAt R i) 0 0).map rv = obsList x := by
  have hi : i < R.steps.length := Nat.lt_of_not_ge fun hge => by
    simp [List.getElem?_eq_none hge] at hst
  have hget_st : R.steps[i]'hi = .cycle x := by
    simpa [List.getElem?_eq_getElem hi] using hst
  obtain ⟨acc', inst', hrun_get⟩ := runBs_at_step R ⟨i, hi⟩
  rw [bytesOfLog_rv_indep_acc_inst armCls x.log (memAt R i) 0 acc' 0 inst']
  have hwhole := linearize_obs_eq_replay R ex hr hc hbb hcov hrange
  have hlen : (bytesOfLog armCls x.log (memAt R i) acc' inst').length = x.bs.length :=
    bytesOfLog_length_indep armCls x.log (memAt R i) x.mem acc' 0 inst' 0
  apply List.ext_getElem (by simp [obsList, hlen])
  intro k hk1 hk2
  have hk_x : k < x.bs.length := by simpa [obsList] using hk2
  have hk_b : k < (bytesOfLog armCls x.log (memAt R i) acc' inst').length := hlen ▸ hk_x
  obtain ⟨hlt_run, hobs_eq⟩ := runObs_cycle_eq R i x hst ⟨k, hk_x⟩
  have hrun_k : (runBs R)[stepOffset R i + k]'hlt_run =
      (bytesOfLog armCls x.log (memAt R i) acc' inst')[k]'hk_b := by
    let ifin : Fin R.steps.length := ⟨i, hi⟩
    have hk_obs : k < (stepObsList R.steps[ifin]).length := by
      change k < (stepObsList (R.steps[i]'hi)).length
      rw [hget_st]; simp [stepObsList, hk_x]
    have h1 := hrun_get ⟨k, hk_obs⟩ hlt_run
    have hlog_eq : stepLog R.steps[(⟨i, hi⟩ : Fin R.steps.length)] = x.log := by
      change stepLog (R.steps[i]'hi) = x.log; rw [hget_st]; rfl
    exact h1.trans (List.getElem_of_eq
      (congrArg (fun l => bytesOfLog armCls l (memAt R i) acc' inst') hlog_eq) _)
  have hwhole_k := congrArg (fun l => l[stepOffset R i + k]?) hwhole
  have hlt1 : stepOffset R i + k < ((asTrace R).bs.map rv).length := by
    simpa [asTrace] using hlt_run
  have hlt2 : stepOffset R i + k < (obsList (asTrace R)).length := by
    simpa [obsList, asTrace] using hlt_run
  rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at hwhole_k
  injection hwhole_k with hwhole_eq
  simp only [List.getElem_map, obsList, List.getElem_ofFn] at hwhole_eq ⊢
  have hw_eq : ((bytesOfLog armCls x.log (memAt R i) acc' inst')[k]'hk_b).isWrite =
      x.bs[k].isWrite :=
    (bytesOfLog_meta_indep armCls x.log (memAt R i) x.mem acc' 0 inst' 0 k hk_b).1
  have hwhole_eq' : rv ((runBs R)[stepOffset R i + k]'hlt_run) =
      if ((runBs R)[stepOffset R i + k]'hlt_run).isWrite then none
      else some (runObs R ⟨stepOffset R i + k, hlt_run⟩) := hwhole_eq
  rw [hrun_k, hobs_eq, hw_eq] at hwhole_eq'
  exact hwhole_eq'

end IsaWitness.Std.MemModel.Bridge
