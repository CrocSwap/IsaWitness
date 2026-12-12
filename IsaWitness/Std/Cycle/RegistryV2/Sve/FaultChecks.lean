/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Sve.FaultFrame
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Inventory
public import IsaWitness.Std.Cycle.RegistryV2.Sve.Consumer
public import IsaWitness.Std.Cycle.Proof.S3CensusFp
public import IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3Exact.Defs
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.ReadAbort
import all IsaWitness.Std.Cycle.Outcome

namespace IsaWitness.Std.RegistryV2.Sve
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView IsaWitness.Std.Cycle
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

private theorem sub {k : Key model} (e : Entry k) : ∀ b ∈ faultFrame e, b ∈ censusU := by
  intro b hb
  rcases List.mem_insert_iff.mp hb with rfl | hw
  · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  · exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (of_decide_eq_true (List.mem_filter.mp hw).2)))

private theorem incl {cs : List CallKind} (h : cs.all (fun c => decide (c ∈ stageCalls)) = true) :
    ∀ c ∈ cs, c ∈ stageCalls := fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc)

private theorem check {k : Key model} (e : Entry k)
    (hl : e.program.lawful = false)
    (hc : ∀ c ∈ e.program.calls, c ∈ stageCalls)
    (hd : (faultFrame e).Pairwise (fun a b => LocAlg.overlap a b = false ∧ LocAlg.overlap b a = false))
    (hn : (faultFrame e).Nodup) :
    e.program.lawful = false ∧ (∀ c ∈ e.program.calls, c ∈ stageCalls) ∧ WriteFpOK (faultFrame e) := by
  have hp := S3CensusFpCore.pairwise_disj_of hd
  exact ⟨hl, hc, S3CensusFpCore.writeFpOKDedup_of_sub censusU_ok (sub e) hp hn, hp, hn⟩

public theorem faultChecks :
    Census inventory (fun _ e => e.program.lawful = false ∧
      (∀ c ∈ e.program.calls, c ∈ stageCalls) ∧ WriteFpOK (faultFrame e)) := by
  refine install_census (base := fun _ => none) (R := Empty) empty bundle ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals
    apply check
    · rfl
    · apply incl; decide +kernel
    · decide +kernel
    · decide +kernel

end IsaWitness.Std.RegistryV2.Sve
