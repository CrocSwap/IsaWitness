/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.SystemTable
public import IsaWitness.Std.Release.Boundary.Defs
import all IsaWitness.Std.Release.Boundary.Defs
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Proof.S3Prefix
import all IsaWitness.Std.Cycle.Proof.S3LandScope
import all IsaWitness.Std.UserView.Cycle.Internal.SvcCycle
import all IsaWitness.Std.UserView.Fetch.Internal.CycleFetchWord
import all IsaWitness.Std.Cycle.SvcClassify
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception.SvcDecode
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
variable {real : Type} [SailReal real] {inv : InventoryWitnesses}
  {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}

theorem systemSupervisor_observed (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn w) (form : ExecForm real inv w sX r d cs)
    (mem : d.form ∈ systemSupervisor) : Release.Boundary.cycleSvcWord s = some w := by
  have henc : d.witness.spec.encode d.fields = w := by
    rcases form.2.2 with ⟨h, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩
    · exact s7_classify_sound inv w d h
    · exact classifyAbove_sound inv _ w d h
  have hm := d.witness.spec.encode_mask d.fields
  have hform : d.form = Forms.System.Svc.form := List.mem_singleton.mp mem
  rw [henc, hform] at hm
  have svc : IsSvcWord w = true := by
    unfold IsSvcWord
    apply beq_iff_eq.mpr
    rw [show Forms.System.Svc.form.mask = 0xffe0001f#32 by decide,
      show Forms.System.Svc.form.value = 0xd4000001#32 by decide] at hm
    exact hm
  obtain ⟨s4, ⟨req, s0, s1, s2, s3, draw, pend, reset, pref, addr⟩, fetch, _⟩ := reach
  have hs0 := cycleDraws_state draw
  subst s0
  have ready := userReadyCycle_to_stepReady H.ready H.hnoReset
  have after := takePending_false_stepReady ready pend
  rw [resetCheck_notReset s1 after.btt] at reset
  cases reset
  obtain ⟨raw, path, rfl⟩ := reachesPending_of_cycleDraws ready.off draw
  have obs : cycleA64Word s = some w := by
    refine cycleA64Word_iff.mpr ⟨raw, s, s1, sF, path, pend,
      svcFetchRun_of_actual after.cycle.edesrZero pref ?_⟩
    simpa only [Bind.bind, EStateM.bind, addr] using fetch
  unfold Release.Boundary.cycleSvcWord
  rw [obs]
  simp only [svc, ite_true]

end
end IsaWitness.Std.Cycle.Proof
