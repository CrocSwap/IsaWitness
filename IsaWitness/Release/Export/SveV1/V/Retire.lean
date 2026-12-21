/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleExecuteFrames
public import IsaWitness.ModelIface.Step.Export.SveV1.V.End
public import IsaWitness.Cycle.Interface.SveV1.C
import IsaWitness.ModelIface.Step.Export.HalfA4

public section
open Sail ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open IsaWitness.Std.UserView
open IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem ambientBanks {r q : Regs} (h : Footprint.restore CycleAmbient r q = r) :
    q.PSTATE = r.PSTATE ∧ q.gpr = r.gpr ∧ q.SP_EL0 = r.SP_EL0 ∧
    q._Z = r._Z ∧ q._P = r._P ∧ q._FFR = r._FFR := by
  have keep := congrArg (fun b : Regs => (b.PSTATE, b.gpr, b.SP_EL0, b._Z, b._P, b._FFR)) h
  simp only [CycleAmbient, Footprint.restore, List.foldl_cons, List.foldl_nil,
    Loc.copy, Prod.mk.injEq] at keep
  exact keep

/-- A successful ordinary retirement preserves all user data banks and NZCV.
The PMU may change its own counters. -/
theorem retireBanks [IsaWitness.ModelIface.Step.StepFacts]
    {t u final : State} (phase : CycleExecReady t)
    (pmu : retireEvent t = .ok () u) (done : userEnd u = .ok () final) :
    final.regs.gpr = t.regs.gpr ∧ final.regs._P = t.regs._P ∧ final.regs._Z = t.regs._Z ∧
    final.mem = t.mem ∧ final.tags = t.tags ∧ final.regs._FFR = t.regs._FFR ∧
    final.regs.SP_EL0 = t.regs.SP_EL0 ∧
    final.regs.PSTATE.N = t.regs.PSTATE.N ∧ final.regs.PSTATE.Z = t.regs.PSTATE.Z ∧
    final.regs.PSTATE.C = t.regs.PSTATE.C ∧ final.regs.PSTATE.V = t.regs.PSTATE.V := by
  unfold retireEvent at pmu
  obtain ⟨_, event, mem, tags, _, _, frame⟩ :=
    Debug.Off.pmu_quiet t phase.1.off phase.1.user PMU_EVENT_INST_RETIRED
  rw [pmu] at event
  cases event
  obtain ⟨ps, gpr, sp, z, p, ffr⟩ := ambientBanks frame
  obtain ⟨_, retired, step⟩ := IsaWitness.ModelIface.Step.Export.InstructionFacts.Cycle.CycleExecuteFrames.pmu_ready t phase.1 PMU_EVENT_INST_RETIRED
  rw [pmu] at retired
  cases retired
  obtain ⟨_, _, g, pred, vec, fault, stack, n, zero, c, v, m, tag⟩ :=
    endControls step.off.speIdle done
  rw [ps] at n zero c v
  exact ⟨g.trans gpr, pred.trans p, vec.trans z, m.trans mem, tag.trans tags,
    fault.trans ffr, stack.trans sp, n, zero, c, v⟩

end IsaWitness.Std.SveV1
