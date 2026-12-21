/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.L3A.MappedStore.Defs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.L3A.MappedScope
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopOk

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
namespace IsaWitness.Std.Leak.Split
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

drive_interface splitSpe_native, splitSpe_eq, splitSpe_spec :
  fun (s : State) (_hw : s.regs = start.regs) => StatisticalProfilingEnabled () s

theorem spe_disabled : Debug.Answers (StatisticalProfilingEnabled ()) start false := by
  intro t ht
  obtain ⟨hr,hm,hg,he⟩ := ht
  unfold Exception.Drive.Keeps
  rw [splitSpe_spec t hr]
  cases t
  simp only at hr hm hg he
  subst hr hm he
  refine ⟨?fin, ?hrun, ?r, ?m, ?g, ?e⟩
  case hrun => rfl
  all_goals rfl

end IsaWitness.Std.Leak.Split
