/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.CycleEpilogueDefs
public import IsaWitness.ModelIface.Step.Interface.Ready
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Step.Cycle.Internal.CycleAssembly

open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Step.Export.UserFp
set_option autoImplicit false
public section
variable [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  {s t : State} {el : BitVec 2} {rec : ExceptionRecord}

omit [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open] in
theorem routed (entry : CycleExecReady s) (enabled : SimdAccess.el2At s.regs = true) :
    ∃ u, EL2Enabled () s = .ok true u := by
  have run := Mem.el2_run s.regs entry.1.user.noAArch32Above entry.1.user.aa64el0 s rfl
  rw [enabled] at run
  exact ⟨_, run⟩

theorem epilogue (entry : CycleExecReady s)
    (receipt : Exception.Iesb.Receipt Exception.Iesb.entrySub el rec s.regs._PC 0 s t)
    (levels : el = EL1 ∨ el = EL2)
    (route : el = EL2 → ∃ u, EL2Enabled () s = .ok true u) : StepInt.CycleEpilogueReady t :=
  entry_epilogue_of_exec_at entry receipt (levels.imp id Or.inl) route

end
end IsaWitness.ModelIface.Step.Export.UserFp
