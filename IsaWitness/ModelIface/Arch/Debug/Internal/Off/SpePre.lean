/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Core.Tools.Helpers.Model.Closure.CSKeep.AbsTactic
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S06P00
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S07P00
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S08P00
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S09P00
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S09P01
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S09P02
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S09P03
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S10P00
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S10P01
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S10P02
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S10P03
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S10P04

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # Debug/profiling off: `SPEPreExecution` is quiet (O2, pre-execution hook). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS

namespace IsaWitness.Std.Debug.Off

private theorem speEnabled_csKeep : CsKeep (StatisticalProfilingEnabled ()) := by
  unfold StatisticalProfilingEnabled
  cs_free_abs

theorem spePre_quiet (s : State) (h : Off s) : Quiet (SPEPreExecution ()) s () := by
  obtain ⟨u, hu, hregs, hmem, htags, hevents⟩ := h.speOff s ⟨rfl, rfl, rfl, rfl⟩
  have hcs : u.choiceState = s.choiceState := cs_of_run speEnabled_csKeep hu
  refine ⟨u, ?_, hmem, htags, hevents, hcs, ?_⟩
  · unfold SPEPreExecution
    simp only [bind, EStateM.bind, hu, Bool.false_eq_true, ite_false, pure, EStateM.pure]
  · rw [hregs]; footprint_frame

end IsaWitness.Std.Debug.Off
end
