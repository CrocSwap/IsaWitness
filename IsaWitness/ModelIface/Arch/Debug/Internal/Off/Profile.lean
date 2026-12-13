/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Pmu
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Brbe
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.LoadStore
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.SpeBranch
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.SetDataVA

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # O1: every profiling call of the step schema is quiet with the units off, in a user-level
  AArch64 context. -/

namespace IsaWitness.Std.Debug.Off

theorem profileOff : ProfileOffStmt := by
  intro s op h hu
  cases op with
  | speBranch tg bt c tk => exact speBranch_quiet s h tg bt c tk
  | brbeBranch bt c tg => exact brbe_quiet s h bt c tg
  | speSampleExtendedLoadStore ar ex at' l => exact loadStore_quiet s ar ex at' l
  | speSetDataVA va => exact setDataVA_quiet s hu va
  | pmuEvent ev => exact pmu_quiet s h hu ev
  | speOnIsb pc =>
    change Quiet (ProfOp.speOnIsb pc).run s ()
    rw [ProfOp.run_speOnIsb]
    exact speBranch_quiet s h _ .BranchType_DIR false false

end IsaWitness.Std.Debug.Off
