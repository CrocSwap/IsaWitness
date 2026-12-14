/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Debug.Internal.IsbProfileRun
public import IsaWitness.ModelIface.Arch.Interface.S3ProfileOff
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Pmu
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Brbe
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.LoadStore
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.SpeBranch
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.SetDataVA
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hIsb : IsaWitness.ModelIface.ModelFacts.Kit.Debug.Internal.IsbProfileRun.Facts]
include hMF

/-! # O1 + `call_profile_readinessDebug_of_off` (D1026): every `ProfOp` is quiet under
`Debug.Off` + `UserCtx` and preserves `readinessDebug`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Debug IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.ModelIface.Arch.S3ProfileOff

namespace IsaWitness.Std.Debug.Off
set_option autoImplicit false

theorem profileOff_pf (s : State) (op : ProfOp) (h : Off s) (hu : UserCtx s) :
    Quiet (Call.profile op).run s () := by
  cases op with
  | speBranch tg bt c tk => exact speBranch_quiet s h tg bt c tk
  | brbeBranch bt c tg => exact brbe_quiet s h hu bt c tg
  | speSampleExtendedLoadStore ar ex at' l => exact loadStore_quiet s ar ex at' l
  | speSetDataVA va => exact setDataVA_quiet s hu va
  | pmuEvent ev => exact pmu_quiet s h hu ev
  | speOnIsb pc =>
    change Quiet (ProfOp.speOnIsb pc).run s ()
    rw [hIsb.ProfOp_run_speOnIsb]
    exact speBranch_quiet s h _ .BranchType_DIR false false

theorem occLabel_rdbg_frame_prof (site : Nat) :
    Preserves readinessDebug (PreSail.occLabel site : SailM ChoiceLabel) :=
  fun _ => rfl

set_option maxHeartbeats 500000 in
set_option maxRecDepth 2048 in
set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Debug.Off.occLabel_rdbg_frame_prof" in
source_projection_frame speSetDataVA_rdbg_frame_prof :
  (fun (va : BitVec 64) => SPESetDataVirtualAddress va) using readinessDebug

set_option maxHeartbeats 500000 in
set_option maxRecDepth 2048 in
set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Debug.Off.occLabel_rdbg_frame_prof" in
source_projection_frame pmu_rdbg_frame_prof :
  (fun (ev : BitVec 16) => PMUEvent ev) using readinessDebug

set_option maxRecDepth 20000 in
theorem call_profile_readinessDebug_of_off_pf {u t : State} (hOff : Off u)
    (op : ProfOp) (hrun : (Call.profile op).run u = .ok () t) :
    readinessDebug t = readinessDebug u := by
  cases op with
  | speBranch target bt cond taken =>
    have hspec := speBranch_spec u hOff.speOff target bt cond taken
    simp only [Call.run, ProfOp.run] at hrun
    rw [hspec] at hrun
    repeat' (split at hrun)
    all_goals (injection hrun with _ hEq; subst hEq; rfl)
  | brbeBranch bt cond target =>
    obtain ⟨w, hspec, hregs, _, _, _, _⟩ := brbe_spec u hOff.brbeOff bt cond target
    simp only [Call.run, ProfOp.run] at hrun
    rw [hspec] at hrun
    injection hrun with _ hEq
    subst hEq
    simp only [readinessDebug, hregs]
    rfl
  | speSampleExtendedLoadStore ar ex at' l =>
    have hspec := loadStore_spec u ar ex at' l
    simp only [Call.run, ProfOp.run] at hrun
    rw [hspec] at hrun
    repeat' (split at hrun)
    all_goals
      injection hrun with _ hEq
      subst hEq
      simp only [readinessDebug]
      rfl
  | speSetDataVA va =>
    exact success_projection readinessDebug _ (speSetDataVA_rdbg_frame_prof va) u t () hrun
  | pmuEvent ev =>
    exact success_projection readinessDebug _ (pmu_rdbg_frame_prof ev) u t () hrun
  | speOnIsb pc =>
    have hspec := speBranch_spec u hOff.speOff (BitVec.addInt pc 4) .BranchType_DIR false false
    simp only [Call.run, hIsb.ProfOp_run_speOnIsb] at hrun
    rw [hspec] at hrun
    repeat' (split at hrun)
    all_goals (injection hrun with _ hEq; subst hEq; rfl)

end IsaWitness.Std.Debug.Off
