/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S09P02

@[expose] public noncomputable section

/-! # Debug/profiling off: `SPEBranch` is quiet (O1, `speBranch`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS
open IsaWitness.Std.Exception.Drive (Same)

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

theorem spe_contract_local (s t : State)
    (h : Answers (StatisticalProfilingEnabled ()) s false) (hs : Same s t) :
    ∃ u, StatisticalProfilingEnabled () t = .ok false u ∧ u.regs = t.regs ∧ u.mem = t.mem ∧
      u.events = t.events := by
  obtain ⟨u, hu, hr, hm, _, he⟩ := h t hs
  exact ⟨u, hu, hr, hm, he⟩

set_option maxHeartbeats 2000000 in
set_option pilot.evalCompositionalNative false in
set_option pilot.contracts "IsaWitness.Std.Debug.Off.spe_contract_local" in
drive_interface speBranch_native, speBranch_eq, speBranch_spec : fun (s : State)
    (h : Answers (StatisticalProfilingEnabled ()) s false)
    (tg : BitVec 64) (bt : BranchType) (c tk : Bool) => SPEBranch tg bt c tk s

set_option maxHeartbeats 2000000 in
theorem speBranch_quiet [hMF : IsaWitness.ModelIface.ModelFacts.ForArch] (s : State) (h : Off s)
    (tg : BitVec 64) (bt : BranchType) (c tk : Bool) :
    Quiet (SPEBranch tg bt c tk) s () := by
  have hr := speBranch_spec s h.speOff tg bt c tk
  off_quiet hr keep CsAuto.ArmFull.Functions.SPEBranch tg bt c tk

end IsaWitness.Std.Debug.Off
