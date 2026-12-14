/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.Off.Base
public import IsaWitness.ModelIface.Arch.Choice.Internal.Kept.S08P00
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # Debug/profiling off: `SPESetDataVirtualAddress` is quiet (O1, `speSetDataVA`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure.CS IsaWitness.Std.Kit.Core.ObservationFrame

namespace IsaWitness.Std.Debug.Off
set_option maxRecDepth 100000

def memTagsEvProj (s : State) := (s.mem, s.tags, s.events)

theorem occLabel_mte_frame (site : Nat) :
    Preserves memTagsEvProj (PreSail.occLabel site : SailM ChoiceLabel) :=
  fun _ => rfl

set_option maxHeartbeats 500000 in
set_option maxRecDepth 2048 in
set_option isawitness.sourceFrame.projectionFacts
  "IsaWitness.Std.Debug.Off.occLabel_mte_frame" in
source_projection_frame setDataVA_mte_frame :
  (fun (va : BitVec 64) => SPESetDataVirtualAddress va) using memTagsEvProj

theorem setDataVA_quiet (s : State) (hu : UserCtx s) (va : BitVec 64) :
    Quiet (SPESetDataVirtualAddress va) s () := by
  have hok : IsaWitness.Std.Regime.effTbiOk s = true :=
    hMF.Model_Regime.effTbiOk_of s hu.noAArch32Above
  have htbi : EffectiveTBI va false EL0 s =
      .ok (IsaWitness.Std.Regime.effTbi0 va false s).1
        (IsaWitness.Std.Regime.effTbi0 va false s).2 :=
    hMF.Model_Regime.effTbi0_run va false s hok
  have hregs : (IsaWitness.Std.Regime.effTbi0 va false s).2.regs = s.regs :=
    hMF.Model_Regime.effTbi0_regs va false s
  have himp : ∃ b : Bool, (__IMPDEF_boolean "SPE non-tbi tag is zero" : SailM Bool)
      (IsaWitness.Std.Regime.effTbi0 va false s).2 =
      .ok b (IsaWitness.Std.Regime.effTbi0 va false s).2 := by
    unfold __IMPDEF_boolean ImpDefBool
    simp only [beq_iff_eq, String.reduceEq, decide_false, Bool.false_eq_true, ite_false,
      PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get, bind, EStateM.bind,
      pure, EStateM.pure]
    exact ⟨_, rfl⟩
  obtain ⟨b, himp⟩ := himp
  have hrun_step : ∃ t : State, SPESetDataVirtualAddress va s = .ok () t ∧
      Footprint.restore CycleAmbient s.regs t.regs = s.regs := by
    unfold SPESetDataVirtualAddress
    simp only [bind, EStateM.bind, PreSail.readReg, PreSail.writeReg, get, getThe,
      MonadStateOf.get, EStateM.get, modify, modifyGet, MonadStateOf.modifyGet,
      Register.PSTATE, hu.el0, show (0#2 : BitVec 2) = EL0 from rfl, htbi, himp,
      pure, EStateM.pure]
    split
    · refine ⟨_, rfl, ?_⟩
      simp only [hregs]; footprint_frame
    · refine ⟨_, rfl, ?_⟩
      simp only [hregs]; footprint_frame
  obtain ⟨t, hrun, hfp⟩ := hrun_step
  have hmte := success_projection memTagsEvProj _ (setDataVA_mte_frame va) s t () hrun
  have hcs := cs_of_run (CsAuto.ArmFull.Functions.SPESetDataVirtualAddress va) hrun
  exact ⟨t, hrun, congrArg Prod.fst hmte, congrArg (fun p => p.2.1) hmte,
    congrArg (fun p => p.2.2) hmte, hcs, hfp⟩

end IsaWitness.Std.Debug.Off
