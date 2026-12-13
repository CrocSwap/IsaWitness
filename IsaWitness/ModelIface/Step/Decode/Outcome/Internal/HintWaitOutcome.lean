/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.WfxTrapEntry
public import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.SystemControlNoME
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.LoadStore.Align
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Align.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Regs.SP
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Memory.Defs.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.Memory.Internal.MemStep
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.Outcome
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.WfxTrapEntry

public import IsaWitness.ModelIface.Step.Decode.Outcome.Internal.HintCycleReady
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.HintWfeNoME
public import IsaWitness.ModelIface.Step.Decode.Forms.Internal.HintWfiNoME
public import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryBodyOutcome
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.HintWfeNoME
import IsaWitness.ModelIface.Step.Decode.Forms.Internal.HintWfiNoME
import IsaWitness.ModelIface.Step.Decode.SysReg.Internal.WfxWait
import IsaWitness.ModelIface.Step.Decode.Memory.Internal.MemoryBodyOutcome
public import IsaWitness.ModelIface.Step.Shims
variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section

/-! Source-level WFE and WFI trap checks, wait operations, and exact EL0 cascade. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false

def WaitTrapOutcome (event : Bool) (r : Regs) : Prop :=
  ∀ el (t : State), t.regs = r →
    (el = EL1 ∨ (el = EL2 ∧ el2At r = true) ∨ (el = EL3 ∧ hasEL3 r = true)) →
    ∃ final, AArch64_WFxTrap (wfxType event) el t = .error (.User (.Error_ExceptionTaken ())) final
        ∧ CycleEpilogueReady final


private theorem waitTrapEdge_of_outcome {event : Bool} {r : Regs} (h : WaitTrapOutcome event r) :
    WaitTrapEdge event r := by
  intro el t same possible
  obtain ⟨u, runTrap, _⟩ := h el t same possible
  exact ⟨u, runTrap⟩

private theorem hintBody_eq {a b : EStateM.Result (Sail.Error exception) State Unit} (eq : a = b)
    (h : MemoryBodyOutcome CycleExecReady b) : MemoryBodyOutcome CycleExecReady a := eq ▸ h

theorem waitAction_ready (event : Bool) (timeout : Int) (s : State) (phase : CycleExecReady s) :
    MemoryBodyOutcome CycleExecReady (waitAction event timeout s) := by
  have sampled := cycleExecReady_sameRegs (bump_regs 8 s) phase
  obtain ⟨poll, polled⟩ := timeout_run s timeout
  cases event <;> cases enabled : featureAt s.regs .FEAT_WFxT <;>
    cases flag : (Register.EventRegister.get s.regs == 1#1) <;> cases poll <;>
    simp only [waitAction, WaitForEvent, WaitForInterrupt, HaveFeatWFxT, feature_run, enabled,
      IsEventRegisterSet, PreSail.readReg_apply, Bind.bind, EStateM.bind, EStateM.pure, pure,
      flag, polled, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          EnterLowPowerState]
  all_goals refine .inl ⟨(), _, rfl, ?_⟩
  all_goals first
    | exact phase
    | exact sampled
    | exact cycleExecReady_DormantCtlReg _ _ (cycleExecReady_IsWFEsleep _ true phase)
    | exact cycleExecReady_DormantCtlReg _ _ (cycleExecReady_IsWFEsleep _ true sampled)
    | exact cycleExecReady_DormantCtlReg _ _ (cycleExecReady_IsWFIsleep _ true phase)
    | exact cycleExecReady_DormantCtlReg _ _ (cycleExecReady_IsWFIsleep _ true sampled)

private theorem wfx_continue_ready (event : Bool) (el : BitVec 2) (t : State) (r : Regs)
    (checked : t.regs = r) (cfg : ReadyBtiStep.ExecutionConfig r)
    (possible : el = EL1 ∨ (el = EL2 ∧ el2At r = true) ∨ (el = EL3 ∧ hasEL3 r = true))
    (trap : WaitTrapOutcome event r) (next : SailM Unit)
    (rest : ∀ u, u.regs = r → MemoryBodyOutcome CycleExecReady (next u)) :
    MemoryBodyOutcome CycleExecReady ((AArch64_CheckForWFxTrap el (wfxType event) >>= fun _ =>
                                       next) t) :=
      by
  let t' := wfxTrapCheckState el t
  have actual := checkWfxTrap_run event el t (checked.symm ▸ cfg) (checked.symm ▸ possible)
  have stable : t'.regs = r := (wfxTrapCheckState_regs el t).trans checked
  cases active : wfxTrapControl event el t.regs
  · rw [active] at actual
    exact hintBody_eq (show EStateM.bind _ _ t = next t' by rw [EStateM.bind]; rw [actual]; rfl)
      (rest t' stable)
  · rw [active] at actual
    obtain ⟨final, ran, endReady⟩ := trap el t' stable possible
    refine .inr ⟨final, ?_, endReady⟩
    simp only [Bind.bind, EStateM.bind, actual, ↓reduceIte]
    have exactTrap := ran
    dsimp only [t'] at exactTrap
    rw [exactTrap]

private theorem wfx_finish_ready (event : Bool) (timeout : Int) (r : Regs) (t : State)
    (checked : t.regs = r) (cfg : ReadyBtiStep.ExecutionConfig r) (trap : WaitTrapOutcome event r)
    (ready : ∀ u : State, u.regs = r → CycleExecReady u) :
    MemoryBodyOutcome CycleExecReady
        ((do if ← HaveEL EL3 then AArch64_CheckForWFxTrap EL3 (wfxType event)
                                          waitAction event timeout : SailM Unit) t) := by
  have check := Regime.haveEL_run EL3 t
  rw [checked, haveEL3_eq r cfg.noAArch32Above] at check
  cases present : hasEL3 r
  · exact hintBody_eq (by simp only [Bind.bind, EStateM.bind, check, present,
      Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]) (waitAction_ready event timeout t (ready
          t checked))
  · exact hintBody_eq (by simp only [Bind.bind, EStateM.bind, check, present, ↓reduceIte])
      (wfx_continue_ready event EL3 t r checked cfg (.inr (.inr ⟨rfl, present⟩))
        trap (waitAction event timeout) (fun u same => waitAction_ready event timeout u
                                         (ready u same)))

theorem wfxCascade_ready (event : Bool) (timeout : Int) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (trap : WaitTrapOutcome event s.regs) :
    CycleExecReady s → MemoryBodyOutcome CycleExecReady (wfxCascade event timeout s) := by
  intro phase
  have ready (u : State) (same : u.regs = s.regs) : CycleExecReady u :=
    cycleExecReady_sameRegs same phase
  unfold wfxCascade
  apply wfx_continue_ready event EL1 s s.regs rfl cfg (.inl rfl) trap
  intro t same
  let el2State := BtiStep.bumpsState (el2Sites s.regs) t
  have ran2 : EL2Enabled () t = .ok (el2At s.regs) el2State := by
    have h := el2Query_run t (same.symm ▸ cfg.noAArch32Above) (same.symm ▸ cfg.aa64el0)
    simpa only [same] using h
  have stable2 : el2State.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans same
  let hostState := BtiStep.bumpsState (hostSites s.regs) el2State
  have ranHost : IsInHost () el2State = .ok (hostAt s.regs) hostState := by
    have h := isInHost_run el2State (stable2.symm ▸ cfg.el0)
      (stable2.symm ▸ cfg.noAArch32Above) (stable2.symm ▸ cfg.aa64el0)
    simpa only [stable2] using h
  have stableHost : hostState.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans stable2
  let finish : SailM Unit := do
    if ← HaveEL EL3 then AArch64_CheckForWFxTrap EL3 (wfxType event)
    waitAction event timeout
  cases en : el2At s.regs
  · exact hintBody_eq (by simp only [wfxAfterEL1, Bind.bind, EStateM.bind, ran2, en,
      Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, finish])
      (wfx_finish_ready event timeout s.regs el2State stable2 cfg trap ready)
  · cases host : hostAt s.regs
    · exact hintBody_eq (by simp only [wfxAfterEL1, Bind.bind, EStateM.bind, ran2, en, ranHost,
        host, Bool.not_false, ↓reduceIte, pure, EStateM.pure, finish])
        (wfx_continue_ready event EL2 hostState s.regs stableHost cfg (.inr (.inl ⟨rfl, en⟩))
          trap finish (fun u same => wfx_finish_ready event timeout s.regs u same cfg trap ready))
    · exact hintBody_eq (by simp only [wfxAfterEL1, Bind.bind, EStateM.bind, ran2, en, ranHost,
                                       host,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, finish])
        (wfx_finish_ready event timeout s.regs hostState stableHost cfg trap ready)

theorem hintWfe_ready (delay : Int) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (noTwed : featureAt s.regs .FEAT_TWED = false)
    (trap : WaitTrapOutcome true s.regs) :
    CycleExecReady s → MemoryBodyOutcome CycleExecReady ((Hint_WFE delay .WFxType_WFE) s) := by
  intro phase
  let a := bumpState 730 s
  let b := bumpState 731 a
  let c := bumpState 732 b
  let d := bumpState 733 c
  have aDef : bumpState 730 s = a := rfl
  have bDef : bumpState 731 a = b := rfl
  have cDef : bumpState 732 b = c := rfl
  have dDef : bumpState 733 c = d := rfl
  obtain ⟨_, drawA⟩ : ∃ value, undefined_int_at (nextLabel 730 s) () a = .ok value a := ⟨_, rfl⟩
  obtain ⟨_, drawB⟩ : ∃ value, undefined_bool_at (nextLabel 731 a) () b = .ok value b := ⟨_, rfl⟩
  obtain ⟨_, drawC⟩ : ∃ value, undefined_SCTLRType (nextLabel 732 b) () c = .ok value c := ⟨_, rfl⟩
  obtain ⟨_, drawD⟩ : ∃ value, undefined_bool_at (nextLabel 733 c) () d = .ok value d := ⟨_, rfl⟩
  obtain ⟨elapsed, timeout⟩ := timeout_run d delay
  have feature : HaveFeatWFxT () d = .ok (featureAt s.regs .FEAT_WFxT) d := feature_run _ _
  have event : IsEventRegisterSet () d = .ok (Register.EventRegister.get s.regs == 1#1) d := rfl
  let start : SailM Unit := Hint_WFE delay .WFxType_WFE
  show MemoryBodyOutcome CycleExecReady (start s)
  have skip (t : State) (kept : t.regs = s.regs) : MemoryBodyOutcome CycleExecReady
      (EndOfInstruction () t) :=
    .inr ⟨t, rfl, exec_to_end (cycleExecReady_sameRegs kept phase)⟩
  let cleared := {d with regs := Register.EventRegister.set 0#1 d.regs}
  have clearRun : ClearEventRegister () d = .ok () cleared := rfl
  cases set : (Register.EventRegister.get s.regs == 1#1)
  · let middle (t : State) := bumpState 734 t
    have nextBits (t : State) : ∃ v, undefined_bitvector_at (nextLabel 734 t) 2 (middle t) =
        .ok v (middle t) := ⟨_, rfl⟩
    have middleDef (t : State) : bumpState 734 t = middle t := rfl
    cases probe : featureAt s.regs .FEAT_WFxT
    · obtain ⟨seed, label734⟩ := nextBits d
      have tail := wfeTail_eq delay seed (middle d) cfg noTwed (waitTrapEdge_of_outcome trap)
      refine hintBody_eq ?_
          (wfxCascade_ready true delay (middle d) cfg trap
           (cycleExecReady_sameRegs (s := s) rfl phase))
      rw [← tail]
      simp only [start, Hint_WFE, Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, cDef, dDef,
        drawA, drawB, drawC, drawD, event, set, feature, probe, middleDef, label734,
        pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte, wfeTail]
    · cases ended : elapsed
      · obtain ⟨seed, label734⟩ := nextBits (bumpState 8 d)
        have tail := wfeTail_eq delay seed (middle (bumpState 8 d)) cfg noTwed
            (waitTrapEdge_of_outcome trap)
        refine hintBody_eq ?_
            (wfxCascade_ready true delay (middle (bumpState 8 d)) cfg trap
             (cycleExecReady_sameRegs (s := s) rfl phase))
        rw [← tail]
        simp only [start, Hint_WFE, Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, cDef, dDef,
          drawA, drawB, drawC, drawD, event, set, feature, probe, timeout, ended, middleDef,
              label734,
          pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte, wfeTail]
      · exact hintBody_eq (by simp only [start, Hint_WFE, Bind.bind, EStateM.bind, occLabel_run,
          aDef, bDef, cDef, dDef, drawA, drawB, drawC, drawD, event, set, feature, probe, timeout,
              ended,
          pure, EStateM.pure, Bool.false_eq_true, ↓reduceIte]) (skip (bumpState 8 d) rfl)
  · have actual : start s = .ok () cleared := by
      simp only [start, Hint_WFE, Bind.bind, EStateM.bind, occLabel_run, aDef, bDef, cDef, dDef,
        drawA, drawB, drawC, drawD, event, set, ↓reduceIte, clearRun]
    exact .inl ⟨(), cleared, actual,
                cycleExecReady_EventRegister d 0#1 (cycleExecReady_sameRegs (s := s) rfl phase)⟩

theorem hintWfi_ready (timeout : Int) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (noTme : featureAt s.regs .FEAT_TME = false)
    (trap : WaitTrapOutcome false s.regs) :
    CycleExecReady s → MemoryBodyOutcome CycleExecReady ((Hint_WFI timeout .WFxType_WFI) s) := by
  intro phase
  obtain ⟨pending, sample, irqRun, held⟩ := interruptPending_runs s cfg
  obtain ⟨elapsed, tRun⟩ := timeout_run sample timeout
  have feat : HaveFeatWFxT () sample = .ok (featureAt s.regs .FEAT_WFxT) sample := by
    rw [HaveFeatWFxT, feature_run, held]
  have quiet (t : State) (stable : t.regs = s.regs) :
      MemoryBodyOutcome CycleExecReady (wfiTail timeout t) :=
    hintBody_eq
        (wfiTail_eq t timeout (stable.symm ▸ cfg) (waitTrapEdge_of_outcome (stable.symm ▸ trap)))
      (wfxCascade_ready false timeout t (stable.symm ▸ cfg) (stable.symm ▸ trap)
       (cycleExecReady_sameRegs stable phase))
  have skip (t : State) (kept : t.regs = s.regs) : MemoryBodyOutcome CycleExecReady
      (EndOfInstruction () t) :=
    .inr ⟨t, rfl, exec_to_end (cycleExecReady_sameRegs kept phase)⟩
  cases irq : pending
  · cases hasTimeout : featureAt s.regs .FEAT_WFxT
    · exact hintBody_eq (by simp only [Hint_WFI, HaveTME, feature_run, noTme, irqRun, irq, feat,
        hasTimeout, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure, EStateM.pure,
            wfiTail])
        (quiet sample held)
    · cases timeoutReached : elapsed
      · exact hintBody_eq (by simp only [Hint_WFI, HaveTME, feature_run, noTme, irqRun, irq, feat,
          hasTimeout, tRun, timeoutReached, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
          pure, EStateM.pure, wfiTail]) (quiet (bumpState 8 sample) held)
      · exact hintBody_eq (by simp only [Hint_WFI, HaveTME, feature_run, noTme, irqRun, irq, feat,
          hasTimeout, tRun, timeoutReached, Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind,
          pure, EStateM.pure]) (skip (bumpState 8 sample) held)
  · exact hintBody_eq (by simp only [Hint_WFI, HaveTME, feature_run, noTme, irqRun, irq,
      Bool.false_eq_true, ↓reduceIte, Bind.bind, EStateM.bind, pure,
          EStateM.pure]) (skip sample held)

end IsaWitness.Std.UserView.Decode
end
