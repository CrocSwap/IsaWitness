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
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

/-! Source-level WFE and WFI trap checks, wait operations, and exact EL0 cascade. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime IsaWitness.Std.SimdAccess

namespace IsaWitness.Std.UserView.Decode

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def wfxTrapControl (event : Bool) (el : BitVec 2) (r : Regs) : Bool :=
  if el = EL1 then
    (if event then _get_SCTLRType_nTWE (LdstKit.sctlr0 r) else
      _get_SCTLRType_nTWI (LdstKit.sctlr0 r)) == 0#1
  else if el = EL2 then
    (if event then _get_HCR_EL2_Type_TWE (Register.HCR_EL2.get r) else
      _get_HCR_EL2_Type_TWI (Register.HCR_EL2.get r)) == 1#1
  else
    (if event then _get_SCR_EL3_Type_TWE (Register.SCR_EL3.get r) else
      _get_SCR_EL3_Type_TWI (Register.SCR_EL3.get r)) == 1#1

def wfxTrapCheckState (el : BitVec 2) (s : State) : State :=
  let t := bumpState 727 s
  if el = EL1 then bumpState 667 (skipState (LdstKit.regime0Sites s.regs) t) else t

theorem wfxTrapCheckState_regs (el : BitVec 2) (s : State) :
    (wfxTrapCheckState el s).regs = s.regs := by
  by_cases one : el = EL1 <;> simp [wfxTrapCheckState, one, bumpState, skipState_regs]

theorem checkWfxTrap_run (event : Bool) (el : BitVec 2) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (route : el = EL1 ∨ (el = EL2 ∧ el2At s.regs = true) ∨ (el = EL3 ∧ hasEL3 s.regs = true)) :
    AArch64_CheckForWFxTrap el (wfxType event) s =
      let t := wfxTrapCheckState el s
      if wfxTrapControl event el s.regs then AArch64_WFxTrap (wfxType event) el t else .ok () t :=
        by
  let t := bumpState 727 s
  obtain ⟨v, hv⟩ := undef_pure .bool trivial (nextLabel 727 s) t
  have draw : undefined_bool_at (nextLabel 727 s) () t = .ok v t := hv
  have bank := LdstKit.sctlr1_run t cfg.el0 cfg.noAArch32Above cfg.aa64el0
  have available : haveEL s.regs el = true := by
    rcases route with rfl | ⟨rfl, en⟩ | ⟨rfl, yes⟩
    · rfl
    · rw [haveEL2_eq _ cfg.noAArch32Above]
      exact (Bool.and_eq_true_iff.mp en).1
    · rwa [haveEL3_eq _ cfg.noAArch32Above]
  have tRegs : t.regs = s.regs := rfl
  have tDef : bumpState 727 s = t := rfl
  rcases route with rfl | ⟨rfl, _⟩ | ⟨rfl, _⟩
  all_goals
    cases event <;> simp (config := {decide := true}) only
        [AArch64_CheckForWFxTrap, Regime.haveEL_run,
      available, ArmFull.assert, PreSail.assert, Bind.bind, EStateM.bind, pure, EStateM.pure,
      ↓reduceIte, occLabel_run, tDef, draw, wfxType, Bool.false_eq_true, wfxTrapCheckState,
      wfxTrapControl, bank, PreSail.readReg_apply, tRegs] <;> split <;> simp_all only [↓reduceIte,
          EStateM.pure]


def WaitTrapEdge (event : Bool) (r : Regs) : Prop :=
  ∀ el (t : State), t.regs = r →
    (el = EL1 ∨ (el = EL2 ∧ el2At r = true) ∨ (el = EL3 ∧ hasEL3 r = true)) →
    ∃ final, AArch64_WFxTrap (wfxType event) el t = .error (.User (.Error_ExceptionTaken ())) final

def waitAction (event : Bool) (timeout : Int) : SailM Unit :=
  if event then WaitForEvent timeout else WaitForInterrupt timeout

theorem timeout_run (s : State) (timeout : Int) :
    ∃ b, LocalTimeoutEvent timeout s = .ok b (bumpState 8 s) :=
  ⟨_, rfl⟩

theorem waitAction_ok (event : Bool) (timeout : Int) (s : State) :
    ∃ t, waitAction event timeout s = .ok () t := by
  obtain ⟨poll, polled⟩ := timeout_run s timeout
  cases event <;> cases enabled : featureAt s.regs .FEAT_WFxT <;>
    cases flag : (Register.EventRegister.get s.regs == 1#1) <;> cases poll <;>
    simp only [waitAction, WaitForEvent, WaitForInterrupt, HaveFeatWFxT, feature_run, enabled,
      IsEventRegisterSet, PreSail.readReg_apply, Bind.bind, EStateM.bind, EStateM.pure, pure,
      flag, polled, Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
          EnterLowPowerState]
  all_goals exact ⟨_, rfl⟩

def wfxAfterEL1 (event : Bool) (timeout : Int) : SailM Unit := do
  if ← (do if ← EL2Enabled () then
             let host ← IsInHost ()
             pure !host
           else pure false : SailM Bool) then
    AArch64_CheckForWFxTrap EL2 (wfxType event)
  if ← HaveEL EL3 then
    AArch64_CheckForWFxTrap EL3 (wfxType event)
  waitAction event timeout

def wfxCascade (event : Bool) (timeout : Int) : SailM Unit := do
  AArch64_CheckForWFxTrap EL1 (wfxType event)
  wfxAfterEL1 event timeout

theorem outcomes_terminal {action : SailM Unit} {s t : State}
    (exactRun : action s = .error (.User (.Error_ExceptionTaken ())) t) :
    NoME action s ∧ NoSee (action s) := by
  refine ⟨noME_iff.2 ?_, by rw [exactRun]; rfl⟩
  intro e v he
  rw [exactRun] at he
  cases he
  exact ⟨_, rfl⟩

private theorem wfx_with_continuation (event : Bool) (el : BitVec 2) (t : State) (r : Regs)
    (checked : t.regs = r) (cfg : ReadyBtiStep.ExecutionConfig r)
    (possible : el = EL1 ∨ (el = EL2 ∧ el2At r = true) ∨ (el = EL3 ∧ hasEL3 r = true))
    (trap : WaitTrapEdge event r) (next : SailM Unit)
    (rest : ∀ u, u.regs = r → NoME next u ∧ NoSee (next u)) :
    NoME (AArch64_CheckForWFxTrap el (wfxType event) >>= fun _ => next) t ∧
      NoSee ((AArch64_CheckForWFxTrap el (wfxType event) >>= fun _ => next) t) := by
  let t' := wfxTrapCheckState el t
  have actual := checkWfxTrap_run event el t (checked.symm ▸ cfg) (checked.symm ▸ possible)
  have stable : t'.regs = r := (wfxTrapCheckState_regs el t).trans checked
  cases active : wfxTrapControl event el t.regs
  · rw [active] at actual
    exact outcomes_of_eq (show EStateM.bind _ _ t = next t' by rw [EStateM.bind]; rw [actual]; rfl)
      (rest t' stable)
  · rw [active] at actual
    obtain ⟨final, ran⟩ := trap el t' stable possible
    apply outcomes_terminal (t := final)
    simp only [Bind.bind, EStateM.bind, actual, ↓reduceIte]
    have exactTrap := ran
    dsimp only [t'] at exactTrap
    rw [exactTrap]

private theorem wfx_finish (event : Bool) (timeout : Int) (r : Regs) (t : State)
    (checked : t.regs = r) (cfg : ReadyBtiStep.ExecutionConfig r) (trap : WaitTrapEdge event r) :
    NoME (do if ← HaveEL EL3 then AArch64_CheckForWFxTrap EL3 (wfxType event)
             waitAction event timeout : SailM Unit) t ∧
      NoSee ((do if ← HaveEL EL3 then AArch64_CheckForWFxTrap EL3 (wfxType event)
                 waitAction event timeout : SailM Unit) t) := by
  have check := Regime.haveEL_run EL3 t
  rw [checked, haveEL3_eq r cfg.noAArch32Above] at check
  have wait (u : State) : NoME (waitAction event timeout) u ∧ NoSee (waitAction event timeout u) :=
    by
    obtain ⟨out, ran⟩ := waitAction_ok event timeout u
    exact ⟨noME_of_ok ran, by rw [ran]; trivial⟩
  cases present : hasEL3 r
  · exact outcomes_of_eq (by simp only [Bind.bind, EStateM.bind, check, present,
      Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure]) (wait t)
  · exact outcomes_of_eq (by simp only [Bind.bind, EStateM.bind, check, present, ↓reduceIte])
      (wfx_with_continuation event EL3 t r checked cfg (.inr (.inr ⟨rfl, present⟩))
        trap (waitAction event timeout) (fun u _ => wait u))

theorem wfxCascade_noME (event : Bool) (timeout : Int) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (trap : WaitTrapEdge event s.regs) :
    NoME (wfxCascade event timeout) s ∧ NoSee (wfxCascade event timeout s) := by
  unfold wfxCascade
  apply wfx_with_continuation event EL1 s s.regs rfl cfg (.inl rfl) trap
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
  · exact outcomes_of_eq (by simp only [wfxAfterEL1, Bind.bind, EStateM.bind, ran2, en,
      Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, finish])
      (wfx_finish event timeout s.regs el2State stable2 cfg trap)
  · cases host : hostAt s.regs
    · exact outcomes_of_eq (by simp only [wfxAfterEL1, Bind.bind, EStateM.bind, ran2, en, ranHost,
        host, Bool.not_false, ↓reduceIte, pure, EStateM.pure, finish])
        (wfx_with_continuation event EL2 hostState s.regs stableHost cfg (.inr (.inl ⟨rfl, en⟩))
          trap finish (fun u same => wfx_finish event timeout s.regs u same cfg trap))
    · exact outcomes_of_eq (by simp only [wfxAfterEL1, Bind.bind, EStateM.bind, ran2, en, ranHost,
                                          host,
        Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure, finish])
        (wfx_finish event timeout s.regs hostState stableHost cfg trap)


end IsaWitness.Std.UserView.Decode
end
