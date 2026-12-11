/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Kit.Branch.Core.Defs
import all IsaWitness.Std.Kit.Branch.Core.Defs
public import IsaWitness.Std.Kit.ReadyBtiStep
public import IsaWitness.Std.Model.Run

@[expose] public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions

namespace IsaWitness.Std.Forms.Branch

set_option autoImplicit false

private theorem extract64 (target : BitVec 64) : Sail.BitVec.extractLsb target 63 0 = target := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Sail.BitVec.extractLsb]
  omega

-- CORE: match the source bind order, including the state-dependent gate after BRBE.
theorem branchTo_run (target : BitVec 64) (kind : BranchType) (conditional : Bool)
    (s : State) (ready : ReadyBtiStep.ExecutionConfig s.regs) :
    BranchTo target kind conditional s = takenBranch target kind conditional s := by
  let hinted := { s with regs := Register.Branchtypetaken.set kind s.regs }
  have hAddress := Regime.branchAddr0_run target hinted ready.aarch64 ready.aa64el0
    (Regime.addrTopOk_of hinted ready.noAArch32Above)
  unfold BranchTo takenBranch
  simp only [Hint_Branch, bind, EStateM.bind, PreSail.writeReg_apply]
  change _ = takenTail target (Regime.branchAddr0 target hinted).1 kind conditional
    (Regime.branchAddr0 target hinted).2
  simp only [Sail.BitVec.length, show (64 == 32) = false by rfl,
    show (64 == 64) = true by rfl, Bool.false_eq_true, ↓reduceIte]
  have hUse := usingAArch32_run hinted ready.aarch64 ready.aa64el0
  have hEl : (Register.PSTATE.get hinted.regs).EL = EL0 := ready.el0
  dsimp only [hinted] at hAddress hUse hEl
  simp only [EStateM.bind, hUse, Bool.not_false, pure, EStateM.pure,
    ArmFull.assert, PreSail.assert, ↓reduceIte, PreSail.readReg_apply, hEl, extract64, hAddress,
    HaveBRBExt, feature_run]
  generalize Regime.branchAddr0 target hinted = normalized
  rcases normalized with ⟨address, current⟩
  simp only [takenTail, recordsBranch, Call.run, ProfOp.run, bind, EStateM.bind,
    get, getThe, MonadStateOf.get, EStateM.get, HaveStatisticalProfiling]
  by_cases hRecord : (featureAt current.regs .FEAT_BRBE && recordsBranch kind) = true
  · simp only [recordsBranch] at hRecord
    simp only [hRecord, ↓reduceIte, EStateM.bind]
    cases hBRBE : BRBEBranch kind conditional address current with
    | error => rfl
    | ok _ recorded =>
        simp only [EStateM.get, feature_run]
        by_cases hSpe : featureAt recorded.regs .FEAT_SPE = true
        · simp only [hSpe, ↓reduceIte, EStateM.bind]
          cases SPEBranch target kind conditional true recorded <;> rfl
        · simp only [hSpe, Bool.false_eq_true, ↓reduceIte, EStateM.bind]
  · simp only [recordsBranch] at hRecord
    simp only [hRecord, Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.get, feature_run]
    by_cases hSpe : featureAt current.regs .FEAT_SPE = true
    · simp only [hSpe, ↓reduceIte, EStateM.bind]
      cases SPEBranch target kind conditional true current <;> rfl
    · simp only [hSpe, Bool.false_eq_true, ↓reduceIte, EStateM.bind]

end IsaWitness.Std.Forms.Branch
