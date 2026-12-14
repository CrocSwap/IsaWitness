/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Agreement.Internal.CheckpointAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteBranchAgreement
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Base.Draw
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Agree
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.AlwaysErr
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.AlwaysErr.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Step.Shims

/-! Agreement for the exact transactional system-access check and all of its failure outcomes. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL

namespace IsaWitness.Std.UserView

set_option autoImplicit false
set_option maxHeartbeats 3000000

open SimdAccess

public section

def transactionSelectorReads : List Loc :=
  [.pstate .EL, .bBitVec_64 .HCR_EL2, .bBool .C47_IMPDEF_TRANSACTIONAL_SYSREG_ACCESS]

private theorem pstateEL_query {α : Type} {V : List Loc} {M : State → State → Prop}
    (f : BitVec 2 → α) (mem : Loc.pstate .EL ∈ V) :
    ActionAgreement V M (do let p ← readReg Register.PSTATE; pure (f p.EL) : SailM α) := by
  intro s t agree related
  have el := SimdAccess.agree_pstateField agree .EL mem
  change s.regs.PSTATE.EL = t.regs.PSTATE.EL at el
  exact ⟨congrArg f el, agree, related⟩

private theorem hcr_query {α : Type} {V : List Loc} {M : State → State → Prop}
    (f : BitVec 64 → α) (mem : Loc.bBitVec_64 .HCR_EL2 ∈ V) :
    ActionAgreement V M (do let h ← readReg Register.HCR_EL2; pure (f h) : SailM α) := by
  intro s t agree related
  exact ⟨congrArg f (agree_b64 agree .HCR_EL2 mem), agree, related⟩

private theorem implementation_query {V : List Loc} {M : State → State → Prop}
    (mem : Loc.bBool .C47_IMPDEF_TRANSACTIONAL_SYSREG_ACCESS ∈ V) :
    ActionAgreement V M
        (__IMPDEF_boolean
  "Accessibility of registers encoded with op0=0b11 and CRn=0b1x11 is allowed") :=
      by
  intro s t agree related
  exact ⟨agree_bBool agree .C47_IMPDEF_TRANSACTIONAL_SYSREG_ACCESS mem, agree, related⟩

private theorem pstateEL_bind {α : Type} {V : List Loc} {M : State → State → Prop}
    (f : BitVec 2 → SailM α) (hasEL : Loc.pstate .EL ∈ V)
    (finish : ∀ el, ActionAgreement V M (f el)) :
    ActionAgreement V M (do let p ← readReg Register.PSTATE; f p.EL) := by
  intro s t ha hm
  have h := SimdAccess.agree_pstateField ha .EL hasEL
  change s.regs.PSTATE.EL = t.regs.PSTATE.EL at h
  change ResRel V M (f s.regs.PSTATE.EL s) (f t.regs.PSTATE.EL t)
  rw [h]
  exact finish _ s t ha hm

private def selector {α : Type} (b__0 : BitVec 17)
    (yes no atEL0 atEL1 atEL2 atEL3 implementation : α) : α :=
  if ((((Sail.BitVec.castWidth (m := 10) (Sail.BitVec.extractLsb b__0 16 7)) ==
        (0b0000110100#10 : (BitVec 10))) && ((Sail.BitVec.castWidth (m := 2) (Sail.BitVec.extractLsb
           b__0 2 1)) == (0b11#2 : (BitVec 2)))) : Bool)
  then yes
  else
    (
      match b__0 with
      | 0b00101101110100001 => yes
      | b__0 =>
        (
          if (((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb b__0 16 1)) ==
               (0x6D08#16 : (BitVec 16))) : Bool)
          then yes
          else
            (
              if (((Sail.BitVec.castWidth (m := 16) (Sail.BitVec.extractLsb b__0 16 1)) ==
                   (0x6D10#16 : (BitVec 16))) : Bool)
              then yes
              else
                (
                  match b__0 with
                  | 0b01100001000110000 => yes
                  | 0b01101110011100100 => yes
                  | 0b11101100100101001 => atEL0
                  | 0b11100000100101001 => atEL1
                  | 0b11110000100101001 => atEL2
                  | 0b11111000100101001 => atEL3
                  | 0b00101101110111000 => yes
                  | 0b10101101110111001 => yes
                  | 0b00101101110111010 => yes
                  | 0b10101101110111011 => yes
                  | 0b00100001110111110 => yes
                  | 0b11110100100101001 => no
                  | 0b11100000100101010 => no
                  | 0b11100000100101000 => no
                  | 0b11110100100101000 => no
                  | 0b11110000100101000 => no
                  | 0b11111000100101000 => no
                  | b__0 =>
                    (
                      if ((((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__0 16 14)) ==
                            (0b111#3 : (BitVec 3))) &&
                            ((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb
                               b__0 10 10)) == (0#1 : (BitVec 1)))) : Bool)
                      then yes
                      else
                        (
                          if ((((Sail.BitVec.castWidth (m := 3)
                                 (Sail.BitVec.extractLsb b__0 16 14)) == (0b111#3 :
                                     (BitVec 3))) && ((Sail.BitVec.castWidth (m := 3)
                                         (Sail.BitVec.extractLsb
                                   b__0 10 8)) == (0b100#3 : (BitVec 3)))) : Bool)
                          then yes
                          else
                            (
                              if ((((Sail.BitVec.castWidth (m := 3) (Sail.BitVec.extractLsb b__0 16
                                       14)) == (0b111#3 : (BitVec 3))) && ((Sail.BitVec.castWidth (m
                                           :=
                                         4) (Sail.BitVec.extractLsb
                                       b__0 10 7)) == (0xA#4 : (BitVec 4)))) : Bool)
                              then yes
                              else
                                (
                                  if ((((Sail.BitVec.castWidth (m := 11) (Sail.BitVec.extractLsb
                                           b__0 16 6)) == (0b11100011001#11 : (BitVec
                                               11))) && ((Sail.BitVec.castWidth (m :=
                                             5) (Sail.BitVec.extractLsb
                                           b__0 4 0)) == (0b00010#5 : (BitVec 5)))) : Bool)
                                  then yes
                                  else
                                    (
                                      match b__0 with
                                      | 0b11100011001011011 => yes
                                      | b__0 =>
                                        (
                                          if ((((Sail.BitVec.castWidth (m := 3)
                                              (Sail.BitVec.extractLsb
                                                   b__0 16 14)) == (0b111#3 : (BitVec
                                                       3))) && ((Sail.BitVec.castWidth (m :=
                                                     4) (Sail.BitVec.extractLsb
                                                   b__0 10 7)) == (0xD#4 : (BitVec 4)))) : Bool)
                                          then yes
                                          else
                                            (
                                              if ((((Sail.BitVec.castWidth (m := 3)
                                                  (Sail.BitVec.extractLsb
                                                       b__0 16 14)) == (0b111#3 : (BitVec
                                                           3))) && ((Sail.BitVec.castWidth (m :=
                                                         4) (Sail.BitVec.extractLsb
                                                       b__0 10 7)) == (0xE#4 : (BitVec 4)))) : Bool)
                                              then yes
                                              else
                                                (
                                                  match b__0 with
                                                  | 0b00101101110011111 => yes
                                                  | b__0 =>
                                                    (
                                                      if (((Sail.BitVec.castWidth (m := 16)
                                                          (Sail.BitVec.extractLsb
                                                             b__0 16 1)) == (0x2DCE#16 : (BitVec
                                                                 16))) : Bool)
                                                      then yes
                                                      else
                                                        (
                                                          if ((((Sail.BitVec.castWidth (m := 2)
                                                              (Sail.BitVec.extractLsb
                                                                   b__0 15 14)) == (0b11#2 : (BitVec
                                                                       2))) &&
                                        (((Sail.BitVec.castWidth (m := 1) (Sail.BitVec.extractLsb
                                                                     b__0 10 10)) == (1#1 : (BitVec
                                                                         1))) &&
                                                                         ((Sail.BitVec.castWidth (m
                                                                             :=
                                                                       2) (Sail.BitVec.extractLsb
                                                                     b__0 8 7)) == (0b11#2 : (BitVec
                                                                         2))))) : Bool)
                                                          then
                                                            implementation
                                                          else no))))))))))))))

private theorem selector_property {α : Type} (P : α → Prop) (key : BitVec 17)
    (yes no atEL0 atEL1 atEL2 atEL3 implementation : α)
    (hYes : P yes) (hNo : P no) (h0 : P atEL0) (h1 : P atEL1)
    (h2 : P atEL2) (h3 : P atEL3) (hImp : P implementation) :
    P (selector key yes no atEL0 atEL1 atEL2 atEL3 implementation) := by
  unfold selector
  repeat' first | assumption | split

private def at1 : SailM Bool := do
  let p ← readReg Register.PSTATE
  if p.EL == EL1 then pure true
  else
    let q ← readReg Register.PSTATE
    if q.EL == EL2 then do
      let h ← readReg Register.HCR_EL2
      pure (_get_HCR_EL2_Type_E2H h == 1#1)
    else pure false

private def at2 : SailM Bool := do
  let p ← readReg Register.PSTATE
  if p.EL == EL2 then do
    let h ← readReg Register.HCR_EL2
    pure (_get_HCR_EL2_Type_E2H h == 0#1)
  else pure false

private theorem at1_agreement {V : List Loc} {M : State → State → Prop}
    (hasEL : Loc.pstate .EL ∈ V) (hasHcr : Loc.bBitVec_64 .HCR_EL2 ∈ V) :
    ActionAgreement V M at1 := by
  unfold at1
  refine pstateEL_bind (fun el => if el == EL1 then pure true else _) hasEL (fun el => ?_)
  by_cases h : (el == EL1) = true
  · simpa only [h, ↓reduceIte] using (ActionAgreement.pure (V := V) (M := M) true)
  · rw [ite_eq_right h]
    refine pstateEL_bind (fun q => if q == EL2 then _ else pure false) hasEL (fun q => ?_)
    by_cases h2 : (q == EL2) = true
    · rw [ite_eq_left h2]
      exact hcr_query _ hasHcr
    · rw [ite_eq_right h2]
      exact ActionAgreement.pure false

private theorem at2_agreement {V : List Loc} {M : State → State → Prop}
    (hasEL : Loc.pstate .EL ∈ V) (hasHcr : Loc.bBitVec_64 .HCR_EL2 ∈ V) :
    ActionAgreement V M at2 := by
  unfold at2
  refine pstateEL_bind (fun el => if el == EL2 then _ else pure false) hasEL (fun el => ?_)
  by_cases h : (el == EL2) = true
  · rw [ite_eq_left h]
    exact hcr_query _ hasHcr
  · rw [ite_eq_right h]
    exact ActionAgreement.pure false

private theorem selector_exact
    (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (dir : BitVec 1) :
    CheckTransactionalSystemAccess op0 op1 crn crm op2 dir =
      selector (dir +++ op0 +++ op1 +++ crn +++ crm +++ op2) (pure true) (pure false)
        (do let p ← readReg Register.PSTATE; pure (p.EL == EL0))
        at1 at2 (do let p ← readReg Register.PSTATE; pure (p.EL == EL3))
        (__IMPDEF_boolean
  "Accessibility of registers encoded with op0=0b11 and CRn=0b1x11 is allowed") :=
          by
  unfold CheckTransactionalSystemAccess selector at1 at2
  simp only [pure_bind]
  rfl

theorem transactionSelector_congr {V : List Loc} {M : State → State → Prop}
    (read : ∀ l ∈ transactionSelectorReads, l ∈ V)
    (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (dir : BitVec 1) :
    ActionAgreement V M (CheckTransactionalSystemAccess op0 op1 crn crm op2 dir) := by
  have hEL : Loc.pstate .EL ∈ V := read _ (by decide)
  have hHcr : Loc.bBitVec_64 .HCR_EL2 ∈ V := read _ (by decide)
  have hImpl : Loc.bBool .C47_IMPDEF_TRANSACTIONAL_SYSREG_ACCESS ∈ V := read _ (by decide)
  rw [selector_exact]
  exact selector_property _ _ _ _ _ _ _ _ _ (ActionAgreement.pure true)
    (ActionAgreement.pure false) (pstateEL_query (· == EL0) hEL) (at1_agreement hEL hHcr)
    (at2_agreement hEL hHcr) (pstateEL_query (· == EL3) hEL) (implementation_query hImpl)

def systemAccessReads : List Loc :=
  [.field .FeatureImpl, .field .TSTATE] ++ transactionSelectorReads

private def transactionActive : SailM Bool := do
  if ← HaveTME () then do
    let tx ← readReg Register.TSTATE
    pure (tx.depth >b 0)
  else pure false

private theorem transactionActive_run (s : State) :
    transactionActive s = .ok
      (if featureAt s.regs .FEAT_TME then s.regs.TSTATE.depth >b 0 else false) s := by
  unfold transactionActive
  simp only [HaveTME, bind, EStateM.bind, feature_run]
  split <;> rfl

private theorem transactionActive_agreement {V : List Loc} {M : State → State → Prop}
    (feature : Loc.field .FeatureImpl ∈ V) (tx : Loc.field .TSTATE ∈ V) :
    ActionAgreement V M transactionActive := by
  intro s t ha hm
  have hF := featureAt_congr (agree_features ha feature) .FEAT_TME
  have hT : s.regs.TSTATE = t.regs.TSTATE := by
    have hh := ha (.field .TSTATE) tx
    exact @congrArg Regs _ ((Loc.field .TSTATE).copy s.regs t.regs) t.regs Regs.TSTATE hh
  rw [transactionActive_run, transactionActive_run, hF, hT]
  exact ⟨rfl, ha, hm⟩

private def transactionDenied (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4)
    (op2 : BitVec 3) (dir : BitVec 1) : SailM Bool := do
  if ← transactionActive then do
    let allowed ← CheckTransactionalSystemAccess op0 op1 crn crm op2 dir
    pure !allowed
  else pure false

private theorem accessCheck_run (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4)
    (op2 : BitVec 3) (rt : BitVec 5) (dir : BitVec 1) :
    (Call.sys (.accessCheck op0 op1 crn crm op2 rt dir)).run =
      (do
        let denied ← transactionDenied op0 op1 crn crm op2 dir
        if denied then FailTransaction .TMFailure_ERR false else pure () : SailM Unit) := by
  funext s
  simp only [Call.run, SysOp.run, AArch64_CheckSystemAccess, transactionDenied, transactionActive,
    HaveTME, bind, EStateM.bind, feature_run, PreSail.readReg_apply, pure, EStateM.pure]
  cases hf : featureAt s.regs .FEAT_TME
  · simp only [hf, Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure]
  · cases hd : (s.regs.TSTATE.depth >b 0) <;>
      simp only [hf, hd, Bool.false_eq_true, ↓reduceIte, EStateM.bind, EStateM.pure]

theorem accessCheck_agreement {V : List Loc} {M : State → State → Prop}
    (reads : ∀ l ∈ systemAccessReads, l ∈ V)
    (failure : ActionAgreement V M (FailTransaction .TMFailure_ERR false))
    (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3)
    (rt : BitVec 5) (dir : BitVec 1) :
    ActionAgreement V M (Call.sys (.accessCheck op0 op1 crn crm op2 rt dir)).run := by
  have hFeature : Loc.field .FeatureImpl ∈ V := reads _ (by decide)
  have hTx : Loc.field .TSTATE ∈ V := reads _ (by decide)
  have hSelector : ∀ l ∈ transactionSelectorReads, l ∈ V :=
    fun l h => reads l (List.mem_append_right _ h)
  have hDenied : ActionAgreement V M (transactionDenied op0 op1 crn crm op2 dir) := by
    unfold transactionDenied
    refine ActionAgreement.bind (transactionActive_agreement hFeature hTx) (fun active => ?_)
    cases active
    · exact ActionAgreement.pure false
    · exact ActionAgreement.bind (transactionSelector_congr hSelector op0 op1 crn crm op2 dir)
        (fun allowed => ActionAgreement.pure !allowed)
  rw [accessCheck_run]
  refine ActionAgreement.bind hDenied (fun denied => ?_)
  cases denied
  · exact ActionAgreement.pure ()
  · exact failure

@[expose] def failTransactionReads : List Loc := checkpointReads ++ branchReads

theorem failTransactionFull_agreement {V : List Loc} (mem : ∀ l ∈ failTransactionReads, l ∈ V)
    (cause : TMFailure) (retry interrupt : Bool) (reason : BitVec 15) :
    ActionAgreement V SameNonRegs (FailTransaction__1 cause retry interrupt reason) := by
  have cp : ∀ l ∈ checkpointReads, l ∈ V :=
    fun l h => mem l (List.mem_append_left _ h)
  have branchMem : ∀ l ∈ branchReads, l ∈ V := fun l h => mem l (List.mem_append_right _ h)
  have tx : Loc.field .TSTATE ∈ V :=
    cp _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ (by decide))))
  have feat : Loc.field .FeatureImpl ∈ V := branchMem _ (by decide)
  have brb : Loc.bBitVec_64 .BRBFCR_EL1 ∈ V := branchMem _ (by decide)
  exact failTransactionBody_agreement tx
    (fun l h => branchMem l (List.mem_append_left _ (List.mem_append_right _ h))) feat brb
    (branchRecordAllowed_agreement branchMem)
    (restoreCheckpoint_agreement cp)
    (transactionBranch_agreement branchMem)
    cause retry interrupt reason

@[expose] def accessCheckReads : List Loc := systemAccessReads ++ failTransactionReads

theorem accessCheckFull_agreement {V : List Loc} (mem : ∀ l ∈ accessCheckReads, l ∈ V)
    (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3)
    (rt : BitVec 5) (dir : BitVec 1) :
    ActionAgreement V SameNonRegs (Call.sys (.accessCheck op0 op1 crn crm op2 rt dir)).run :=
  accessCheck_agreement (fun l h => mem l (List.mem_append_left _ h))
    (failTransactionFull_agreement (fun l h => mem l (List.mem_append_right _ h)) _ _ _ _)
    op0 op1 crn crm op2 rt dir

end

end IsaWitness.Std.UserView
