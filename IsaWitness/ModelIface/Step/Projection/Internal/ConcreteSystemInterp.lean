/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemCallAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteUserSystemAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcretePacDispatchAgreement
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcretePStateActionAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemHintProof4
public import IsaWitness.ModelIface.Step.Agreement.Internal.ConcreteProfilingActionAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemReadAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWriteAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemRead128Agreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemWrite128Agreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemInstrAgreement
public import IsaWitness.ModelIface.Step.Projection.Internal.ConcreteSystemInstrResultAgreement

public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
namespace IsaWitness.Std.UserView.ConcreteSystemInterp
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
public section

def sysReads : SysOp → List Loc
  | .accessCheck .. => accessCheckReads
  | .writePState .. => ConcreteSystemAgreement.reads ConcretePStateActionAgreement.direct
  | .instr .. => ConcreteSystemAgreement.reads ConcreteSystemInstrScope.direct
  | .instrR .. => ConcreteSystemAgreement.reads ConcreteSystemInstrResultScope.direct
  | .instr128 .. => []
  | .read .. => ConcreteSystemAgreement.reads ConcreteSystemReadScope.direct
  | .write .. => ConcreteSystemAgreement.reads ConcreteSystemWriteScope.direct
  | .read128 .. => ConcreteSystemAgreement.reads ConcreteSystemRead128Scope.direct
  | .write128 .. => ConcreteSystemAgreement.reads ConcreteSystemWrite128Scope.direct

theorem sysAction (op : SysOp) (admitted : (Call.sys op).kind ∈ systemProfile.calls) :
    ActionRequires (sysReads op) op.run := by
  cases op with
  | accessCheck a b c d e t dir => exact ConcreteUserSystemAgreement.accessCheck a b c d e t dir
  | writePState field operand =>
    exact ConcreteSystemAgreement.toRequires
      (
       ConcretePStateActionAgreement.Leaf.ArmFull.Functions.execute_aarch64_instrs_system_register_cpsr
       field operand)
  | instr a b c d e t => exact ConcreteSystemInstr.runAgreement a b c d e t
  | instrR a b c d e t => exact ConcreteSystemInstrResult.runAgreement a b c d e t
  | instr128 _ _ _ _ _ _ _ => exact False.elim ((by decide : CallKind.sysInstr128 ∉
                                                 systemProfile.calls) admitted)
  | read a b c d e t => exact ConcreteSystemRead.runAgreement a b c d e t
  | write a b c d e t => exact ConcreteSystemWrite.runAgreement a b c d e t
  | read128 a b c d e t t2 => exact ConcreteSystemRead128.runAgreement a b c d e t t2
  | write128 a b c d e t t2 => exact ConcreteSystemWrite128.runAgreement a b c d e t t2

def userReads : UserSysOp → List Loc
  | .read .. => accessCheckReads ++ ConcreteSystemAgreement.reads ConcreteSystemReadScope.direct
  | .write .. => accessCheckReads ++ ConcreteSystemAgreement.reads ConcreteSystemWriteScope.direct
  | .keyed row _ => accessCheckReads ++
      if row.dir = .read then ConcreteSystemAgreement.reads ConcreteSystemReadScope.direct
        else ConcreteSystemAgreement.reads ConcreteSystemWriteScope.direct
  | .dcZva .. => accessCheckReads ++ ConcreteSystemAgreement.reads ConcreteSystemInstrScope.direct
  | .msrImm .. => accessCheckReads ++ ConcreteSystemAgreement.reads ConcretePStateActionAgreement.direct
  | .hint .. => ConcreteSystemAgreement.reads ConcreteSystemAuxScope.direct
  | .timedWait _ => []

theorem userAction (op : UserSysOp) (admitted : (Call.userSys op).kind ∈ systemProfile.calls) :
    ActionRequires (userReads op) op.run := by
  cases op with
  | read r t => exact ConcreteUserSystemAgreement.readUser ConcreteSystemRead.runAgreement r t
  | write r t => exact ConcreteUserSystemAgreement.writeUser ConcreteSystemWrite.runAgreement r t
  | keyed r t =>
    exact ConcreteUserSystemAgreement.keyedUser ConcreteSystemRead.runAgreement
        ConcreteSystemWrite.runAgreement r t
  | dcZva t => exact ConcreteUserSystemAgreement.zvaUser (ConcreteSystemInstr.runAgreement 1 3 7 4
                                                          1) t
  | msrImm op1 crm op2 field operand =>
    exact ConcreteUserSystemAgreement.pstateUser field operand crm op1 op2
      (ConcreteSystemAgreement.toRequires
        (
         ConcretePStateActionAgreement.Leaf.ArmFull.Functions.execute_aarch64_instrs_system_register_cpsr
         field operand))
  | hint hint =>
    exact ConcreteSystemAgreement.toRequires
      (ConcreteSystemAux.Leaf.ArmFull.Functions.execute_aarch64_instrs_system_hints hint)
  | timedWait _ => exact False.elim ((by decide : CallKind.timedWait ∉ systemProfile.calls)
                                     admitted)

def callReads {α : Type} (c : Call α) : List Loc :=
  ConcreteSystemCallAgreement.callReads sysReads userReads
    (fun _ => ConcreteSystemAgreement.reads []) (fun _ => ConcretePacAgreement.reads) c

theorem callAction {α : Type} (c : Call α) (admitted : c.kind ∈ systemProfile.calls) :
    ActionRequires (callReads c) c.run :=
  ConcreteSystemCallAgreement.systemCallAction sysReads userReads _ _ sysAction userAction
    (fun op => ConcreteSystemAgreement.toRequires
     (ConcreteProfilingActionAgreement.exactProfiling op))
    (fun op => ConcretePacAgreement.toRequires (ConcretePacAgreement.exactPAC op)) c admitted

/-- A form's visible read class extended by the actual typed calls of the system profile. -/
def callReadDomains : List (List Loc) :=
  [ConcreteMemoryDataScope.reads, ExceptionAbortAgreement.reads,
   ExceptionEntryAgreement.reads, ExceptionAdapterAgreement.enableReads,
   accessCheckReads, ConcretePacAgreement.reads,
   ConcreteSystemAgreement.reads [],
   ConcreteSystemAgreement.reads ConcretePStateActionAgreement.direct,
   ConcreteSystemAgreement.reads ConcreteSystemAuxScope.direct,
   ConcreteSystemAgreement.reads ConcreteSystemReadScope.direct,
   ConcreteSystemAgreement.reads ConcreteSystemWriteScope.direct,
   ConcreteSystemAgreement.reads ConcreteSystemRead128Scope.direct,
   ConcreteSystemAgreement.reads ConcreteSystemWrite128Scope.direct,
   ConcreteSystemAgreement.reads ConcreteSystemInstrScope.direct,
   ConcreteSystemAgreement.reads ConcreteSystemInstrResultScope.direct]

def extendedView {form : Form} (spec : FormSpec form) : List Loc :=
  readClass systemProfile spec ++ callReadDomains.flatten

private theorem domainSub {D : List Loc} (h : D ∈ callReadDomains) {l : Loc} (hl : l ∈ D) :
    l ∈ callReadDomains.flatten := List.mem_flatten.mpr ⟨D, h, hl⟩

theorem callReads_covered {α : Type} (c : Call α) (admitted : c.kind ∈ systemProfile.calls) :
    ∀ l ∈ callReads c, l ∈ callReadDomains.flatten := by
  cases c with
  | mem op => exact fun _ h => domainSub (by simp only [callReads,
                                                        ConcreteSystemCallAgreement.callReads_eq,
                                                            ConcreteInterpAgreement.exceptionReads_eq, sysReads, userReads, callReadDomains, List.mem_cons, true_or]) h
  | exc e =>
    cases e <;> intro l h <;> exact domainSub (by simp only
                                               [callReads,
                                                ConcreteSystemCallAgreement.callReads_eq,
                                                    ConcreteInterpAgreement.exceptionReads_eq,
                                                        sysReads, userReads, callReadDomains,
                                                            List.mem_cons, true_or, or_true]) h
  | barrier _ | barrierExt _ =>
    intro l h
    simp only [callReads, ConcreteSystemCallAgreement.callReads_eq, List.not_mem_nil] at h
  | sys op =>
    cases op
    case instr128 =>
      intro l h
      simp only [callReads, ConcreteSystemCallAgreement.callReads_eq, sysReads,
                 List.not_mem_nil] at h
    all_goals intro l h; exact domainSub (by simp only [callReads,
                                                        ConcreteSystemCallAgreement.callReads_eq,
                                                            ConcreteInterpAgreement.exceptionReads_eq, sysReads, userReads, callReadDomains, List.mem_cons, true_or, or_true]) h
  | userSys op =>
    cases op with
    | timedWait _ =>
      intro l h
      simp only [callReads, ConcreteSystemCallAgreement.callReads_eq, userReads,
                 List.not_mem_nil] at h
    | hint _ =>
      intro l h
      exact domainSub
          (by simp only [callReads, ConcreteSystemCallAgreement.callReads_eq,
                         ConcreteInterpAgreement.exceptionReads_eq, sysReads, userReads,
                             callReadDomains, List.mem_cons, true_or, or_true]) h
    | keyed row _ =>
      intro l h
      simp only [callReads, ConcreteSystemCallAgreement.callReads_eq, userReads] at h
      rcases List.mem_append.mp h with ha | hr
      · exact domainSub (by simp only [callReads, ConcreteSystemCallAgreement.callReads_eq,
                                       ConcreteInterpAgreement.exceptionReads_eq, sysReads,
                                           userReads, callReadDomains, List.mem_cons, true_or,
                                               or_true]) ha
      · split at hr <;> exact domainSub (by simp only [callReads,
                                                       ConcreteSystemCallAgreement.callReads_eq,
                                                           ConcreteInterpAgreement.exceptionReads_eq, sysReads, userReads, callReadDomains, List.mem_cons, true_or, or_true]) hr
    | read _ _ | write _ _ | dcZva _ | msrImm _ _ _ _ _ =>
      intro l h
      simp only [callReads, ConcreteSystemCallAgreement.callReads_eq, userReads] at h
      rcases List.mem_append.mp h with ha | hr
      · exact domainSub (by simp only [callReads, ConcreteSystemCallAgreement.callReads_eq,
                                       ConcreteInterpAgreement.exceptionReads_eq, sysReads,
                                           userReads, callReadDomains, List.mem_cons, true_or,
                                               or_true]) ha
      · exact domainSub (by simp only [callReads, ConcreteSystemCallAgreement.callReads_eq,
                                       ConcreteInterpAgreement.exceptionReads_eq, sysReads,
                                           userReads, callReadDomains, List.mem_cons, true_or,
                                               or_true]) hr
  | profile op => exact fun _ h => domainSub (by simp only [callReads,
                                                            ConcreteSystemCallAgreement.callReads_eq, ConcreteInterpAgreement.exceptionReads_eq, sysReads, userReads, callReadDomains, List.mem_cons, true_or, or_true]) h
  | pac op => exact fun _ h => domainSub (by simp only [callReads,
                                                        ConcreteSystemCallAgreement.callReads_eq,
                                                            ConcreteInterpAgreement.exceptionReads_eq, sysReads, userReads, callReadDomains, List.mem_cons, true_or, or_true]) h
  | query q => exact False.elim ((by decide : CallKind.query ∉ systemProfile.calls) admitted)
  | debug _ => exact False.elim ((by decide : CallKind.debug ∉ systemProfile.calls) admitted)
  | failDsbTransaction => exact False.elim ((by decide : CallKind.failDsbTransaction ∉
                                             systemProfile.calls) admitted)
  | defect d => cases d <;> simp [Call.kind, systemProfile, v1Profile, v1Calls] at admitted

theorem projStep {form : Form} (W : FormWitness form)
    (hl : liftable systemProfile W.spec W.effects = true) {V : List Loc}
    (covers : ∀ l ∈ extendedView W.spec, l ∈ V) :
    ∀ c ∈ W.spec.cases, ∀ (real : Type) [SailReal real] [SailReal.Laws real] (x : W.spec.Fields)
      (pc : Int) (s t : State), UserReady form s → UserReady form t →
      c.ctx.Holds s.regs → c.ctx.Holds t.regs → Agree V s.regs t.regs → SameNonRegs s t →
      ResRel V SameNonRegs ((__DecodeA64 (real := real) pc (W.spec.encode x) : SailM Unit) s)
        ((__DecodeA64 (real := real) pc (W.spec.encode x) : SailM Unit) t) :=
  ConcreteInterpAgreement.concreteDecodeProjection W hl callReads callAction
    (fun c h l hl => covers l (List.mem_append_right _ (callReads_covered c h l hl)))
    (fun l h => covers l (List.mem_append_left _ h))


end
end IsaWitness.Std.UserView.ConcreteSystemInterp
