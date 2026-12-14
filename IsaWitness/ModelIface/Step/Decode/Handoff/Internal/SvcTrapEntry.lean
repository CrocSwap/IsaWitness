/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.BranchTargetEntry
public import IsaWitness.Arch.Interface.Exception.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Defs.UndefEntry
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Abt
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Interface.Defs.Exception.Internal.Entry
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.Svc
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.UndefEntry
public import IsaWitness.Base.Interface.EndOfDecode
public import IsaWitness.Base.Interface.Features
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Features
public import IsaWitness.ModelIface.Core.Interface.Vocab
public import IsaWitness.Base.Interface.Form
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Inventory
public import IsaWitness.Base.Interface.MemCall
public import IsaWitness.Base.Interface.Readiness
public import IsaWitness.Base.Interface.Regime
public import IsaWitness.Base.Interface.Run
public import IsaWitness.Base.Interface.FormSchema
public import IsaWitness.Base.Interface.Enum
public import IsaWitness.Base.Interface.FormClass
public import IsaWitness.Base.Interface.FormValid
public import IsaWitness.ModelIface.Core.Tools.Helpers.Base.Schema
public import IsaWitness.ModelIface.Core.Tools.Pilot.BitFieldSummary
public import IsaWitness.ModelIface.Core.Tools.Pilot.DemandedProjection
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver
public import IsaWitness.ModelIface.Core.Tools.Pilot.Driver.Defs
public import IsaWitness.ModelIface.Core.Tools.Pilot.ExceptLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.FiniteControl
public import IsaWitness.ModelIface.Core.Tools.Pilot.InvariantLoop
public import IsaWitness.ModelIface.Core.Tools.Pilot.Log
public import IsaWitness.ModelIface.Core.Tools.Pilot.LoopFrame
public import IsaWitness.ModelIface.Core.Tools.Pilot.ModelInterfaceGenerator
public import IsaWitness.ModelIface.Core.Tools.Pilot.PureInterface
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepCert
public import IsaWitness.ModelIface.Core.Tools.Pilot.StepRuntime
public import IsaWitness.ModelIface.Core.Tools.Pilot.StructuredFacts
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.EndOfDecode
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Run
public import IsaWitness.ModelIface.Step.Cycle.Internal.ThisInstrA64
public import IsaWitness.ModelIface.Step.Decode.Handoff.Internal.TakeException
public import IsaWitness.ModelIface.Step.Shims

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Translate.Proof

namespace IsaWitness.Std.UserView.Decode
set_option autoImplicit false
open IsaWitness.Std.UserView.StepInt
set_option maxRecDepth 30000
set_option Elab.async false
set_option maxHeartbeats 1500000

private theorem trapReport (s : State) :
    ∃ r : ExceptionRecord, Keeps (ExceptionSyndrome .Exception_SupervisorCall) s r ∧
      r.exceptype = .Exception_SupervisorCall ∧ r.pavalid = false :=
  ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem svcTrap_usingA64 (s : State) (user : Debug.UserCtx s) :
    RQ s (UsingAArch32 ()) false := by
  intro t same
  apply keeps_of_run
  exact usingAArch32_false t (same.1 ▸ user.aarch64) (by rw [same.1, user.aa64el0]; rfl)

private theorem svcTrap_el1A64 (s : State) (user : Debug.UserCtx s) :
    RQ s (ELUsingAArch32 EL1) false := by
  intro t same
  have frame := elUsing_frame EL1 t
  refine ⟨(elUsing EL1 t).2, ?_, frame.1, frame.2.1, frame.2.2.2.2.2.2, frame.2.2.1⟩
  rw [elUsing_run EL1 t (by decide), elUsing_false EL1 t (same.1 ▸ user.noAArch32Above) (by decide)]

private theorem keeps_el2_trapRead (s : State) :
    RQ s (readReg Register.HFGITR_EL2 : SailM (BitVec 64)) (Register.HFGITR_EL2.get s.regs) := by
  intro t same
  exact keeps_of_run (by rw [← same.1]; rfl)

/-- The SVC trap check returns normally or reaches the exact EL2 exception action. -/
def TrapOutcome (s : State) (next : SailM Unit) : Prop :=
  next = pure () ∨ ((el2Enabled s).1 = true ∧
    ∃ record : ExceptionRecord, record.exceptype = .Exception_SupervisorCall ∧ record.pavalid =
        false ∧
      next = ((AArch64_TakeException EL2 record s.regs._PC 0) >>= fun _ => pure ()))

theorem trapOutcome_iff (s : State) (next : SailM Unit) :
    TrapOutcome s next ↔ next = pure () ∨ ((el2Enabled s).1 = true ∧
      ∃ record : ExceptionRecord, record.exceptype = .Exception_SupervisorCall ∧ record.pavalid =
          false ∧
        next = ((AArch64_TakeException EL2 record s.regs._PC 0) >>= fun _ => pure ())) := Iff.rfl

private theorem svcTrap_entry_tail (imm : BitVec 16) (s t : State) (same : Same s t)
    (enabled : (el2Enabled s).1 = true) :
    Lead (do
      let record ← ExceptionSyndrome .Exception_SupervisorCall
      let updated := { record with
        syndrome := Sail.BitVec.updateSubrange record.syndrome 15 0 imm
        trappedsyscallinst := true }
      let ret ← ThisInstrAddr 64
      AArch64_TakeException EL2 updated ret 0
      pure ()) t (TrapOutcome s) := by
  obtain ⟨record, syndrome, kind, noPa⟩ := trapReport t
  refine lr_keep (x := ExceptionSyndrome .Exception_SupervisorCall) (v := record) same syndrome
    fun u stable => ?_
  have readPc : RQ s (ThisInstrAddr 64) s.regs._PC := by
    intro v sameV
    exact ⟨v, by rw [thisInstrAddr_run, sameV.1], rfl, rfl, rfl, rfl⟩
  refine lr (x := ThisInstrAddr 64) (v := s.regs._PC) stable readPc fun final _ => ?_
  let updated : ExceptionRecord := { record with
    syndrome := Sail.BitVec.updateSubrange record.syndrome 15 0 imm
    trappedsyscallinst := true }
  let action : SailM Unit := AArch64_TakeException EL2 updated s.regs._PC 0 >>= fun _ => pure ()
  change Lead action final (TrapOutcome s)
  have reported : TrapOutcome s action := Or.inr ⟨enabled, updated, kind, noPa, rfl⟩
  exact lead_refl action final (TrapOutcome s) reported

theorem svcTrap_handoff (imm : BitVec 16) (s : State)
    (user : Debug.UserCtx s) :
    Lead (AArch64_CheckForSVCTrap imm) s (TrapOutcome s) := by
  unfold AArch64_CheckForSVCTrap
  refine lr_ex ⟨rfl, rfl, rfl, rfl⟩
    (keeps_occ_draw 2409 _ (fun _ _ => ⟨_, rfl⟩) s) fun _ t1 s1 => ?_
  refine lr_ex s1 (keeps_occ_draw 2410 _ (fun _ _ => ⟨_, rfl⟩) t1) fun _ t2 s2 => ?_
  refine lr_ex s2 (keeps_occ_draw 2411 _ (fun _ _ => ⟨_, rfl⟩) t2) fun _ t3 s3 => ?_
  refine lr s3 (rq_feature s .FEAT_FGT) fun _ stable => ?_
  cases fgt : featureAt s.regs .FEAT_FGT
  · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact lead_refl _ _ _ (Or.inl rfl)
  · simp only [↓reduceIte, bind_assoc]
    refine lr stable (rq_read_pstate s) fun _ atEL => ?_
    simp only [user.el0, EL0, beq_self_eq_true, ↓reduceIte, bind_assoc]
    refine lr atEL (svcTrap_usingA64 s user) fun _ inA64 => ?_
    simp only [Bool.not_false, pure_bind, ↓reduceIte, bind_assoc]
    refine lr inA64 (svcTrap_el1A64 s user) fun _ el1A64 => ?_
    simp only [Bool.not_false, ↓reduceIte, bind_assoc]
    refine lr el1A64 (rq_el2Enabled s user.noAArch32Above.2.2) fun _ afterEL2 => ?_
    cases enabled : (el2Enabled s).1
    · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
      exact lead_refl _ _ _ (Or.inl rfl)
    · simp only [↓reduceIte, bind_assoc]
      refine lr afterEL2 (keeps_el2_trapRead s) fun _ instructionTrap => ?_
      cases trapped : (_get_HFGITR_EL2_Type_SVC_EL0 (Register.HFGITR_EL2.get s.regs) == 1#1)
      · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact lead_refl _ _ _ (Or.inl rfl)
      · simp only [↓reduceIte, bind_assoc]
        refine lr instructionTrap (rq_read_hcr s) fun _ hcrRead => ?_
        refine lr hcrRead (rq_read_hcr s) fun _ hcrAgain => ?_
        cases outsideHost : (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get s.regs) +++
            _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) != 3#2)
        · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
          exact lead_refl _ _ _ (Or.inl rfl)
        · simp only [↓reduceIte, bind_assoc]
          have readEL3 : RQ s (HaveEL EL3) (haveEL s.regs EL3) := by
            intro t same
            apply keeps_of_run
            rw [IsaWitness.Std.Regime.haveEL_run, same.1]
          refine lr hcrAgain readEL3 fun _ level => ?_
          cases el3 : haveEL s.regs EL3
          · simp only [Bool.not_false, ↓reduceIte, pure_bind, bind_assoc]
            exact svcTrap_entry_tail imm s _ level enabled
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind, bind_assoc]
            have readScr : RQ s (readReg Register.SCR_EL3 : SailM (BitVec 64))
                (Register.SCR_EL3.get s.regs) :=
              by
              intro t same
              exact keeps_of_run (by rw [← same.1]; rfl)
            refine lr level readScr fun _ security => ?_
            cases trapEnabled : (_get_SCR_EL3_Type_FGTEn (Register.SCR_EL3.get s.regs) == 1#1)
            · simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
              exact lead_refl _ _ _ (Or.inl rfl)
            · simp only [↓reduceIte, bind_assoc]
              exact svcTrap_entry_tail imm s _ security enabled

end IsaWitness.Std.UserView.Decode
end
