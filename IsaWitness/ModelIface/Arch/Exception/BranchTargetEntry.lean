/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.ModelFactsShimsAdd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.UndefEntry
public import IsaWitness.ModelIface.Arch.Exception.Internal.AbortHandoff

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
variable [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime

namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option Elab.async false

omit hMF in
private noncomputable def btiRoute (s : State) : Bool :=
  (el2Enabled s).1 && (Register.HCR_EL2.get s.regs).getLsbD 27

private theorem route_keeps (s j : State) (sameJ : Same s j)
    (el0 : s.regs.PSTATE.EL = EL0) (no32 : featureAt s.regs .FEAT_AA32EL3 = false) :
    Keeps (do
      if ← (do
        let p ← readReg Register.PSTATE
        pure (p.EL == EL0)) then
        if ← EL2Enabled () then
          let hcr ← readReg Register.HCR_EL2
          pure (_get_HCR_EL2_Type_TGE hcr == 1#1)
        else pure false
      else pure false : SailM Bool) j (btiRoute s) := by
    simp only [bind_assoc]
    apply kr sameJ (rq_read_pstate s)
    intro after sameAfter
    simp only [el0, beq_self_eq_true, pure_bind, ite_true]
    apply kr sameAfter (rq_el2Enabled s no32)
    intro final sameFinal
    unfold btiRoute
    cases enabled : (el2Enabled s).1
    · exact keeps_pure false final
    · simp only [Bool.true_and, ite_true]
      exact kr sameFinal (rq_read_hcr s) fun t _ => by
        rw [hcr_tge_beq]
        exact keeps_pure _ t

private theorem target_keeps (s j : State) (sameJ : Same s j)
    (el0 : s.regs.PSTATE.EL = EL0) (no32 : featureAt s.regs .FEAT_AA32EL3 = false) :
    Keeps (do
      let routed ← (do
        if ← (do
          let p ← readReg Register.PSTATE
          pure (p.EL == EL0)) then
          if ← EL2Enabled () then
            let hcr ← readReg Register.HCR_EL2
            pure (_get_HCR_EL2_Type_TGE hcr == 1#1)
          else pure false
        else pure false : SailM Bool)
      pure (if routed then EL2 else EL1) : SailM (BitVec 2)) j
      (undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)) :=
    keeps_bindv (route_keeps s j sameJ el0 no32) fun after _ => by
      rw [undefTarget_eq]
      exact keeps_pure _ after

private theorem branchTargetSyndrome_keeps (s : State) :
    ∃ r : ExceptionRecord, Keeps (ExceptionSyndrome .Exception_BranchTarget) s r ∧
      r.exceptype = .Exception_BranchTarget ∧ r.ipavalid = false ∧ r.pavalid = false :=
  ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

/-- The EL0 BTI exception enters at the level selected by the model's
EL2/TGE query, with the actual branch-target record and return PC. -/
theorem branchTargetException_handoff_with_record (va : BitVec 52) (s : State) (el0 :
    s.regs.PSTATE.EL = EL0)
    (no32 : featureAt s.regs .FEAT_AA32EL3 = false) :
    Lead (AArch64_BranchTargetException va) s (fun next => ∃ record : ExceptionRecord,
      record.exceptype = .Exception_BranchTarget ∧ record.ipavalid = false ∧ record.pavalid = false
          ∧
      next = AArch64_TakeException (undefTarget (el2Enabled s).1
        ((Register.HCR_EL2.get s.regs).getLsbD 27)) record s.regs._PC 0) := by
  unfold AArch64_BranchTargetException
  refine lr (same_refl' s) (v := s.regs._PC)
    (show RQ s (ThisInstrAddr 64) s.regs._PC from fun t eq =>
      ⟨t, by rw [thisInstrAddr_run, eq.1], rfl, rfl, rfl, rfl⟩) fun u sameU => ?_
  obtain ⟨record, syndrome, kind, noIpa, noPa⟩ := branchTargetSyndrome_keeps u
  refine lr_keep sameU syndrome fun v sameV => ?_
  refine lr sameV (rq_read_pstate s) fun w sameW => ?_
  refine lr sameW (rq_read_pstate s) fun j sameJ => ?_
  have lower : (BitVec.toNat EL0 >b BitVec.toNat EL1) = false := rfl
  simp only [el0, lower, Bool.false_eq_true, ite_false]
  refine lr_keep sameJ (target_keeps s j sameJ el0 no32) fun after _ => ?_
  let value := Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange record.syndrome 1 0
      s.regs.PSTATE.BTYPE)
    24 2 (Zeros (n := 23))
  let reported := {record with syndrome := value}
  let entry := AArch64_TakeException (undefTarget (el2Enabled s).1
    ((Register.HCR_EL2.get s.regs).getLsbD 27)) reported s.regs._PC 0
  have recordKind : reported.exceptype = .Exception_BranchTarget := kind
  change Lead entry after (fun next => ∃ record : ExceptionRecord,
    record.exceptype = .Exception_BranchTarget ∧ record.ipavalid = false ∧ record.pavalid = false ∧
    next = AArch64_TakeException (undefTarget (el2Enabled s).1
      ((Register.HCR_EL2.get s.regs).getLsbD 27)) record s.regs._PC 0)
  exact lead_refl entry after _ ⟨reported, recordKind, noIpa, noPa, rfl⟩

/-- The branch-target handoff with only the routed exception kind exposed. -/
theorem branchTargetException_handoff (va : BitVec 52) (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32 : featureAt s.regs .FEAT_AA32EL3 = false) :
    Lead (AArch64_BranchTargetException va) s (fun next => ∃ record : ExceptionRecord,
      record.exceptype = .Exception_BranchTarget ∧
      next = AArch64_TakeException (undefTarget (el2Enabled s).1
        ((Register.HCR_EL2.get s.regs).getLsbD 27)) record s.regs._PC 0) := by
  obtain ⟨next, before, ⟨record, kind, _, _, call⟩, frame, routed⟩ :=
    branchTargetException_handoff_with_record va s el0 no32
  exact ⟨next, before, ⟨record, kind, call⟩, frame, routed⟩

end IsaWitness.Std.Exception
end
