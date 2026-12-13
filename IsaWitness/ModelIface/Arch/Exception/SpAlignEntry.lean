/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.UndefEntry
import IsaWitness.ModelIface.Arch.Exception.Internal.AbortHandoff

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception.Drive IsaWitness.Std.Regime

namespace IsaWitness.Std.Exception

set_option autoImplicit false

private theorem spAlignmentSyndrome_keeps (s : State) :
    ∃ record : ExceptionRecord, Keeps (ExceptionSyndrome .Exception_SPAlignment) s record ∧
      record.exceptype = .Exception_SPAlignment ∧ record.syndrome = 0 ∧
      record.ipavalid = false ∧ record.pavalid = false :=
  ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The EL0 stack alignment fault carries its actual syndrome record and return PC to the routed
  exception entry. -/
theorem spAlignmentFault_handoff_with_record (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32 : featureAt s.regs .FEAT_AA32EL3 = false) :
    Lead (AArch64_SPAlignmentFault ()) s (fun next => ∃ record : ExceptionRecord,
      record.exceptype = .Exception_SPAlignment ∧ record.syndrome = 0 ∧
      record.ipavalid = false ∧ record.pavalid = false ∧
      next = AArch64_TakeException (undefTarget (el2Enabled s).1
        ((Register.HCR_EL2.get s.regs).getLsbD 27)) record s.regs._PC 0) := by
  unfold AArch64_SPAlignmentFault
  refine lr (same_refl' s) (v := s.regs._PC)
    (show RQ s (ThisInstrAddr 64) s.regs._PC from fun t eq =>
      ⟨t, by rw [thisInstrAddr_run, eq.1], rfl, rfl, rfl, rfl⟩) fun u sameU => ?_
  obtain ⟨record, syndrome, kind, zero, noIpa, noPa⟩ := spAlignmentSyndrome_keeps u
  refine lr_keep sameU syndrome fun v sameV => ?_
  refine lr sameV (rq_read_pstate s) fun w sameW => ?_
  simp only [el0]
  let route := (el2Enabled s).1 && (Register.HCR_EL2.get s.regs).getLsbD 27
  have query : Keeps (do
      if ← EL2Enabled () then
        let hcr ← readReg Register.HCR_EL2
        pure (_get_HCR_EL2_Type_TGE hcr == 1#1)
      else pure false : SailM Bool) w route := by
    apply kr sameW (rq_el2Enabled s no32)
    intro after sameAfter
    unfold route
    cases enabled : (el2Enabled s).1
    · exact keeps_pure false after
    · simp only [Bool.true_and, ite_true]
      exact kr sameAfter (rq_read_hcr s) fun t _ => by
        rw [hcr_tge_beq]
        exact keeps_pure _ t
  have target : Keeps (do
      let routed ← (do
        if ← EL2Enabled () then
          let hcr ← readReg Register.HCR_EL2
          pure (_get_HCR_EL2_Type_TGE hcr == 1#1)
        else pure false : SailM Bool)
      pure (if routed then EL2 else EL1) : SailM (BitVec 2)) w
      (undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)) :=
    keeps_bindv query fun after _ => by
      rw [undefTarget_eq]
      exact keeps_pure _ after
  refine lr_keep sameW target fun after _ => ?_
  exact lead_refl _ after _ ⟨record, kind, zero, noIpa, noPa, rfl⟩

/-- The EL0 stack alignment fault carries its actual syndrome record and return PC to the routed
  exception entry. -/
theorem spAlignmentFault_handoff (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32 : featureAt s.regs .FEAT_AA32EL3 = false) :
    Lead (AArch64_SPAlignmentFault ()) s (fun next => ∃ record : ExceptionRecord,
      record.exceptype = .Exception_SPAlignment ∧ record.syndrome = 0 ∧
      next = AArch64_TakeException (undefTarget (el2Enabled s).1
        ((Register.HCR_EL2.get s.regs).getLsbD 27)) record s.regs._PC 0) := by
  obtain ⟨action, before, ⟨record, kind, zero, _, _, call⟩, same, runEq⟩ :=
    spAlignmentFault_handoff_with_record s el0 no32
  exact ⟨action, before, ⟨record, kind, zero, call⟩, same, runEq⟩


end IsaWitness.Std.Exception
