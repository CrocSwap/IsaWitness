/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.EdscrHdeCore

/-!
# `ModelIface.Step.TwoRun.WalkCongr.HaltedOffTR`: `Debug.Off` gives `haltedAt = false`

The two-run rules' `hhalt` premise from `Debug.Off`, the debug-quiet label every card start label
carries. Same proof as `S4Proofs.HaltedOff.haltedAt_of_off`, here for the two-run layer.
-/

@[expose] public section
namespace IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

/-- `Debug.Off s` gives `haltedAt s.regs = false`. -/
theorem haltedAt_false_of_debugOff {s : State} (h : Debug.Off s) : haltedAt s.regs = false := by
  obtain ⟨w, hw, -, -, hst⟩ := h.noHalt.edscr
  obtain ⟨t, hrun, -⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  simp only [EDSCR_read, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply] at hrun
  injection hrun with hw' _
  subst hw'
  have e1 : Register._EDSCR.get s.regs = s.regs.bank_BitVec_32 Bank_BitVec_32._EDSCR := rfl
  have e2 : Register.MDCCSR_EL0.get s.regs = s.regs.bank_BitVec_64 Bank_BitVec_64.MDCCSR_EL0 := rfl
  rw [e1, e2] at hst
  unfold haltedAt
  rw [e1, e2]
  rcases hst with hst | hst <;> simp [hst]

end IsaWitness.ModelIface.Step.TwoRun.WalkCongr
