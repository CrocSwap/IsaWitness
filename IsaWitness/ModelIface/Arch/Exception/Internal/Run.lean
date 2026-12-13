/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Run
import IsaWitness.ModelIface.Arch.Exception.Defs.Run
public import IsaWitness.ModelIface.Arch.Exception.Feat

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! Run lemmas for the configuration queries reached by exception entry and return: each query
returns a
function of the register file and leaves the state unchanged. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false

theorem haveEL_run (el : BitVec 2) (s : State) : HaveEL el s = .ok (haveELB s.regs el) s := by
  unfold HaveEL haveELB
  by_cases h01 : (el == 0#2 || el == 1#2) = true
  · simp [h01, pure, EStateM.pure, EL0, EL1] at *
  · by_cases h2 : (el == 2#2) = true
    · have : (el == EL0 || el == EL1) = false := by simpa [EL0, EL1] using h01
      simp only [this, h2, EL2, Bool.false_eq_true, ite_false, ite_true, bind, EStateM.bind,
        isFeatureImplemented_run, pure, EStateM.pure] at *
      cases featureAt s.regs .FEAT_AA64EL2 <;> simp [h01, h2] <;> rfl
    · have : (el == EL0 || el == EL1) = false := by simpa [EL0, EL1] using h01
      have h2' : (el == EL2) = false := by simpa [EL2] using h2
      simp only [this, h2', Bool.false_eq_true, ite_false, bind, EStateM.bind,
          isFeatureImplemented_run, pure,
        EStateM.pure] at *
      cases featureAt s.regs .FEAT_AA64EL3 <;> simp [h01, h2] <;> rfl

theorem edscr_read_run (s : State) : EDSCR_read () s = .ok (edscrB s.regs) s := rfl

theorem halted_run (s : State) : Halted () s = .ok (haltedB s.regs) s := by
  unfold Halted haltedB
  simp only [bind, EStateM.bind, edscr_read_run, pure, EStateM.pure]
  cases _get_EDSCR_Type_STATUS (edscrB s.regs) == 0b000001#6 <;> rfl

end IsaWitness.Std.Exception
