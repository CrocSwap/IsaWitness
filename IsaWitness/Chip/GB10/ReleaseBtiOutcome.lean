/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SystemEndOfDecode
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

import all IsaWitness.Chip.GB10.BtiLiveness
import all IsaWitness.Std.UserView.Cycle.Internal.CycleNoME
import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxHeartbeats 600000

/-- The real branch-target entry returns ExceptionTaken at a state ready for the cycle epilogue. -/
theorem gb10_branchTargetException_outcome (va : BitVec 52) (s : State)
    (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    ∃ after, AArch64_BranchTargetException va s = .error (.User (.Error_ExceptionTaken ())) after ∧
      CycleEpilogueReady after := by
  obtain ⟨step, security⟩ := (cycleExecReady_iff s).1 phase
  obtain ⟨_, before, ⟨record, kind, _, noPa, rfl⟩, same, routed⟩ :=
    branchTargetException_handoff_with_record va s step.user.el0 step.user.noAArch32Above.2.2
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have noTme : featureAt s.regs .FEAT_TME = false :=
    gb10_no_tme matched
  have noRme := featureAt_of_commonFeature (matchesChip_of_full matched) gb10_no_rme
  have ctx := branchTargetEntry_ctx s before same step.user step.off noRme noTme
  have quiet := catchQuiet_of_off s before step.off same
  obtain ⟨after, actual⟩ := takeException_el0_taken target record s.regs._PC 0 before ctx quiet
    (same.1 ▸ step.user.el0) (same.1 ▸ entryLivenessConfig_of_matches matched)
    (branchTargetLivenessRecord kind noPa (same.1 ▸ encoding))
  have receipt := ((Iesb.takeException_observed target record s.regs._PC 0 before ctx quiet).2
    (.Error_ExceptionTaken ()) after actual).2
  have entryPhase : CycleExecReady before := (cycleExecReady_iff before).2
    ⟨stepReady_of_same same step, same.1 ▸ security⟩
  have levels : target = EL1 ∨ target = EL2 := by
    unfold target
    rw [undefTarget_eq]
    split <;> simp
  have enables : target = EL2 → ∃ u, EL2Enabled () before = .ok true u := by
    intro at2
    have enabled := undefTarget_el2 _ _ at2
    have query := el2Enabled_run before
    rw [el2Enabled_congr s before same.1 step.user.noAArch32Above.2.2, enabled] at query
    exact ⟨_, query⟩
  exact ⟨after, routed.trans actual, entry_epilogue_of_exec entryPhase receipt levels enables⟩

/-- The end-of-decode guard either leaves execution readiness and program state intact
or reaches the epilogue through the actual branch-target exception. -/
theorem gb10_systemEndOfDecode_ready {Extra : State → Prop} (s : State)
    (phase : CycleExecReady s) (extra : Extra s) (latch : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    CycleOutcomeReady (fun t => CycleExecReady t ∧ Extra t) CycleEpilogueReady
      (__ArmCertEndOfDecode () s) := by
  have user := ((cycleExecReady_iff s).1 phase).1.user
  cases bti : featureAt s.regs .FEAT_BTI with
  | false => simpa only [eod_off s bti, CycleOutcomeReady] using And.intro phase extra
  | true =>
    rw [eod_on_btc s bti user.aarch64 user.aa64el0, btc_run s bti user.aarch64 user.aa64el0]
    cases fault : btiFault s with
    | false =>
      simpa only [Bool.false_eq_true, ↓reduceIte, CycleOutcomeReady] using And.intro phase extra
    | true =>
      simp only [↓reduceIte, bteAt_run]
      obtain ⟨_, taken, epilogue⟩ := gb10_branchTargetException_outcome (pcBits s) s phase latch matched
      simpa only [taken, CycleOutcomeReady, IsExceptionTaken, ite_true] using epilogue

end IsaWitness.Chip.GB10
end
