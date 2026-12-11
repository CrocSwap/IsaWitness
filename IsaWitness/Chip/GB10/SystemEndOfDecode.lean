/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.BtiLiveness

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

/-- The actual end-of-decode action either returns without changing state or
completes the GB10 branch-target exception. -/
theorem gb10_systemEndOfDecode_outcomes (s : State)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    __ArmCertEndOfDecode () s = .ok () s ∨
      ∃ final, __ArmCertEndOfDecode () s = .error (.User (.Error_ExceptionTaken ())) final := by
  cases bti : featureAt s.regs .FEAT_BTI with
  | false => exact Or.inl (eod_off s bti)
  | true =>
    rw [eod_on_btc s bti user.aarch64 user.aa64el0, btc_run s bti user.aarch64 user.aa64el0]
    cases fault : btiFault s with
    | false => exact Or.inl (by simp only [Bool.false_eq_true, ↓reduceIte])
    | true =>
      simp only [↓reduceIte, bteAt_run]
      exact Or.inr (gb10_branchTargetException_taken (pcBits s) s user halted quiet latch matched)

end IsaWitness.Chip.GB10
end
