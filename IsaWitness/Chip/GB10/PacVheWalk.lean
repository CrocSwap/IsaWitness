/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseWalkFields
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacGranule
public import IsaWitness.Std.UserView.Decode.Forms.Internal.PacTxSize

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.Translate.Proof

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 1700000

/-- The actual VHE walk-parameter query returns both address-size slices on
the measured GB10 descriptor format. Both TG encodings retain their source
fallbacks. -/
theorem gb10_pacWalkParams_el20 (range : VARange) (s : State)
    (matched : MatchesChipFull gb10 s.regs)
    (lo : _get_TCR_EL2_Type_T0SZ (Register.TCR_EL2.get s.regs) = 16#6)
    (hi : _get_TCR_EL2_Type_T1SZ (Register.TCR_EL2.get s.regs) = 16#6) :
    ∃ wp t, AArch64_S1TTWParamsEL20 .SS_NonSecure range s = .ok wp t ∧
      t.regs = s.regs ∧ wp.txsz = 16#6 ∧ wp.d128 = 0#1 := by
  obtain ⟨wp, t, actual, regs, fields⟩ := gb10_hostWalkFields_el20 range s matched lo hi
  exact ⟨wp, t, actual, regs, fields.txsz, fields.d128⟩

private theorem gb10_getPacWalkParams_el20 (address : BitVec 64) (s : State)
    (matched : MatchesChipFull gb10 s.regs)
    (lo : _get_TCR_EL2_Type_T0SZ (Register.TCR_EL2.get s.regs) = 16#6)
    (hi : _get_TCR_EL2_Type_T1SZ (Register.TCR_EL2.get s.regs) = 16#6) :
    ∃ wp t, AArch64_GetS1TTWParams .Regime_EL20 .SS_NonSecure address s = .ok wp t ∧
      t.regs = s.regs ∧ wp.txsz = 16#6 ∧ wp.d128 = 0#1 := by
  obtain ⟨wp, t, actual, regs, fields⟩ := gb10_getHostWalkFields_el20 address s matched lo hi
  exact ⟨wp, t, actual, regs, fields.txsz, fields.d128⟩

/-- The actual VHE-controlled walk, including both halves selected by pointer
bit 55, supplies the bottom PAC bit from the signed T0SZ and Linux T1SZ slices. -/
theorem gb10_bottomPACBit_48 (top : BitVec 1) (s : State)
    (user : Debug.UserCtx s) (shape : VheWitnessShape s)
    (t1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs))
    (ns : NonSecureCycle s.regs) :
    ∃ t, CalculateBottomPACBit top s = .ok 48 t ∧ t.regs = s.regs := by
  obtain ⟨host, field0, field1⟩ := vheHostTxsz shape t1sz
  refine bottomPACBit_of_walkSize top s .Regime_EL20 .SS_NonSecure 16#6 (by decide) (by decide) ?_ ?_ ?_
  · intro t same
    rw [user.el0]
    obtain ⟨u, ran, regs⟩ := gb10_translationRegime_vhe t (userCtx_congr user same)
      (same.symm ▸ ns) (same.symm ▸ host)
    exact ⟨u, ran, regs.trans same⟩
  · intro t same
    obtain ⟨u, ran, regs⟩ := gb10_currentSecurity_el0_nonSecure t (userCtx_congr user same) (same.symm ▸ ns)
    exact ⟨u, ran, regs.trans same⟩
  · intro t same
    obtain ⟨wp, u, ran, regs, txsz, d128⟩ := gb10_getPacWalkParams_el20 _ t
      (same.symm ▸ shape.hardware.full) (same.symm ▸ field0) (same.symm ▸ field1)
    exact ⟨wp, u, ran, regs.trans same, txsz, d128⟩

end IsaWitness.Chip.GB10
end
