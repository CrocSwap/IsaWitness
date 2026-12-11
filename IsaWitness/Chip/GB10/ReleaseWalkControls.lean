/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.ReleaseDischargeQueries
public import IsaWitness.Chip.GB10.ReleaseWalkFields
public import IsaWitness.Chip.GB10.PacVheRegime
import all IsaWitness.Std.Arch.Debug.Internal.Config
public import IsaWitness.Std.UserView.Agreement.Internal.HostWalkQueries
import all IsaWitness.Chip.GB10.ReleaseDischargeState
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Std.Kit.Translate.Internal.Equiv

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView IsaWitness.Chip
open IsaWitness.Std.Exception
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 16000

private theorem maskedSlice {bits : RegisterBits 64} {w : BitVec 64} (h : bits.holds w)
    (offset width : Nat) (known : bits.mask.extractLsb' offset width = BitVec.allOnes width) :
    w.extractLsb' offset width = bits.value.extractLsb' offset width := by
  have slice := congrArg (fun v : BitVec 64 => v.extractLsb' offset width) h
  simpa only [BitVec.extractLsb'_and, known, BitVec.and_allOnes] using slice

/-- Release readbacks for the VHE EL0 walk and its debug check.
HCR_EL2.E2H/TGE and the non-secure execution context select EL2&0. This regime skips
stage two in both FullTranslate and the stage-one table walk. HCR_EL2.VM is also clear.
MDSCR_EL1.MDE and EDSCR.HDE gate the debug exception and halting paths, respectively.
The TCR_EL2 and SCTLR_EL2 fields give the remaining walk controls. -/
structure ReleaseWalkControls (s : State) : Prop where
  ips : _get_TCR_EL2_Type_IPS (Register.TCR_EL2.get s.regs) = 2#3
  ee : _get_SCTLR_EL2_Type_EE (Register.SCTLR_EL2.get s.regs) = 0#1
  wxn : _get_SCTLR_EL2_Type_WXN (Register.SCTLR_EL2.get s.regs) = 0#1
  ha : (Register.TCR_EL2.get s.regs).extractLsb' 39 1 = 1#1
  hd : (Register.TCR_EL2.get s.regs).extractLsb' 40 1 = 1#1
  dataCache : runVal (AArch64_S1DCacheEnabled .Regime_EL20) s = some true
  instructionCache : runVal (AArch64_S1ICacheEnabled .Regime_EL20) s = some true
  hostRegime : runVal (TranslationRegime EL0) s = some .Regime_EL20
  stageTwoOff : _get_HCR_EL2_Type_VM (Register.HCR_EL2.get s.regs) = 0#1
  debugQuiet : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1

/-- Discharge the live walk controls from the host, user-context and debug readbacks. -/
theorem gb10_release_walkControls {s : State} (shape : VheWitnessShape s) (user : Debug.UserCtx s)
    (ns : NonSecureCycle s.regs)
    (mde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1)
    (hde : _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1) : ReleaseWalkControls s := by
  obtain ⟨dc, ic⟩ := hostCaches (s := s) (maskedSlice shape.sctlr 2 1 rfl) (maskedSlice shape.sctlr 12 1 rfl)
  obtain ⟨t, regime, _⟩ := gb10_translationRegime_vhe s user ns (vheHostAt shape)
  exact ⟨maskedSlice shape.tcr 32 3 rfl, maskedSlice shape.sctlr 25 1 rfl, maskedSlice shape.sctlr 19 1 rfl,
    maskedSlice shape.tcr 39 1 rfl, maskedSlice shape.tcr 40 1 rfl, dc, ic,
    by simp only [runVal, regime], by rw [shape.hcr]; rfl, mde, hde⟩

theorem gb10_release_walkControls_of_off {s : State} (shape : VheWitnessShape s) (user : Debug.UserCtx s)
    (ns : NonSecureCycle s.regs) (off : Debug.Off s) : ReleaseWalkControls s := by
  obtain ⟨w, answers, hde, _, _⟩ := off.noHalt.edscr
  obtain ⟨t, actual, _⟩ := answers s (same_refl' s)
  rw [edscr_read_run] at actual
  have observed := (EStateM.Result.ok.inj actual).1
  have field := Debug.edscrHaltFields (Register._EDSCR.get s.regs)
    (BitVec.slice (Register.MDCCSR_EL0.get s.regs) 29 2)
  rw [← observed] at hde
  exact gb10_release_walkControls shape user ns off.mdscr.2 (field.1.symm.trans hde)

theorem gb10_walk_parameters {s : State} (d : ReleaseStateDischarge s) (va : BitVec 64) :
    ∃ wp, runVal (AArch64_GetS1TTWParams .Regime_EL20 .SS_NonSecure va) s = some wp ∧
      Gb10HostWalkFields s.regs wp := by
  obtain ⟨_, lo, hi⟩ := vheHostTxsz d.vhe d.kernelT1sz
  obtain ⟨wp,t,got,_,fields⟩ := gb10_getHostWalkFields_el20 va s d.vhe.hardware.full lo hi
  exact ⟨wp, by simp only [runVal, got], fields⟩

theorem gb10_release_mair_queries (s : State) :
    ((List.range 8).all fun i =>
      runVal (S1ConstrainUnpredictableRESMAIR (Translate.mairByte vheMair i) true) s == some false) = true := by
  rfl

theorem gb10_release_lower_granule {s : State} (shape : VheWitnessShape s) {va : BitVec 64}
    (lower : va.getLsbD 55 = false) : tgDecode s va .Regime_EL20 = some .TGx_4KB := by
  have tg : _get_TCR_EL2_Type_TG0 (Register.TCR_EL2.get s.regs) = 0#2 := maskedSlice shape.tcr 14 2 rfl
  simp only [tgDecode, lower, Bool.false_eq_true, ite_false]
  change decodeTG0 (_get_TCR_EL2_Type_TG0 (Register.TCR_EL2.get s.regs)) = _
  rw [tg]
  rfl

end IsaWitness.Chip.GB10
end
