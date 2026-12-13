/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Debug.Internal.OffStmt
public import IsaWitness.ModelIface.Arch.Exception.Internal.Catch
public import IsaWitness.ModelIface.Arch.Exception.Internal.Run

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! The model queries used to derive debug and branch-recording premises from register data. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime

namespace IsaWitness.Std.Debug

set_option autoImplicit false

-- CORE: The external debug read overlays MDCCSR bits 30:29 without changing the three halt guards.
/-- EDSCR's halt guards are preserved by its architectural read. -/
theorem edscrHaltFields (raw : BitVec 32) (channel : BitVec 2) :
    let view := Sail.BitVec.updateSubrange raw 30 29 channel
    _get_EDSCR_Type_HDE view = _get_EDSCR_Type_HDE raw ∧
    _get_EDSCR_Type_TDA view = _get_EDSCR_Type_TDA raw ∧
    _get_EDSCR_Type_STATUS view = _get_EDSCR_Type_STATUS raw := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i hi <;>
    have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  all_goals
    rcases small with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp (config := {decide := true}) [_get_EDSCR_Type_HDE, _get_EDSCR_Type_TDA,
        _get_EDSCR_Type_STATUS,
      Sail.BitVec.extractLsb, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange',
      BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_shiftLeft]

theorem edscr_answers (s : State) :
    Answers (EDSCR_read ()) s (Exception.edscrB s.regs) := by
  intro t same
  rw [← same.1]
  exact ⟨t, Exception.edscr_read_run t, rfl, rfl, rfl, rfl⟩

theorem edeccr_answers (s : State) :
    Answers (EDECCR_read ()) s (BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32) := by
  intro t same
  rw [← same.1]
  refine ⟨t, ?_, rfl, rfl, rfl, rfl⟩
  change EStateM.Result.ok (Sail.BitVec.updateSubrange (Register._EDECCR.get t.regs) 31 0
    (BitVec.slice (Register.OSECCR_EL1.get t.regs) 0 32)) t = _
  rw [Exception.upd_full32]

private theorem elUsing_noAA32_run (s : State) (el : BitVec 2)
    (h32 : haveAArch32EL s.regs el = false) :
    ELUsingAArch32 el s =
      .ok false (bumpState 488 (bumpState 487 (isSecureBelowEL3 s).2)) := by
  have hr := isSecureBelowEL3_regs s
  unfold ELUsingAArch32 ELStateUsingAArch32
  simp [bind, EStateM.bind, isSecureBelowEL3_run, occLabel_run, PreSail.undefined_bool_at,
    PreSail.chooseAt, get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure,
    elK_run, elK, bump_regs, hr, h32, ArmFull.assert, PreSail.assert]

-- CORE: Normalizes the architectural PAUSED and SBRBE alternatives, preserving all read and draw
-- effects.
theorem branchRecordAllowed_el0 (s : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : featureAt s.regs .FEAT_AA32EL0 = false) (h3 : haveEL s.regs EL3 = true)
    (hoff : _get_MDCR_EL3_Type_SBRBE (Register.MDCR_EL3.get s.regs) = 0#2) :
    Answers (BranchRecordAllowed s.regs.PSTATE.EL) s false := by
  intro t same
  rw [h0]
  let u := bumpState 488 (bumpState 487 (isSecureBelowEL3 t).2)
  have hr : u.regs = s.regs := (isSecureBelowEL3_regs t).trans same.1
  have hrun : ELUsingAArch32 EL0 t = .ok false u :=
    elUsing_noAA32_run t EL0 (by simpa [haveAArch32EL, same.1] using h32)
  have hne : (EL0 == EL3) = false := by decide
  have hFrame : IsaWitness.Std.Exception.Drive.Same t u := by
    have ht : haveEL t.regs EL3 = true := same.1 ▸ h3
    simp [IsaWitness.Std.Exception.Drive.Same, u, isSecureBelowEL3, ht, bumpState]
  refine ⟨u, ?_, hFrame.1, hFrame.2.1, hFrame.2.2.1, hFrame.2.2.2⟩
  have hDisable :
      _get_MDCR_EL3_Type_SBRBE (s.regs.bank_BitVec_64 .MDCR_EL3) = 0#2 := hoff
  unfold BranchRecordAllowed
  simp [bind, EStateM.bind, hrun, PreSail.readReg_apply, haveEL_run, hr, hne,
    h3, hDisable, pure, EStateM.pure, sail_ite_apply]

end IsaWitness.Std.Debug
