/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Arch.Kit.SveAccess.Entry
public import IsaWitness.Chip.GB10.FpEntryLiveness
public import IsaWitness.Std.Arch.Exception.VectorAccessEntry
import all IsaWitness.Chip.GB10.FpEntryLiveness
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.TakeException
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Model.SimdAccess

public section
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Chip Regime SimdAccess SveAccess
set_option autoImplicit false
set_option maxRecDepth 14000

private theorem cntd_vectorEntry_taken (target : BitVec 2) (record : ExceptionRecord) (s before : State)
    (same : Drive.Same s before) (user : Debug.UserCtx s) (halted : haltedAt s.regs = false)
    (quiet : CatchQuiet s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (levels : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (enabled : target = EL2 → (el2Enabled s).1 = true)
    (kind : record.exceptype = .Exception_SVEAccessTrap) (noPa : record.pavalid = false) :
    ∃ final, AArch64_TakeException target record s.regs._PC 0 before =
      .error (.User (.Error_ExceptionTaken ())) final := by
  have notZero : target ≠ EL0 := by rcases levels with eq | eq | eq <;> rw [eq] <;> decide
  have has2 := (gb10_core_l1_features matched).2.2.1
  have has3 := (gb10_core_l1_features matched).2.2.2.1
  have available : Regime.haveEL s.regs target = true := by
    rcases levels with eq | eq | eq <;> rw [eq] <;>
      simp [Regime.haveEL, EL0, EL1, EL2, EL3, has2, has3]
  have ctx := exceptionEntry_ctx_of_available s before same user halted
    (featureAt_of_commonFeature (matchesChip_of_full matched) gb10_no_rme) (gb10_no_tme matched)
    target notZero available enabled
  have beforeQuiet : CatchQuiet before := by unfold CatchQuiet at *; rwa [same.1]
  exact takeVectorAccessException_el0_taken _ record s.regs._PC 0 before ctx beforeQuiet
    (same.1 ▸ user.el0) (same.1 ▸ entryLivenessConfig_of_matches matched)
    (.inl kind) ((same.1 ▸ encoding).not_t16) noPa

theorem cntd_enterTrap_taken (target : BitVec 2) (s : State)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false)
    (quiet : CatchQuiet s) (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (levels : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (enabled : target = EL2 → (el2Enabled s).1 = true) :
    ∃ final, (enterTrap .Exception_SVEAccessTrap 0#25 target).run s =
      .error (.User (.Error_ExceptionTaken ())) final := by
  obtain ⟨record, before, kind, noPa, same, handoff⟩ :=
    enterTrap_handoff .Exception_SVEAccessTrap 0#25 target s
  obtain ⟨final, entered⟩ := cntd_vectorEntry_taken target record s before same user halted quiet
    encoding matched levels enabled kind noPa
  exact ⟨final, handoff.trans entered⟩

theorem cntd_enterTrap_btt (target : BitVec 2) (s : State)
    (a64 : s.regs.PSTATE.nRW = 0#1) :
    KeepsBtt (enterTrap .Exception_SVEAccessTrap 0#25 target).run s := by
  intro valid
  obtain ⟨record, before, _, _, same, handoff⟩ :=
    enterTrap_handoff .Exception_SVEAccessTrap 0#25 target s
  rw [handoff]
  exact takeException_btt_a64 target record s.regs._PC 0 before
    (same.1.symm ▸ valid) (same.1.symm ▸ a64) (same.1.symm ▸ valid)

end IsaWitness.Chip.GB10
end
