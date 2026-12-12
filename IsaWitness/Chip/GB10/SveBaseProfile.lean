/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveActiveBase
public import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import IsaWitness.Std.Base.Draw
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.LdstKit IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 16000

private theorem sp_taken (p : Prog) (s : State) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs) (bad : spBad s.regs = true) :
    ∃ z, (spCheckProg p).run s = .error (.User (.Error_ExceptionTaken ())) z := by
  let t := skipState (regime0Sites (bumpState 1352 s).regs ++ [667]) (bumpState 1352 s)
  have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have actual : spBad t.regs = true := same.symm ▸ bad
  obtain ⟨z, ran, _⟩ := gb10_spAlignmentFault_outcome t
    (Decode.cycleExecReady_sameRegs same phase) (same.symm ▸ matched)
  refine ⟨z,?_⟩
  unfold t at actual ran
  simp only [spCheckProg, Prog.run_bump, Prog.run_skip, Prog.run_test, actual, ite_true,
    Prog.run_call, Call.run, Exc.run, ran]

/-- A non-taken error must have come from the selected
continuation. An SP fault itself is taken, including on the optional idle check. -/
public theorem sve_base_profile (rn : BitVec 5) (active : Bool) (idle fetch : Prog) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs) {ex : exception} {t : State}
    (ran : (selectBase rn active idle fetch).run s = .error (.User ex) t)
    (notTaken : IsExceptionTaken ex ≠ true) :
    ∃ u, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      (if active then fetch else idle).run u = .error (.User ex) t := by
  by_cases safe : rn.toNat ≠ 31 ∨ spBad s.regs = false
  · cases active
    · obtain ⟨u,hr,hm,he,h⟩ := sve_empty_base rn idle fetch s safe
      exact ⟨u,hr,hm,he,h.symm.trans ran⟩
    · obtain ⟨u,hr,hm,he,h⟩ := sve_active_base rn idle fetch s safe
      exact ⟨u,hr,hm,he,h.symm.trans ran⟩
  have sp : rn.toNat = 31 := Classical.byContradiction fun ne => safe (.inl ne)
  have bad : spBad s.regs = true := by
    cases h : spBad s.regs
    · exact False.elim (safe (.inr h))
    · rfl
  cases active
  · let u := bumpState 514 s
    obtain ⟨check,took⟩ := undef_pure .bool trivial (nextLabel 514 s) u
    simp only [selectBase,Bool.not_false,ite_true,sp,beq_self_eq_true] at ran
    rw [Prog.run_choose,took] at ran
    cases check
    · exact ⟨u,rfl,rfl,rfl,ran⟩
    · obtain ⟨z,h⟩ := sp_taken idle u (Decode.cycleExecReady_sameRegs (by rfl : u.regs = s.regs) phase) matched bad
      change (spCheckProg idle).run u = _ at ran
      rw [h] at ran
      cases ran
      exact False.elim (notTaken rfl)
  · obtain ⟨z,h⟩ := sp_taken fetch s phase matched bad
    simp only [selectBase,Bool.not_true,Bool.false_eq_true,ite_false,sp,beq_self_eq_true,ite_true,h] at ran
    cases ran
    exact False.elim (notTaken rfl)

end IsaWitness.Chip.GB10
