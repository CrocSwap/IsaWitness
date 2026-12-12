/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.Std.UserView.Leak.Internal.Leak.Fault.EntryEvents
import all IsaWitness.Chip.GB10.SveAbortTrace
import all IsaWitness.Chip.GB10.SveExactPath
import all IsaWitness.Chip.GB10.SveAbortLevel
import IsaWitness.Std.Arch.Exception.SpAlignEntry
import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Chip.GB10.SveActiveBase
public import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import IsaWitness.Std.Base.Draw
import IsaWitness.Std.UserView.Decode.Outcome.Internal.CycleOutcome

import all IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.Arch.Exception.Internal.Entry
public import IsaWitness.Chip.GB10.MemoryExceptionEntry
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly

import all IsaWitness.Chip.GB10.MemoryExceptionEntry
import IsaWitness.Std.UserView.Agreement.Internal.CycleReads
import IsaWitness.Std.Arch.Exception.Internal.AbortHandoff
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved

import IsaWitness.Std.UserView.Decode.Handoff.Internal.TakeException

import all IsaWitness.Std.Cycle.Proof.EntrySyncEnd
namespace IsaWitness.Chip.GB10
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Chip
open IsaWitness.Std.LdstKit IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false
set_option maxRecDepth 16000

open IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.Cycle.Proof
public theorem sve_sp_fault_events (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs) :
    ∃ final, AArch64_SPAlignmentFault () s = .error (.User (.Error_ExceptionTaken ())) final ∧
      final.events = s.events := by
  have user := ((cycleExecReady_iff _).1 phase).1.user
  obtain ⟨_, before, ⟨record, kind, _, _, noPa, rfl⟩, frame, exactRun⟩ :=
    spAlignmentFault_handoff_with_record s user.el0 user.noAArch32Above.2.2
  have noLength : ¬ EntryReportReadsLength record.exceptype := by
    simp [entryReportReadsLength_iff, kind]
  have recordReady : EntryLivenessRecord before.regs record :=
    EntryLivenessRecord.intro (by simp [entryLivenessKind_iff, kind]) (fun h => False.elim (noLength h)) noPa
  obtain ⟨after, actual, _, _, _⟩ := memoryFaultEntry_trace s before frame.1 phase matched record recordReady
  have regs := frame.1
  let target := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  obtain ⟨step,_⟩ := (cycleExecReady_iff s).1 phase
  have beforeStep := CycleReads.stepReady_same_regs regs step
  have cfg : MatchesChipFull gb10 before.regs := regs.symm ▸ matched
  have targetAt : target =
    undefTarget (el2Enabled before).1 ((Register.HCR_EL2.get before.regs).getLsbD 27) := by
    unfold target
    rw [el2Enabled_congr s before regs step.user.noAArch32Above.2.2, regs]
  have ctx : Iesb.EntryCtx target before := by
    rw [targetAt]
    exact branchTargetEntry_ctx before before (same_refl' before) beforeStep.user beforeStep.off
      (featureAt_of_commonFeature (matchesChip_of_full cfg) gb10_no_rme) (gb10_no_tme cfg)
  have quiet := catchQuiet_of_off before before beforeStep.off (same_refl' before)
  exact ⟨after,exactRun.trans actual,(takeException_events target record _ _ before after ctx quiet _ actual).trans frame.2.2.2⟩

private theorem sp_check_events (p : Prog) (s : State) (phase : CycleExecReady s)
    (matched : MatchesChipFull gb10 s.regs) (bad : spBad s.regs = true) :
    ∃ z, (spCheckProg p).run s = .error (.User (.Error_ExceptionTaken ())) z ∧ z.events = s.events := by
  let t := skipState (regime0Sites (bumpState 1352 s).regs ++ [667]) (bumpState 1352 s)
  have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have actual : spBad t.regs = true := same.symm ▸ bad
  obtain ⟨z, ran, level⟩ := sve_sp_fault_events t
    (Decode.cycleExecReady_sameRegs same phase) (same.symm ▸ matched)
  have hm : t.events = s.events := (frame (regime0Sites (bumpState 1352 s).regs ++ [667]) (bumpState 1352 s)).2.1
  rw [hm] at level
  refine ⟨z,?_,level⟩
  unfold t at actual ran
  simp only [spCheckProg, Prog.run_bump, Prog.run_skip, Prog.run_test, actual, ite_true,
    Prog.run_call, Call.run, Exc.run, ran]

public theorem sve_base_events (rn : BitVec 5) (active : Bool) (idle fetch : Prog) (s : State)
    (phase : CycleExecReady s) (matched : MatchesChipFull gb10 s.regs) {ex : exception} {t : State}
    (ran : (selectBase rn active idle fetch).run s = .error (.User ex) t)
    : t.events = s.events ∨
    ∃ u, u.regs = s.regs ∧ u.mem = s.mem ∧ u.events = s.events ∧
      (if active then fetch else idle).run u = .error (.User ex) t := by
  by_cases safe : rn.toNat ≠ 31 ∨ spBad s.regs = false
  · right
    cases active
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
    · exact .inr ⟨u,rfl,rfl,rfl,ran⟩
    · obtain ⟨z,h,level⟩ := sp_check_events idle u (Decode.cycleExecReady_sameRegs (by rfl : u.regs = s.regs) phase) matched bad
      change (spCheckProg idle).run u = _ at ran
      rw [h] at ran
      cases ran
      exact .inl level
  · obtain ⟨z,h,level⟩ := sp_check_events fetch s phase matched bad
    simp only [selectBase,Bool.not_true,Bool.false_eq_true,ite_false,sp,beq_self_eq_true,ite_true,h] at ran
    cases ran
    exact .inl level

end IsaWitness.Chip.GB10
