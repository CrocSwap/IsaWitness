/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbCheckedSuffix
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryProfileOwner
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySegment
public import IsaWitness.ModelIface.Core.Tools.NoUser
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryIesbSuffix

public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception
open IsaWitness.Std.Kit.Core.ObservationFrame
namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

source_no_user entryLevelQuery_noUser : fun target => ELUsingAArch32 target

private theorem taken_entry_checks {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64}
    {off : Int} {s t : State} {err : exception}
    (actual : AArch64_TakeException el rec ret off s = .error (.User err) t) :
    haveELB s.regs el = true ∧ ∃ checked,
      ELUsingAArch32 el s = .ok false checked ∧ checked.regs = s.regs ∧
        s.regs.PSTATE.EL.toNat ≤ el.toNat := by
  unfold AArch64_TakeException at actual
  cases available : haveELB s.regs el
  · simp only [bind, EStateM.bind, haveEL_run, available, Bool.false_eq_true, ite_false,
      pure, EStateM.pure, ArmFull.assert, PreSail.assert] at actual
    cases actual
  · refine ⟨rfl, ?_⟩
    simp only [bind, EStateM.bind, haveEL_run, available, ite_true, pure, EStateM.pure] at actual
    cases mode : ELUsingAArch32 el s with
    | error e checked =>
      rw [mode] at actual
      have same := EStateM.Result.error.inj actual
      obtain ⟨rfl, rfl⟩ := same
      exact (entryLevelQuery_noUser el s err _ mode).elim
    | ok is32 checked =>
      rw [mode] at actual
      cases is32
      · have same := elUsingAArch32_regs el s
        rw [mode] at same
        change checked.regs = s.regs at same
        refine ⟨checked, rfl, same, ?_⟩
        by_cases h : s.regs.PSTATE.EL.toNat ≤ el.toNat
        · exact h
        · exfalso
          have below : (el.toNat ≥b (Register.PSTATE.get checked.regs).EL.toNat) = false := by
            change (el.toNat ≥b checked.regs.PSTATE.EL.toNat) = false
            simp [same, GE.ge, h]
          have failed : (ArmFull.assert
                (el.toNat ≥b (Register.PSTATE.get checked.regs).EL.toNat)
                "sail-inputs/03-v8_base.sail:10362.105-10362.106" : SailM Unit) checked =
              .error (.Assertion "sail-inputs/03-v8_base.sail:10362.105-10362.106") checked := by
            rw [below]
            rfl
          have compared :
              EStateM.bind (readReg Register.PSTATE : SailM ProcState)
                (fun p => EStateM.pure (el.toNat ≥b p.EL.toNat)) checked =
                .ok (el.toNat ≥b (Register.PSTATE.get checked.regs).EL.toNat) checked := rfl
          simp only [Bool.not_false, ite_true] at actual
          simp only [compared, failed] at actual
          cases actual
      · simp only [Bool.not_true, Bool.false_eq_true, ite_false, ArmFull.assert,
          PreSail.assert] at actual
        cases actual

private theorem seg2_target_nonzero {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int} {u stopped : State} {err : exception}
    (actual : seg2 el rec ret off false false u = .error (.User err) stopped) :
    el ≠ EL0 := by
  rw [seg2_vo] at actual
  obtain ⟨vo, cut, _, actual⟩ := bind_user actual (voBlock_noUser el off u)
  rw [seg3_spsr] at actual
  obtain ⟨spsr, saved, _, actual⟩ := bind_user actual (spsrBlock_noUser el rec cut)
  simp only [bind, EStateM.bind, pure, EStateM.pure, HaveNV2Ext, isFeatureImplemented_run] at actual
  obtain ⟨record, actual⟩ : ∃ record : ExceptionRecord,
      seg4 el record ret off false false vo spsr saved = .error (.User err) stopped := ⟨_, actual⟩
  rw [seg4_split] at actual
  obtain ⟨_, beforeHeader, _, actual⟩ := bind_user actual (seg4pre_noUser el record ret vo saved)
  rw [seg5_split] at actual
  obtain ⟨_, header, taken, _⟩ := bind_user actual
    (head5_noUser el record ret off vo spsr beforeHeader)
  obtain ⟨_, nonzero, _, _, _⟩ := head5_vals el record ret off false vo spsr beforeHeader header
      taken
  exact nonzero

/-- An observed ordinary AArch64 exception ends above EL0. The observation
establishes the model checks for the entry target along its actual path. -/
theorem takeException_takenAbove_of_observed {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int} {s stopped : State} {err : exception}
    (a64 : s.regs.PSTATE.nRW = 0#1) (running : haltedB s.regs = false)
    (quiet : CatchQuiet s)
    (noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0)
    (actual : AArch64_TakeException el rec ret off s = .error (.User err) stopped) :
    err = .Error_ExceptionTaken () ∧ stopped.regs.PSTATE.EL ≠ EL0 := by
  obtain ⟨present, checked, width, regs, notBelow⟩ := taken_entry_checks actual
  have tail := takeException_tail_of_checks el rec ret off s checked stopped
    present width regs notBelow running a64 noTx err actual
  obtain ⟨beforeSVE, fromSVE, normalized, regs, sve, body, result⟩ :=
    takeException_segment_of_tail el rec ret off s stopped a64 quiet err tail
  have frame := mz_osec el beforeSVE
  rw [sve] at frame
  have catchQuiet : (osec fromSVE).extractLsb' 0 32 = 0#32 := by
    change osec fromSVE = osec beforeSVE at frame
    rw [frame]
    simpa only [osec, regs, CatchQuiet] using quiet
  obtain ⟨_, _, _, _, _, _, _, _, level, _, _⟩ :=
    seg2_trace el rec ret off fromSVE normalized err catchQuiet body
  have regsResult : stopped.regs = normalized.regs := congrArg Prod.fst result
  refine ⟨takeException_onlyTaken_of_segment quiet ⟨beforeSVE, fromSVE, regs, sve, body⟩, ?_⟩
  rw [regsResult, level]
  exact seg2_target_nonzero body

theorem takeException_elevated_of_observed {el : BitVec 2} {rec : ExceptionRecord}
    {ret : BitVec 64} {off : Int} {s stopped : State} {err : exception}
    (a64 : s.regs.PSTATE.nRW = 0#1) (running : haltedB s.regs = false)
    (quiet : CatchQuiet s)
    (noTx : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0)
    (actual : AArch64_TakeException el rec ret off s = .error (.User err) stopped) :
    stopped.regs.PSTATE.EL ≠ EL0 := by
  exact (takeException_takenAbove_of_observed a64 running quiet noTx actual).2


end IsaWitness.Std.Exception.Iesb
end
