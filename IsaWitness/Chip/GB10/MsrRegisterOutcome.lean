/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SimdSingleOutcome
public import IsaWitness.Std.UserView.Decode.Forms.Internal.SystemWritePhase
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.FpDecoderReady
public import IsaWitness.Chip.GB10.MsrKnownKeyLiveness
public import IsaWitness.Chip.GB10.MsrRegisterDecode
public import IsaWitness.Chip.GB10.IndexedMemoryBodyOutcome
import all IsaWitness.Chip.GB10.MsrKnownKeyLiveness
import all IsaWitness.Chip.GB10.MsrRegisterDecode
import all IsaWitness.Chip.GB10.IndexedMemoryBodyOutcome
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Arch.Memory.Internal.UserSysFootprintEL0
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.NzcvCycleReady
import all IsaWitness.Std.Arch.SysTableFp
import all IsaWitness.Std.Arch.SysTableFpModel
import all IsaWitness.Std.Arch.SysTableRows
import all IsaWitness.Std.Arch.SysTableFgt
public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode IsaWitness.Std.SimdAccess
open IsaWitness.Std.LdstKit IsaWitness.Std.Mem IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Forms.SimdFpUnsigned (transferSize)
open IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 14000

open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Std.SysTable IsaWitness.Std.Forms.System
open IsaWitness.Std.Forms.AddSubShift (rd64)
private theorem systemTrapClasses_ready (target : BitVec 2) (ec : Int) (s : State)
    (phase : CycleExecReady s)
    (encoding : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (level : target = EL1 ∨ target = EL2 ∨ target = EL3)
    (el2 : target = EL2 → (el2Enabled s).1 = true)
    (supported : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    ∃ final, AArch64_SystemAccessTrap target ec s = .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final := by
  have user := ((cycleExecReady_iff _).1 phase).1.user
  have nonzero : target ≠ EL0 := by rcases level with h | h | h <;> rw [h] <;> decide
  have has2 := (gb10_core_l1_features matched).2.2.1
  have has3 := (gb10_core_l1_features matched).2.2.2.1
  have available : haveEL s.regs target = true := by
    rcases level with h | h | h <;> rw [h] <;> simp [haveEL, EL0, EL1, EL2, EL3, has2, has3]
  obtain ⟨_, before, ⟨record, kind, noPa, rfl⟩, same, routed⟩ :=
    systemTrapClasses_handoff target ec s user.el0 nonzero available user.aarch64 user.aa64el0 supported
  have report : EntryLivenessKind record.exceptype := by
    apply (entryLivenessKind_iff _).2
    rcases kind with h | h | h <;> simp [h]
  obtain ⟨final, took, done⟩ := gb10_routedEntry_outcome target record s before same phase encoding matched
    level el2 report noPa
  exact ⟨final, routed.trans took, done⟩

private theorem selectedTrap_ready (sites : List Nat) (el : BitVec 2) (ec : Int) (s : State)
    (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (level : el = EL1 ∨ el = EL2 ∨ el = EL3) (enable : el = EL2 → el2At s.regs = true)
    (known : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    ∃ final, (trapProg sites el ec).run s = .error (.User (.Error_ExceptionTaken ())) final ∧ CycleEpilogueReady final := by
  let t := skipState sites s
  have same : t.regs = s.regs := skipState_regs _ _
  have user := ((cycleExecReady_iff t).1 (Decode.cycleExecReady_sameRegs same phase)).1.user
  rw [trapProg_run]
  exact systemTrapClasses_ready el ec t (Decode.cycleExecReady_sameRegs same phase) (same.symm ▸ latch)
    (same.symm ▸ matched) level (fun h => by rw [el2Enabled_at_user t user, same]; exact enable h) known

private theorem fpResolved_ready (sites : List Nat) (s success : State)
    (phase : CycleExecReady s) (ok : CycleExecReady success)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    MemoryDecodeOutcome CycleExecReady (fpResolved (fpGateAt s.regs).2 sites s success) := by
  cases h : (fpGateAt s.regs).2 with
  | pass => exact .inl (.inl ⟨(), success, rfl, ok⟩)
  | undefined => exact .inr ⟨skipState sites s, by simp only [fpResolved, Prog.run_skip, Prog.run_raise],
      Decode.cycleExecReady_sameRegs (skipState_regs _ _) phase⟩
  | trap el ec =>
    obtain ⟨level, enable, kind⟩ := fpGate_trapRoute s.regs el ec h
    exact .inl (.inr (selectedTrap_ready sites el ec s phase latch matched level enable (kind.imp id Or.inl)))

private theorem selectedWrite_ready (reg : UserSysReg) (rt : BitVec 5) (s : State)
    (writable : reg.writable = true) (phase : CycleExecReady s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    MemoryDecodeOutcome CycleExecReady (reg.access rt false s) := by
  have user := ((cycleExecReady_iff s).1 phase).1.user
  have enabled : writeReady s.regs = true := by
    obtain ⟨el0, a64, ⟨el1, el2, el3⟩, _, aa64, counters⟩ := user
    have countFits : decide (0 ≤ pmuNum s.regs ∧ pmuNum s.regs ≤ 31) = true :=
      decide_eq_true (show PmuCountersWellFormed s.regs from counters)
    simp only [writeReady, accessReady, el0, show ((0#2 : BitVec 2) == EL0) = true from rfl,
      a64, BitVec.reduceBEq, aa64, el1, el2, el3, gb10_no_tme matched,
      Bool.not_false, Bool.and_self, countFits]
  cases reg
  · rw [Mem.UserSysFootprintEL0.rowOf_run .tpidr_el0 false tpidrWriteRow rfl, tpidrWrite_cases rt s enabled]
    cases trap : fgtAt s.regs (tpidrWriteBit s.regs)
    · refine .inl (.inl ⟨(), writeEffect tpidrWriteRow rt s, rfl, ?_⟩)
      exact Decode.cycleExecReady_sameRegs (by rfl) (cycleExecReady_tpidr s (rd64 rt s.regs) phase)
    · have enabled2 : el2At s.regs = true := by
        unfold fgtAt at trap
        simp only [Bool.and_eq_true] at trap
        exact trap.1.1.1.1
      obtain ⟨final, took, done⟩ := selectedTrap_ready (fgtWriteSites s.regs) EL2 24 s phase latch matched
        (Or.inr (Or.inl rfl)) (fun _ => enabled2) (Or.inr (Or.inr rfl))
      exact .inl (.inr ⟨final, took, done⟩)
  · cases writable
  · rw [Mem.UserSysFootprintEL0.rowOf_run .nzcv false nzcvWrite rfl]
    have good : nzcvWrite.pre s.regs = true := enabled
    rw [nzcvWrite_sound rt s good, Mem.UserSysFootprintEL0.writeExact nzcvWrite rfl rt s good]
    refine .inl (.inl ⟨(), _, rfl, ?_⟩)
    exact Decode.cycleExecReady_sameRegs (by rfl) (cycleExecReady_nzcv s (Sail.BitVec.extractLsb (rd64 rt s.regs) 31 28) phase)
  · rw [Mem.UserSysFootprintEL0.rowOf_run .fpcr false fpcrWriteRow rfl, fpcrWrite_cases rt s enabled]
    exact fpResolved_ready _ _ _ phase
      (Decode.cycleExecReady_sameRegs (by rfl) (cycleExecReady_fpcr s (fpcrWriteValue s.regs.FPCR (rd64 rt s.regs)) phase)) latch matched
  · rw [Mem.UserSysFootprintEL0.rowOf_run .fpsr false fpsrWriteRow rfl, fpsrWrite_cases rt s enabled]
    exact fpResolved_ready _ _ _ phase
      (Decode.cycleExecReady_sameRegs (by rfl) (cycleExecReady_fpsr s phase (rd64 rt s.regs))) latch matched
  · cases writable

theorem gb10_msrKnownKey_selected {real : Type} [SailReal real] (x : Msr.Fields) (s : State)
    (reg : UserSysReg) (selected : Msr.selector x = reg.key) (writable : reg.writable = true)
    (ready : UserReady Msr.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Msr.encode x) : SailM Unit)
    AvoidsSErrorAt action s ∧ CycleOutcomeReady CycleExecReady CycleEpilogueReady (action s) := by
  let after : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Msr.encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => reg.access x.rt false) after := by
    rw [Msr.decode_eq real x _ s ready]
    have keyed := Msr.keyed_access reg x selected
    exact congrArg (fun k : SailM Unit => EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => k) after) keyed
  apply simdReleaseBti_outcome_at (body := fun _ => reg.access x.rt false) (sites := []) x s ready phase encoding matched dispatch
  exact (selectedWrite_ready reg x.rt after writable (cycleExecReady_see s Msr.form.seeIndex phase)
    (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)) matched).checked

theorem gb10_msrReset_selected {real : Type} [SailReal real] (x : Msr.Fields) (s : State)
    (selector : x.o0 = 1#1 ∧ x.crn = 12#4 ∧ x.crm = 0#4 ∧ x.op2 = 2#3 ∧
      (x.op1 = 0#3 ∨ x.op1 = 4#3 ∨ x.op1 = 6#3))
    (ready : UserReady Msr.form s) (phase : CycleExecReady s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Msr.encode x) : SailM Unit)
    AvoidsSErrorAt action s ∧ CycleOutcomeReady CycleExecReady CycleEpilogueReady (action s) := by
  let after : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64, pmu⟩
  obtain ⟨op0, crn, crm, op2, op1⟩ := selector
  have selected : (x.op1.toNat : Int) = 0 ∨ (x.op1.toNat : Int) = 4 ∨ (x.op1.toNat : Int) = 6 := by
    rcases op1 with h | h | h <;> rw [h] <;> decide
  have ran : Msr.execute x after = .error (.User (.Error_Undefined ()))
      (skipState ([2897] ++ SysTable.pmuMaskSites after.regs ++ [2898, 2899]) after) := by
    simp only [Msr.execute, execute_aarch64_instrs_system_register_system, op0, crn, crm, op2,
      Bool.false_eq_true, ↓reduceIte]
    exact sysRegWrite_resetSelectors_el0 (x.op1.toNat : Int) x.rt after user selected
  let body := fun y : Msr.Fields => (do Msr.access y; Msr.execute y : SailM Unit)
  apply simdReleaseBti_outcome_at (body := body) (sites := []) x s ready phase encoding matched (Msr.decode_eq real x _ s ready)
  apply decoderOutcome_of_eq (Regime.bind_okS (gb10_msr_access_run x after matched))
  exact cycleDecodeOutcome_of_undefined ran (Decode.cycleExecReady_sameRegs (skipState_regs _ _) (cycleExecReady_see s Msr.form.seeIndex phase))

end IsaWitness.Chip.GB10
end
