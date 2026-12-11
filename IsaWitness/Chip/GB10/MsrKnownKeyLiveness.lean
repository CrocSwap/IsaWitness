/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.SystemTrapClasses
public import IsaWitness.Std.Arch.Memory.Internal.UserSysFootprintEL0
public import IsaWitness.Std.UserView.Decode.Forms.Internal.BtiNoSError
public import IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Forms.System.Registers
import all IsaWitness.Std.Arch.Memory.Internal.UserSysFootprintEL0
import all IsaWitness.Std.UserView.Decode.Outcome.Internal.Outcome
import all IsaWitness.Std.UserView.Cycle.Internal.CycleSError

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Exception IsaWitness.Std.Regime
open IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.SysTable IsaWitness.Std.SimdAccess IsaWitness.Std.Forms.System

namespace IsaWitness.Chip.GB10
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1100000

private theorem fpGate_trapRoute (r : Regs) (el : BitVec 2) (ec : Int)
    (route : (fpGateAt r).2 = .trap el ec) :
    (el = EL1 ∨ el = EL2 ∨ el = EL3) ∧ (el = EL2 → el2At r = true) ∧ (ec = 0 ∨ ec = 7) := by
  unfold fpGateAt at route
  split at route
  · split at route
    · rename_i guard
      simp only [FpGate.trap.injEq] at route
      obtain ⟨rfl, rfl⟩ := route
      simp only [Bool.and_eq_true] at guard
      exact ⟨Or.inr (Or.inl rfl), fun _ => guard.1, Or.inl rfl⟩
    · simp only [FpGate.trap.injEq] at route
      obtain ⟨rfl, rfl⟩ := route
      exact ⟨Or.inl rfl, fun h => False.elim ((by decide : EL1 ≠ EL2) h), Or.inr rfl⟩
  · split at route
    · rename_i guard
      simp only [FpGate.trap.injEq] at route
      obtain ⟨rfl, rfl⟩ := route
      simp only [fpTrap2a, Bool.and_eq_true] at guard
      exact ⟨Or.inr (Or.inl rfl), fun _ => guard.1.1, Or.inr rfl⟩
    · split at route
      · rename_i guard
        simp only [FpGate.trap.injEq] at route
        obtain ⟨rfl, rfl⟩ := route
        simp only [fpTrap2b, Bool.and_eq_true] at guard
        exact ⟨Or.inr (Or.inl rfl), fun _ => guard.1.1, Or.inr rfl⟩
      · split at route
        · rename_i guard
          simp only [FpGate.trap.injEq] at route
          obtain ⟨rfl, rfl⟩ := route
          simp only [fpTrap2c, Bool.and_eq_true] at guard
          exact ⟨Or.inr (Or.inl rfl), fun _ => guard.1.1, Or.inr rfl⟩
        · split at route
          · split at route
            · cases route
            · simp only [FpGate.trap.injEq] at route
              obtain ⟨rfl, rfl⟩ := route
              exact ⟨Or.inr (Or.inr rfl), fun h => False.elim ((by decide : EL3 ≠ EL2) h), Or.inr rfl⟩
          · cases route

private theorem el2Enabled_at_user (s : State) (user : Debug.UserCtx s) :
    (el2Enabled s).1 = el2At s.regs :=
  (EStateM.Result.ok.inj ((el2Enabled_run s).symm.trans
    (el2Query_run s user.noAArch32Above user.aa64el0))).1

private theorem selectedTrap_taken (sites : List Nat) (el : BitVec 2) (ec : Int) (s : State)
    (user : Debug.UserCtx s) (halt : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs)
    (level : el = EL1 ∨ el = EL2 ∨ el = EL3) (enable : el = EL2 → el2At s.regs = true)
    (known : ec = 0 ∨ ec = 7 ∨ ec = 24) :
    ∃ final, (trapProg sites el ec).run s = .error (.User (.Error_ExceptionTaken ())) final := by
  let t := skipState sites s
  have same : t.regs = s.regs := skipState_regs _ _
  have afterUser := userCtx_congr user same
  have enabled (is2 : el = EL2) : (el2Enabled t).1 = true := by
    rw [el2Enabled_at_user t afterUser, same]
    exact enable is2
  rw [trapProg_run]
  exact gb10_systemTrapClasses_taken el ec t afterUser (same.symm ▸ halt)
    (by unfold CatchQuiet at *; rwa [same]) (same.symm ▸ latch) (same.symm ▸ matched) level enabled known

private abbrev RegisterWriteOutcome (r : EStateM.Result (Sail.Error exception) State Unit) : Prop :=
  ∃ after, r = .ok () after ∨
    r = .error (.User (.Error_Undefined ())) after ∨
    r = .error (.User (.Error_ExceptionTaken ())) after

private theorem fpResolved_outcome (sites : List Nat) (s success : State)
    (user : Debug.UserCtx s) (halt : haltedAt s.regs = false) (quiet : CatchQuiet s)
    (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterWriteOutcome (fpResolved (fpGateAt s.regs).2 sites s success) := by
  cases h : (fpGateAt s.regs).2 with
  | pass => exact ⟨success, Or.inl rfl⟩
  | undefined =>
    exact ⟨skipState sites s, Or.inr (Or.inl (by simp only [fpResolved, Prog.run_skip, Prog.run_raise]))⟩
  | trap el ec =>
    obtain ⟨level, enable, kind⟩ := fpGate_trapRoute s.regs el ec h
    obtain ⟨final, took⟩ := selectedTrap_taken sites el ec s user halt quiet latch matched level enable
      (kind.imp id Or.inl)
    exact ⟨final, Or.inr (Or.inr took)⟩

private theorem selectedWrite_outcome (reg : UserSysReg) (rt : BitVec 5) (s : State)
    (writable : reg.writable = true) (user : Debug.UserCtx s) (halt : haltedAt s.regs = false)
    (quiet : CatchQuiet s) (latch : ThisInstrA64 s.regs) (matched : MatchesChipFull gb10 s.regs) :
    RegisterWriteOutcome (reg.access rt false s) := by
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
    · exact ⟨_, Or.inl rfl⟩
    · have enabled2 : el2At s.regs = true := by
        unfold fgtAt at trap
        simp only [Bool.and_eq_true] at trap
        exact trap.1.1.1.1
      obtain ⟨final, took⟩ := selectedTrap_taken (fgtWriteSites s.regs) EL2 24 s user halt quiet latch matched
        (Or.inr (Or.inl rfl)) (fun _ => enabled2) (Or.inr (Or.inr rfl))
      exact ⟨final, Or.inr (Or.inr took)⟩
  · cases writable
  · rw [Mem.UserSysFootprintEL0.rowOf_run .nzcv false nzcvWrite rfl]
    have good : nzcvWrite.pre s.regs = true := enabled
    rw [nzcvWrite_sound rt s good, Mem.UserSysFootprintEL0.writeExact nzcvWrite rfl rt s good]
    exact ⟨_, Or.inl rfl⟩
  · rw [Mem.UserSysFootprintEL0.rowOf_run .fpcr false fpcrWriteRow rfl, fpcrWrite_cases rt s enabled]
    exact fpResolved_outcome _ _ _ user halt quiet latch matched
  · rw [Mem.UserSysFootprintEL0.rowOf_run .fpsr false fpsrWriteRow rfl, fpsrWrite_cases rt s enabled]
    exact fpResolved_outcome _ _ _ user halt quiet latch matched
  · cases writable

/-- Exact model-error and SError outcomes for the four existing writable EL0 register keys. -/
theorem gb10_msrKnownKey_decodeOutcomes {real : Type} [SailReal real] (x : Msr.Fields) (s : State)
    (reg : UserSysReg) (selected : Msr.selector x = reg.key) (writable : reg.writable = true)
    (ready : UserReady Msr.form s) (off : Debug.Off s) (encoding : ThisInstrA64 s.regs)
    (matched : MatchesChipFull gb10 s.regs) :
    let action := (__DecodeExecute (real := real) .__A64 (Msr.encode x) : SailM Unit)
    NoME action s ∧ (BttNotReset s.regs → AvoidsSErrorAt action s) := by
  let after : State := {s with regs := Register.SEE.set Msr.form.seeIndex s.regs}
  have user : Debug.UserCtx after := by
    obtain ⟨el0, a64, no32, security, aa64, pmu⟩ := Debug.UserCtx.of_ready ready
    exact ⟨el0, a64, no32, security, aa64, pmu⟩
  have dispatch : (__DecodeA64 (real := real) s.regs._PC.toNat (Msr.encode x) : SailM Unit) s =
      EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => reg.access x.rt false) after := by
    rw [Msr.decode_eq real x _ s ready]
    have keyed := Msr.keyed_access reg x selected
    exact congrArg (fun k : SailM Unit => EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => k) after) keyed
  obtain ⟨final, normal | undefined | taken⟩ :=
    selectedWrite_outcome reg x.rt after writable user (show haltedAt s.regs = false from haltedAt_of_off off)
      (catchQuiet_of_off s s off (same_refl' s))
      (thisInstrA64_iff.2 ((thisInstrA64_iff (r := s.regs)).1 encoding)) matched
  all_goals
    have checked : NoME (reg.access x.rt false) after ∧ NoSee (reg.access x.rt false after) ∧
        AvoidsSErrorAt (reg.access x.rt false) after := by
      first
      | exact ⟨noME_of_ok normal, by rw [normal]; trivial, avoidsSErrorOfOk normal⟩
      | refine ⟨noME_iff.2 ?_, ?_, ?_⟩
        · intro e t failed
          first | rw [undefined] at failed | rw [taken] at failed
          cases failed
          exact ⟨_, rfl⟩
        · first | rw [undefined]; rfl | rw [taken]; rfl
        · intro iesb t failed
          first | rw [undefined] at failed | rw [taken] at failed
          cases failed
    have bti := (takenBtiEdge_iff after).1 (gb10_takenBtiEdge_of_matches [] s ready off encoding matched)
    refine ⟨noME_a64_bti_at (body := fun _ => reg.access x.rt false) (sites := [])
      x s ready off dispatch ⟨checked.1, checked.2.1⟩ bti, ?_⟩
    intro btt
    exact noSError_a64_bti_at (body := fun _ => reg.access x.rt false) (sites := [])
      x s ready off btt dispatch (fun _ => ⟨checked.2.2, checked.2.1⟩)

end IsaWitness.Chip.GB10
end
