/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3InterruptElrV
public import IsaWitness.Std.Cycle.Proof.S3InterruptTransport
public import IsaWitness.Std.Release.Premises.EntryReturn
public import IsaWitness.Std.Cycle.Proof.S3FetchExcElrV
import all IsaWitness.Std.Cycle.OutcomeDefs

/-!
# Projected registers at interrupt and fetch entries (pipeline D367/A40, modsys)

Specializes `Release.projRegs_of_interrupt` / `Release.projRegs_of_retryEntry` to the actual entries.
- `takePendingInterrupts_projRegs`: every taken interrupt from a ready cycle start `s` is an `InterruptOutcome`
  from `s`, and its entry state projects to `projRegs s`.
- `fetchAlign_projRegs` / `fetchFault_projRegs`: the fetch-exception entry states project to `projRegs s`.
ELR and low Z lanes come from the `…ElrV` theorems (the same actual entry call). New file; nothing changed.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- **Interrupt entry projection.** -/
theorem takePendingInterrupts_projRegs (s : State) (req : InterruptReq)
    (hExec : CycleExecReady s)
    (hInt : CycleInterruptEntryConfig s.regs)
    (hEdscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)))
    (t : State) (hrun : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    ∃ cls, InterruptOutcome cls s t ∧ projRegs t = projRegs s := by
  obtain ⟨step, -⟩ := (cycleExecReady_iff s).1 hExec
  obtain ⟨helr, hv⟩ := takePendingInterrupts_taken_elrV s req hExec hInt hEdscr t hrun
  rcases takePendingInterrupts_transported s req hExec hInt hEdscr with
    ⟨t', h, -⟩ | ⟨t', el, rec, off, cls, h, -, hcls, hel, hEL, hR, hfar, -⟩
  · rw [hrun] at h; cases h
  · rw [hrun] at h
    cases h
    have hout : InterruptOutcome cls s t :=
      ⟨el, rec, s.regs._PC, off, hel, hcls, hEL, hR, fun hf => by rw [hfar] at hf; cases hf⟩
    exact ⟨cls, hout, Release.projRegs_of_interrupt step.user.el0 step.user.aarch64 hout hv helr⟩

theorem fetchEntryFp_inert : fetchEntryFp.all Release.entryInert = true := by decide

/-- **PC-alignment fetch entry projection.** -/
theorem fetchAlign_projRegs (s : State) (hready : UserReadyCycle s)
    (hUnaligned : s.regs._PC.toNat % 4 ≠ 0) (hsync : UserView.CycleSynchronousEntryConfig s.regs)
    (hsec : NonSecureCycle s.regs) (hIT : Register.ShouldAdvanceIT.get s.regs = false) :
    ∃ (tE : State), (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExceptionOutcomeFrom fetchEntryFp .alignment s tE ∧ projRegs tE = projRegs s ∧
      ∃ t, SyncEnd tE t ∧ EdscrOk t := by
  obtain ⟨tE, hrun, hout, helr, hend, hv⟩ := fetchAlign_entryElrV s hready hUnaligned hsync hsec hIT
  exact ⟨tE, hrun, hout,
    Release.projRegs_of_retryEntry hready.el0 hready.aarch64 hout fetchEntryFp_inert hv helr, hend⟩

/-- **Fetch-abort entry projection.** -/
theorem fetchFault_projRegs (s : State) (hready : UserReadyCycle s) (scope : FetchScope s) (c : Translate.Cfg)
    (hcfg : cfgAt s s.regs._PC = some c)
    (allFaults : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level)
    (noUpd : ∀ alt ∈ (translate c (memOf s) fetchAccess s.regs._PC).alts,
      ∀ k l, alt.outcome = .fault k l → alt.update = none)
    (hsync : CycleSynchronousEntryConfig s.regs)
    (hsec : NonSecureCycle s.regs) (hIT : Register.ShouldAdvanceIT.get s.regs = false) :
    ∃ (tE : State), (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExceptionOutcomeFrom fetchEntryFp .instrAbort s tE ∧ projRegs tE = projRegs s ∧
      ∃ t, SyncEnd tE t ∧ EdscrOk t := by
  obtain ⟨tE, hrun, hout, helr, hend, hv⟩ :=
    fetchFault_entryElrV s hready scope c hcfg allFaults noUpd hsync hsec hIT
  exact ⟨tE, hrun, hout,
    Release.projRegs_of_retryEntry hready.el0 hready.aarch64 hout fetchEntryFp_inert hv helr, hend⟩

end

end IsaWitness.Std.Cycle.Proof
