/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3FetchExcReadyV
public import IsaWitness.Std.Cycle.Proof.S3EntryProjV
import all IsaWitness.Std.Cycle.OutcomeDefs

/-!
# Fetch-exception cycles end with the start projection (pipeline A40, modsys)

`fetchAlign_projRegsEnd` / `fetchFault_projRegsEnd`: the entry state projects to `projRegs s`, and so does the end
state of the cycle (`SyncEnd`), by `Release.projRegs_of_syncEnd` with the readiness from `…ElrR`. New file.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception IsaWitness.Std.Translate

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem el_ne0_of_outcomeFrom {extra : Footprint} {cls : ExceptionClass} {s t : State}
    (h : ExceptionOutcomeFrom extra cls s t) : t.regs.PSTATE.EL ≠ 0#2 := by
  obtain ⟨el, -, -, -, hel, -, ht, -⟩ := h
  rw [ht]; rcases hel with rfl | rfl | rfl <;> decide

/-- **PC-alignment fetch cycle**: entry and end both project to the start. -/
theorem fetchAlign_projRegsEnd (s : State) (hready : UserReadyCycle s)
    (hUnaligned : s.regs._PC.toNat % 4 ≠ 0) (hsync : UserView.CycleSynchronousEntryConfig s.regs)
    (hsec : NonSecureCycle s.regs) (hIT : Register.ShouldAdvanceIT.get s.regs = false) :
    ∃ (tE : State), (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) s =
        .error (.User (.Error_ExceptionTaken ())) tE ∧
      ExceptionOutcomeFrom fetchEntryFp .alignment s tE ∧ projRegs tE = projRegs s ∧
      ∃ t, SyncEnd tE t ∧ EdscrOk t ∧ projRegs t = projRegs s := by
  obtain ⟨tE, hrun, hout, helr, ⟨t, hend, hok⟩, ready, hv⟩ :=
    fetchAlign_entryElrR s hready hUnaligned hsync hsec hIT
  have hE := Release.projRegs_of_retryEntry hready.el0 hready.aarch64 hout fetchEntryFp_inert hv helr
  exact ⟨tE, hrun, hout, hE, t, hend, hok,
    (Release.projRegs_of_syncEnd hend ready (el_ne0_of_outcomeFrom hout)).trans hE⟩

/-- **Fetch-abort cycle**: entry and end both project to the start. -/
theorem fetchFault_projRegsEnd (s : State) (hready : UserReadyCycle s) (scope : FetchScope s) (c : Translate.Cfg)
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
      ∃ t, SyncEnd tE t ∧ EdscrOk t ∧ projRegs t = projRegs s := by
  obtain ⟨tE, hrun, hout, helr, ⟨t, hend, hok⟩, ready, hv⟩ :=
    fetchFault_entryElrR s hready scope c hcfg allFaults noUpd hsync hsec hIT
  have hE := Release.projRegs_of_retryEntry hready.el0 hready.aarch64 hout fetchEntryFp_inert hv helr
  exact ⟨tE, hrun, hout, hE, t, hend, hok,
    (Release.projRegs_of_syncEnd hend ready (el_ne0_of_outcomeFrom hout)).trans hE⟩

end

end IsaWitness.Std.Cycle.Proof
