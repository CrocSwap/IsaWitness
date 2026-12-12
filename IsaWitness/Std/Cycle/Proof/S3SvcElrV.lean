/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3FetchExcElrV
public import IsaWitness.Std.Cycle.Proof.S3ExcCalls
import all IsaWitness.Std.Cycle.Proof.S3ExcCalls

/-!
# SVC entry with ELR and low Z lanes (pipeline A40, modsys)

`callSupervisor_call_takenElrV`: `callSupervisor_call_takenElr` plus the low 128 bits of every Z register kept.
The low lanes come from `takeException_vlow_iesb` at the actual entry call that `taken_of_handoff` exposes, at
the state `before` (`Drive.Same s before`). New file; nothing changed.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.UserView.Decode IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

theorem callSupervisor_call_takenElrV (imm : BitVec 16) (s : State)
    (hExec : CycleExecReady s) (hSync : CycleSynchronousEntryConfig s.regs) (hA64 : ThisInstrA64 s.regs) :
    ∃ (t before : State),
      AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) t ∧
      CycleEpilogueReady t ∧ Drive.Same s before ∧ ExceptionOutcome .svc before t ∧
      t.regs.bank_BitVec_64 (elrOf t.regs.PSTATE.EL) = s.regs._PC + 4 ∧
      ∀ i : Fin 32, (t.regs._Z[i]).extractLsb' 0 128 = (s.regs._Z[i]).extractLsb' 0 128 := by
  obtain ⟨_, before, ⟨rec, hKind, hNoPa, rfl⟩, same, hRouted⟩ :=
    svc_handoff_with_record imm s hExec.1.user hA64 hExec.2 hExec.1.off.mdscr.1
  let el := undefTarget (el2Enabled s).1 ((Register.HCR_EL2.get s.regs).getLsbD 27)
  have hLevels : el = 1#2 ∨ el = 2#2 := undefTarget_levels _ _
  have hEl2 : el = 2#2 → (el2Enabled s).1 = true := undefTarget_el2 _ _
  have hEnc : s.regs.__ThisInstrEnc ≠ .__T16 := by unfold ThisInstrA64 at hA64; rw [hA64]; intro h; cases h
  have hKindL : EntryLivenessKind rec.exceptype := by
    rw [hKind]; exact (entryLivenessKind_iff _).2 (by simp)
  have hCls : ExceptionClass.ofException rec.exceptype = .svc := by rw [hKind]; rfl
  obtain ⟨t, hTaken, hEp, hR, hOut⟩ :=
    taken_of_handoff s before el rec (s.regs._PC + 4) 0 hExec hSync hEnc same hLevels hEl2
      hKindL hNoPa (by rw [hCls]; rfl)
  rw [hCls] at hOut
  have hCtx : Iesb.EntryCtx el before :=
    exceptionEntry_ctx_of_halted s before same hExec.1.user (haltedAt_of_off hExec.1.off)
      hSync.1.2.2.2.2.1 hSync.2.1 el hLevels hEl2
  have hQuiet : CatchQuiet before := catchQuiet_of_off s before hExec.1.off same
  obtain ⟨q, d, _, helr, _, hps, _⟩ := hR
  have hEL : t.regs.PSTATE.EL = el := by
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  exact ⟨t, before, hRouted.trans hTaken, hEp, same, hOut, by rw [hEL]; exact helr,
    vlow_of_entry hCtx hQuiet hTaken (fun i => by rw [same.1])⟩

end

end IsaWitness.Std.Cycle.Proof
