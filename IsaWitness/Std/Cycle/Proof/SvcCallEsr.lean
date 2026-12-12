/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ExcCalls
public import IsaWitness.Std.Arch.Exception.Ec
public import IsaWitness.Std.Release.Boundary.Defs

/-! # D381/A40 (SvcCycleSyndrome a): the SVC call writes exception class 0x15

From an execution-ready EL0 state with an A64 encoding, `AArch64_CallSupervisor imm` takes the exception at
`el ∈ {1, 2}`. The resulting state is at `el`, and its syndrome register `ESR_el`, which is `Boundary.entryEsr`
there, has exception class `0x15` (`svc_call_esr`). The class is the model's `AArch64_ExceptionClass` for a lower
AArch64 source (`exceptionClassLowerV2`) read inside the entry receipt. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Exception
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false

public section

/-- The class field (bits 26..31) of the written ESR value is `q.ec` modulo 64. -/
theorem esrValue_class (q : EntryQ) (rec : ExceptionRecord) :
    ((esrValue q rec).toNat >>> 26) % 64 = (BitVec.ofInt 6 q.ec).toNat := by
  have h : (esrValue q rec).extractLsb' 26 6 = BitVec.ofInt 6 q.ec := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    unfold esrValue
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hj, decide_true,
      Bool.true_and]
    have h1 : ¬ (26 + j < 25) := by omega
    have h2 : ¬ (26 + j - 25 < 1) := by omega
    have h4 : 26 + j - 25 - 1 = j := by omega
    have h5 : 26 + j < 64 := by omega
    simp only [h1, h2, h4, ↓reduceIte]
    simp [h5] <;> intro h <;> omega
  have := congrArg BitVec.toNat h
  rw [BitVec.extractLsb'_toNat] at this
  simpa using this

private theorem entryPState_EL' (q : EntryQ) (el : BitVec 2) (p : ProcState) : (entryPState q el p).EL = el := by
  unfold entryPState
  cases q.mte <;> cases q.ssbs <;> cases q.bti <;> cases q.uao <;> cases q.panSet <;> cases q.nmi <;> rfl

/-- **SVC writes class 0x15.** -/
theorem svc_call_esr (imm : BitVec 16) (s : State) (hExec : CycleExecReady s)
    (hSync : CycleSynchronousEntryConfig s.regs) (hA64 : ThisInstrA64 s.regs) :
    ∃ (t : State) (el : BitVec 2),
      AArch64_CallSupervisor imm s = .error (.User (.Error_ExceptionTaken ())) t ∧ CycleEpilogueReady t ∧
      (el = 1#2 ∨ el = 2#2) ∧ t.regs.PSTATE.EL = el ∧
      Release.Boundary.entryEsr t = t.regs.bank_BitVec_64 (esrOf el) ∧
      ((Release.Boundary.entryEsr t).toNat >>> 26) % 64 = 0x15 := by
  obtain ⟨t, before, el, rec, herr, hEp, same, hLevels, hKind, hRec, -⟩ :=
    callSupervisor_call_taken imm s hExec hSync hA64
  obtain ⟨q, d, hq, -, -, hps, -, hesr, -⟩ := hRec
  have hEL : t.regs.PSTATE.EL = el := by
    rw [hps]
    exact entryPState_EL' q el before.regs.PSTATE
  have hentry : Release.Boundary.entryEsr t = t.regs.bank_BitVec_64 (esrOf el) := by
    unfold Release.Boundary.entryEsr
    rcases hLevels with rfl | rfl <;> simp [hEL, esrOf]
  have hreports : reports rec = true := by simp [reports, hKind] <;> decide
  have hbr : before.regs = s.regs := same.1
  have user : Debug.UserCtx s := ((cycleExecReady_iff s).1 hExec).1.user
  have hlt : before.regs.PSTATE.EL.toNat < el.toNat := by
    rw [hbr, user.el0]; rcases hLevels with rfl | rfl <;> decide
  have hU : Query (UsingAArch32 ()) before false :=
    usingAArch32_false before (by rw [hbr]; exact user.aarch64) (by rw [hbr]; simp [user.aa64el0])
  have hT : before.regs.«__ThisInstrEnc» ≠ .__T16 := by
    rw [hbr]; exact hA64.not_t16
  have hcl := exceptionClassLowerV2 .Exception_SupervisorCall 0x15 el before rfl hlt hU hT
  have hq11 := hq.2.2.2.2.2.2.2.2.2.2.1 hreports
  have hx : entryExc el rec q.nv2 = rec := by
    have hne : (Exception.Exception_SupervisorCall == Exception.Exception_NV2DataAbort) = false := by decide
    simp [entryExc, hKind, hne]
  rw [hx, hKind] at hq11
  obtain ⟨t1, e1, -⟩ := hq11
  obtain ⟨t2, e2, -⟩ := hcl
  rw [e1] at e2
  have hec : q.ec = ((0x15 : Nat) : Int) := by
    injection e2 with h1
    exact congrArg Prod.fst h1
  refine ⟨t, el, herr, hEp, hLevels, hEL, hentry, ?_⟩
  rw [hentry, hesr hreports]
  rw [esrValue_class, hec]
  decide

end
end IsaWitness.Std.Cycle.Proof
