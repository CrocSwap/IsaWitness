/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Bank
public import IsaWitness.Arch.Interface.Exception.Iesb

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open UserView Exception
set_option autoImplicit false

/-- The suffix of a data-abort trace starting at the exception hook. The translation
fault and access descriptor are irrelevant to reading back the entry registers. -/
def AbortEntry (r : Regs) (z : State) : Prop :=
  ∃ (fault : FaultRecord) (hook before : State) (rec : ExceptionRecord) (el : BitVec 2),
    hook.regs = r ∧ take_exception (some fault) hook = .ok () before ∧
    rec.exceptype = .Exception_DataAbort ∧ (el = EL1 ∨ el = EL2) ∧
    AArch64_TakeException el rec r._PC 0 before = .error (.User (.Error_ExceptionTaken ())) z ∧
    z.regs.PSTATE.EL = el ∧ Iesb.Receipt Iesb.entrySub el rec r._PC 0 before z

variable {r : Regs} {z final : State}

theorem abortSyndrome (trace : AbortEntry r z) :
    let el := z.regs.PSTATE.EL
    (el = EL1 ∨ el = EL2) ∧ z.regs.bank_BitVec_64 (elrOf el) = r._PC ∧
    ∃ (before : State) (rec : ExceptionRecord) (q : EntryQ),
      rec.exceptype = .Exception_DataAbort ∧ before.regs = r ∧
      AArch64_TakeException el rec r._PC 0 before = .error (.User (.Error_ExceptionTaken ())) z ∧
      q.Reads el rec 0 before ∧ z.regs.bank_BitVec_64 (esrOf el) = esrValue q rec := by
  obtain ⟨_, hook, before, rec, el, same, log, kind, levels, actual, target, receipt⟩ := trace
  obtain ⟨q, _, reads, pc, _, _, _, report, _⟩ := receipt
  have regs : before.regs = hook.regs := by cases log; rfl
  have reported : reports rec = true := by simp only [reports, kind]; rfl
  dsimp only
  rw [target]
  exact ⟨levels, pc, before, rec, q, kind, regs.trans same, actual, reads, report reported⟩

theorem abortEndSyndrome [IsaWitness.ModelIface.Step.StepFacts] (trace : AbortEntry r z)
    (idle : Register.SPESampleInFlight.get z.regs = false) (branch : z.regs.__BranchTaken = true)
    (done : userEnd z = .ok () final) :
    let el := final.regs.PSTATE.EL
    (el = EL1 ∨ el = EL2) ∧ final.mem = z.mem ∧
    final.regs.bank_BitVec_64 (elrOf el) = r._PC ∧
    ∃ (before : State) (rec : ExceptionRecord) (q : EntryQ) (d : EntryDraws),
      rec.exceptype = .Exception_DataAbort ∧ before.regs = r ∧
      AArch64_TakeException el rec r._PC 0 before = .error (.User (.Error_ExceptionTaken ())) z ∧
      q.Reads el rec 0 before ∧ final.regs._PC = q.pc ∧
      final.regs.bank_BitVec_64 (esrOf el) = esrValue q rec ∧
      final.regs.bank_BitVec_64 (spsrOf el) = entrySpsr q rec d := by
  obtain ⟨_, hook, before, rec, el, same, log, kind, levels, actual, target, receipt⟩ := trace
  obtain ⟨q, d, reads, addr, status, _, pc, report, _⟩ := receipt
  have regs : before.regs = hook.regs := by cases log; rfl
  have reported : reports rec = true := by simp only [reports, kind]; rfl
  obtain ⟨endPC, endEL, bank⟩ := takenBank idle branch done
  dsimp only
  rw [bank, endEL, target, endPC]
  exact ⟨levels, (endMemory idle done).1, addr, before, rec, q, d, kind,
    regs.trans same, actual, reads, pc, report reported, status⟩

end IsaWitness.Std.SveV1
