/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Arch.Export.SveV1.MFar
public import IsaWitness.ModelIface.Step.Export.SveV1.M

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.SveV1
open UserView Exception Regime IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.ModelIface.Arch.Export.SveV1.MFar
set_option autoImplicit false

variable [IsaWitness.ModelIface.ModelFacts.ForArch]
  [IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
  [IsaWitness.ModelIface.Step.StepFacts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.FetchCongr.Open]
  [da : IsaWitness.ModelIface.Step.S3DataAbort.Facts]
  [IsaWitness.ModelIface.Arch.ArchFacts.Fetch.Internal.Receipt.Transport.Facts]
  {va : BitVec 64} {fault : FaultRecord} {u s z final : State}

/-- Invert the actual abort, including the log hook, to identify the failing address.
The pre-abort state may have accumulated successful byte attempts. -/
theorem abortFar (ready : CycleExecReady u) (mt : MatchesChipFull gb10 u.regs)
    (regs : s.regs = u.regs) (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false)
    (bad : AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) z) :
    z.regs.bank_BitVec_64 (Exception.farOf z.regs.PSTATE.EL) = va ∧
    ∃ (before : State) (rec : ExceptionRecord), before.regs = u.regs ∧
      rec.exceptype = .Exception_DataAbort ∧ rec.vaddress = va ∧
      AArch64_TakeException z.regs.PSTATE.EL rec u.regs._PC 0 before =
        .error (.User (.Error_ExceptionTaken ())) z ∧
      Iesb.Receipt Iesb.entrySub z.regs.PSTATE.EL rec u.regs._PC 0 before z := by
  have phase := da.cycleExecReady_sameRegs regs ready
  rw [← regs] at mt
  obtain ⟨i, m, _⟩ := mt
  have nv := m.2.2 .FEAT_NV2 false (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  have pf := m.2.2 .FEAT_PFAR false (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  have tm := m.2.2 .FEAT_TME false (by
    change (core i).implemented _ = _
    unfold core
    split <;> rfl)
  obtain ⟨_, hook, ⟨rec, kind, _, addr, rfl⟩, same, run⟩ :=
    dataAbort_handoff_with_far va fault s phase.1.user shape data nv pf
  let before : State := {hook with events := hook.events.push (.takeException (some fault))}
  have log : take_exception (some fault) hook = .ok () before := rfl
  rw [run] at bad
  simp only [bind, EStateM.bind, log] at bad
  have hr : before.regs = s.regs := same.1
  obtain ⟨far, take, receipt⟩ := farAtEntry phase tm hr kind bad
  rw [← regs]
  exact ⟨far.trans addr, before, rec, hr, kind, addr, take, receipt⟩

theorem abortEndFar (ready : CycleExecReady u) (mt : MatchesChipFull gb10 u.regs)
    (regs : s.regs = u.regs) (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false)
    (bad : AArch64_Abort va fault s = .error (.User (.Error_ExceptionTaken ())) z)
    (idle : Register.SPESampleInFlight.get z.regs = false) (done : userEnd z = .ok () final) :
    final.regs.bank_BitVec_64 (Exception.farOf final.regs.PSTATE.EL) = va := by
  obtain ⟨el, bank⟩ := endBank idle done
  rw [bank, el]
  exact (abortFar ready mt regs shape data bad).1

end IsaWitness.Std.SveV1
