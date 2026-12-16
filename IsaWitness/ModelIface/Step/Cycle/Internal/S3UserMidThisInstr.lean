/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.S3UserMid
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public section
noncomputable section

/-! `userMid` leaves `__ThisInstr` = the fetched opcode (sve-byte, card v2 BTI sites:
`EndOfInstructionPost.btypeUpdate` reads it). `__SetThisInstrDetails` writes it, and
`SPEPreExecution` does not touch it (`spePre_thisInstr`, a source projection frame), so on
success the final state carries `opcode`. Additive beside `S3UserMid` (whose helpers are private):
the PMU step comes from `Off.Pmu.Facts.pmu_quiet`, `__DefaultCond` is re-run here. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

namespace IsaWitness.ModelIface.Step.S3ExecChain.ThisInstr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Kit.Closure.WKeep (W)
open IsaWitness.Std.Kit.Core.ObservationFrame

/-- The fetched-word register. -/
@[expose] def thisInstrOf (s : State) : BitVec 32 := Register.__ThisInstr.get s.regs

section frame
variable [IsaWitness.ModelIface.Step.StepFacts]
set_option maxHeartbeats 4000000 in
source_projection_frame spePre_thisInstr :
  fun (_ : Unit) => SPEPreExecution () using thisInstrOf
end frame

variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hSF : IsaWitness.ModelIface.Step.StepFacts]
  [hPmu : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Off.Pmu.Facts]

private theorem defaultCond_run (s : State) (enc : __InstrEnc) :
    ∃ c t, __DefaultCond enc s = .ok c t := by
  let t := bumpState 7631 s
  have init : (do let l ← occLabel 7631; undefined_bitvector_at l 4 : SailM (BitVec 4)) s =
      .ok (oracleChoiceSource.chooseAt (.bitvector 4) (nextLabel 7631 s) t.choiceState) t := rfl
  have read : (readReg Register.PSTATE : SailM ProcState) t = .ok t.regs.PSTATE t := rfl
  have body : IsaWitness.Std.Translate.Proof.Runs (__DefaultCond enc) s (fun _ u => u = t) := by
    unfold __DefaultCond
    refine IsaWitness.Std.Translate.Proof.Runs.bind ⟨_, t, init, ?_⟩
    refine IsaWitness.Std.Translate.Proof.Runs.bind ?_
    apply IsaWitness.Std.Translate.Proof.Runs.ite
    · intro _; exact IsaWitness.Std.Translate.Proof.Runs.pure
        (IsaWitness.Std.Translate.Proof.Runs.pure rfl)
    · intro _
      refine IsaWitness.Std.Translate.Proof.Runs.bind ⟨t.regs.PSTATE, t, read, ?_⟩
      refine IsaWitness.Std.Translate.Proof.Runs.pure ?_
      apply IsaWitness.Std.Translate.Proof.Runs.ite
      · intro _; exact IsaWitness.Std.Translate.Proof.Runs.pure rfl
      · intro _; exact IsaWitness.Std.Translate.Proof.Runs.bind ⟨t.regs.PSTATE, t, read,
          IsaWitness.Std.Translate.Proof.Runs.pure rfl⟩
  obtain ⟨c, u, result, -⟩ := body
  exact ⟨c, u, result⟩

/-- After a successful `userMid enc opcode`, `__ThisInstr` holds `opcode`. -/
theorem userMid_thisInstr (sF : State) (enc : __InstrEnc) (opcode : BitVec 32)
    (hCF : CycleExecReady sF) {sX : State} (h : userMid enc opcode sF = .ok () sX) :
    Register.__ThisInstr.get sX.regs = opcode := by
  have emulator : __CheckForEmulatorTermination enc opcode sF = .ok () sF := by
    have off : (readReg Register.__emulator_termination_opcode : SailM (Option (BitVec 32))) sF =
        .ok none sF := by
      change EStateM.Result.ok (Register.__emulator_termination_opcode.get sF.regs) sF = _
      rw [show Register.__emulator_termination_opcode.get sF.regs = none from
        hCF.1.cycle.emulatorOff]
    simp only [__CheckForEmulatorTermination, bind, EStateM.bind, off, pure, EStateM.pure]
  obtain ⟨a, hpmu, -⟩ := hPmu.pmu_quiet sF hCF.1.off hCF.1.user PMU_EVENT_INST_SPEC
  let a1 : State := W Register.__ExclusiveMonitorSet false (W Register.__BranchTaken false a)
  obtain ⟨cond, b, hcond⟩ := defaultCond_run a1 enc
  let b1 : State := W Register.__currentCond cond
    (W Register.__ThisInstr opcode (W Register.__ThisInstrEnc enc b))
  have hrun : userMid enc opcode sF = SPEPreExecution () b1 := by
    unfold userMid
    simp only [bind, EStateM.bind, emulator, hpmu]
    change (((__DefaultCond enc) >>= fun c =>
      __SetThisInstrDetails enc opcode c >>= fun _ => SPEPreExecution ()) a1) = _
    simp only [bind, EStateM.bind, hcond]
    have details : __SetThisInstrDetails enc opcode cond b = .ok () b1 := rfl
    rw [details]
  rw [hrun] at h
  have e := success_projection thisInstrOf _ (spePre_thisInstr ()) b1 sX () h
  change thisInstrOf sX = opcode
  rw [e]
  rfl

end IsaWitness.ModelIface.Step.S3ExecChain.ThisInstr
