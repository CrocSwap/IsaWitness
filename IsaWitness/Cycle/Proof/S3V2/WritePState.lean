/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module

public import IsaWitness.Cycle.Proof.S3V2.Defs
public import IsaWitness.ModelIface.Step.Interface.S3PStateWrite
import IsaWitness.Base.Tools.HostRegime

/-!
# S3 V2 `sys_writePState_runOK2` (D899)

Discharges `S3V2Top.Leaves.sys_writePState_runOK2` from `ModelIface.Step.S3PStateWrite.Facts`
with zero `ArmFull` unfolding (C9).
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace IsaWitness.Cycle.Proof.S3V2.WritePState
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView

private def atomIsElOrNrw : Atom → Bool
  | .pstate .EL _ => true
  | .pstate .nRW _ => true
  | .pstate _ _ => false
  | _ => true

private theorem atom_holds_pstate (a : Atom) (ha : atomIsElOrNrw a = true)
    (r : Regs) (p : ProcState) (hEL : p.EL = r.PSTATE.EL) (hNRW : p.nRW = r.PSTATE.nRW) :
    a.holds { r with PSTATE := p } = a.holds r := by
  cases a with
  | pstate pf v =>
    cases pf with
    | EL => simp [Atom.holds, PField.get, hEL]
    | nRW => simp [Atom.holds, PField.get, hNRW]
    | _ => simp [atomIsElOrNrw] at ha
  | _ => rfl

private theorem execW_of_pstate_data [hPS : IsaWitness.ModelIface.Step.S3PStateWrite.Facts]
    {sX u : State} (f : ProcState → ProcState)
    (hEL : (f u.regs.PSTATE).EL = u.regs.PSTATE.EL)
    (hNRW : (f u.regs.PSTATE).nRW = u.regs.PSTATE.nRW)
    (hW : ExecW sX u) :
    ExecW sX { u with regs := { u.regs with PSTATE := f u.regs.PSTATE } } := by
  obtain ⟨hCER, hEF, hKMC, hIT, hCfg, hTI⟩ := hW
  obtain ⟨⟨hOff, hUser, hCyc, hBtt⟩, hNS⟩ := (cycleExecReady_iff u).1 hCER
  have hOff' := hPS.pstate_data_keeps_debugOff u f hEL hNRW hOff
  have hUser' : Debug.UserCtx { u with regs := { u.regs with PSTATE := f u.regs.PSTATE } } :=
    ⟨hEL.trans hUser.el0, hNRW.trans hUser.aarch64, hUser.noAArch32Above,
      hUser.securityEncoding, hUser.aa64el0, hUser.pmuCounters⟩
  have hCyc' : CycleReady { u with regs := { u.regs with PSTATE := f u.regs.PSTATE } }.regs :=
    ⟨hCyc.1, hCyc.2⟩
  have hCER' : CycleExecReady { u with regs := { u.regs with PSTATE := f u.regs.PSTATE } } :=
    (cycleExecReady_iff _).2 ⟨⟨hOff', hUser', hCyc', hBtt⟩, hNS⟩
  have hKMC' : KernelMaintainedCfg
      { u with regs := { u.regs with PSTATE := f u.regs.PSTATE } }.regs :=
    ⟨fun a ha => by
      rw [atom_holds_pstate a
        (List.all_eq_true.1 (show kernelMaintainedCfgAtoms.all atomIsElOrNrw = true by decide) a ha)
        u.regs (f u.regs.PSTATE) hEL hNRW]
      exact hKMC.1 a ha,
      hKMC.2, hKMC.3.congr rfl rfl rfl rfl rfl rfl, hKMC.4⟩
  have hCfg' : ∀ va,
      Translate.cfgAt { u with regs := { u.regs with PSTATE := f u.regs.PSTATE } } va =
        Translate.cfgAt sX va := fun va =>
    (hPS.pstate_data_keeps_cfgAt u f va hEL hNRW).trans (hCfg va)
  exact ⟨hCER', hEF, hKMC', hIT, hCfg', hTI⟩

private theorem noSME_of_execW {sX s : State} (h : ExecW sX s) :
    featureAt s.regs .FEAT_SME = false := by
  have hf := h.2.1
  unfold ExecFrame CycleSynchronousEntryConfig Exception.EntryLivenessConfig at hf
  exact hf.1.1.2.2.2.1

/-- D899: discharges `S3V2Top.Leaves.sys_writePState_runOK2`. -/
theorem sys_writePState_runOK2_proved [hPS : IsaWitness.ModelIface.Step.S3PStateWrite.Facts] :
    SysGen.S3V2F.sys_writePState_runOK2 := by
  intro W sX u field operand hI hQ
  have hf : field ∈ [.PSTATEField_SSBS, .PSTATEField_DIT, .PSTATEField_TCO,
      .PSTATEField_DAIFSet, .PSTATEField_DAIFClr] := by
    rcases hQ with h | h
    · exact h
    · rw [noSME_of_execW hI.1.1] at h; cases h
  obtain ⟨f, hEL, hNRW, hrun⟩ := hPS.cpsr_allowed_run field operand u hf
  change RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX)
    (ArmFull.Functions.execute_aarch64_instrs_system_register_cpsr field operand u)
  rw [hrun]
  exact execW_of_pstate_data f hEL hNRW hI.1.1

end IsaWitness.Cycle.Proof.S3V2.WritePState
