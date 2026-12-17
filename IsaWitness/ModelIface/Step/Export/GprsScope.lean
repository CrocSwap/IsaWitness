/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.ModelIface.Step.TwoRun.MemReadPair
public import IsaWitness.ModelIface.Step.Frame.Internal.SeeScope
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Memory.Internal.StoreUnaligned

/-! # `ModelIface.Step.Export.GprsScope`: general-purpose register writes keep the load scope

`gprsReg` writes the whole general-purpose register file (`Regs.gpr`) and nothing else; a GPR
write `writeX64 d v` is such a write (`writeX64_W`). The model functions the EL0 load scope runs
(`AArch64_S1Enabled`, `CurrentSecurityState`, `AArch64_GenerateDebugExceptions`,
`HaltOnBreakpointOrWatchpoint`, `TranslationRegime`, `AlignmentEnforced`) and the step readiness
queries (`EDSCR_read`, `EDECCR_read`, `StatisticalProfilingEnabled`, `BranchRecordAllowed`) read no
GPR (`write_keep`, the pattern of `BookScope`). So a GPR write keeps `InScope` (given the
configuration), the EL2&0 regime, `MemPremises`, `StepReady` and `DataAbortReady`. Also here:
`stepReady_See` / `dataAbortReady_See` (a `SEE` write, from `SeeScope.off_See`) and
`el20_of_cfgAt` (the EL0 regime read off a configuration). Used for the LDP step's frames
(`Release.TwoRun.LdpScope`).
Not a CT0 claim; D2049 witness owed (`o9b_spairY_nonvacuous` at `stK`, after repin): the
rules here are OPEN in `docs/ct/CT0-O9B-LDP-OPEN.md` until that witness is reviewed. -/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.RL IsaWitness.Std.Kit.Closure.WKeep

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

namespace IsaWitness.ModelIface.Step.Export.GprsScope

/-- The general-purpose register file, as a writable register. -/
def gprsReg : RegisterRef Regs Regs where
  get := id
  set := fun replacement original => { original with gpr := replacement.gpr }

write_keep GprsKeep : gprsReg

#prop_gen ArmFull.Functions.AArch64_S1Enabled GprsKeep GprsAuto by
  write_keep_inst_tac GprsKeep GprsAuto
#prop_gen ArmFull.Functions.CurrentSecurityState GprsKeep GprsAuto by
  write_keep_inst_tac GprsKeep GprsAuto
#prop_gen ArmFull.Functions.AArch64_GenerateDebugExceptions GprsKeep GprsAuto by
  write_keep_inst_tac GprsKeep GprsAuto
#prop_gen ArmFull.Functions.HaltOnBreakpointOrWatchpoint GprsKeep GprsAuto by
  write_keep_inst_tac GprsKeep GprsAuto
#prop_gen ArmFull.Functions.TranslationRegime GprsKeep GprsAuto by
  write_keep_inst_tac GprsKeep GprsAuto
#prop_gen ArmFull.Functions.AlignmentEnforced GprsKeep GprsAuto by
  write_keep_inst_tac GprsKeep GprsAuto
#prop_gen ArmFull.Functions.EDSCR_read GprsKeep GprsAuto by
  write_keep_inst_tac GprsKeep GprsAuto
#prop_gen ArmFull.Functions.EDECCR_read GprsKeep GprsAuto by
  write_keep_inst_tac GprsKeep GprsAuto
#prop_gen ArmFull.Functions.StatisticalProfilingEnabled GprsKeep GprsAuto by
  write_keep_inst_tac GprsKeep GprsAuto
#prop_gen ArmFull.Functions.BranchRecordAllowed GprsKeep GprsAuto by
  write_keep_inst_tac GprsKeep GprsAuto

/-- A GPR write is a `gprsReg` write. -/
theorem writeX64_W (d : BitVec 5) (v : BitVec 64) (s : State) :
    ({ s with regs := IsaWitness.Std.Forms.AddSubShift.writeX64 d v s.regs } : State) =
      W gprsReg (IsaWitness.Std.Forms.AddSubShift.writeX64 d v s.regs) s := by
  unfold W IsaWitness.Std.Forms.AddSubShift.writeX64
  split <;> rfl

/-- A GPR write keeps `InScope` when it keeps the configuration. -/
theorem inScope_gprs {s : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Cfg}
    (r : Regs) (hcfg : cfgAt (W gprsReg r s) va = cfgAt s va)
    (hs : InScope s va acc c) : InScope (W gprsReg r s) va acc c := by
  refine {
    cfg := hcfg.trans hs.cfg
    el0 := hs.el0
    nonsecure := hs.nonsecure
    kind := hs.kind
    plain := hs.plain
    s1on := by
      simpa only [IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((GprsKeep.iff _).1 (GprsAuto.ArmFull.Functions.AArch64_S1Enabled _ _))] using hs.s1on
    execEL0 := hs.execEL0
    aarch64 := hs.aarch64
    aa64el0 := hs.aa64el0
    noA32 := hs.noA32
    curSS := by
      simpa only [IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((GprsKeep.iff _).1 (GprsAuto.ArmFull.Functions.CurrentSecurityState _))] using hs.curSS
    noSPE := hs.noSPE
    debugQuiet := by
      rw [IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((GprsKeep.iff _).1 (GprsAuto.ArmFull.Functions.AArch64_GenerateDebugExceptions _)),
        IsaWitness.Std.UserView.CycleAddress.runVal_write
        ((GprsKeep.iff _).1 (GprsAuto.ArmFull.Functions.HaltOnBreakpointOrWatchpoint _))]
      exact hs.debugQuiet
    descMem := hs.descMem }

/-- A GPR write keeps the translation regime. -/
theorem translationRegime_gprs (r : Regs) (s : State) (el : BitVec 2) :
    runVal (TranslationRegime el) (W gprsReg r s) = runVal (TranslationRegime el) s :=
  IsaWitness.Std.UserView.CycleAddress.runVal_write
    ((GprsKeep.iff _).1 (GprsAuto.ArmFull.Functions.TranslationRegime _)) r s

/-- A GPR write keeps `MemPremises`. -/
theorem memPremises_gprs (r : Regs) {s : State} (h : Mem.Store.MemPremises s) :
    Mem.Store.MemPremises (W gprsReg r s) where
  lse2 := h.lse2
  noMTE2 := h.noMTE2
  noAlignCheck := by
    rw [IsaWitness.Std.UserView.CycleAddress.runVal_write
      ((GprsKeep.iff _).1 (GprsAuto.ArmFull.Functions.AlignmentEnforced _))]
    exact h.noAlignCheck

/-- A GPR write keeps `StepReady`. -/
theorem stepReady_gprs (s : State) (r : Regs) (h : StepReady s) :
    StepReady (W gprsReg r s) := by
  obtain ⟨word, edscr, hde, tda, status⟩ := h.off.noHalt.edscr
  refine ⟨⟨h.off.mdscr, ⟨⟨word, ?_, hde, tda, status⟩, ?_, h.off.noHalt.edecr⟩,
      ?_, h.off.speIdle, ?_⟩,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩
  · exact CycleAddress.answers_write ((GprsKeep.iff _).1
      (GprsAuto.ArmFull.Functions.EDSCR_read _)) s r edscr
  · exact CycleAddress.answers_write ((GprsKeep.iff _).1
      (GprsAuto.ArmFull.Functions.EDECCR_read _)) s r h.off.noHalt.edeccr
  · exact CycleAddress.answers_write ((GprsKeep.iff _).1
      (GprsAuto.ArmFull.Functions.StatisticalProfilingEnabled _)) s r h.off.speOff
  · exact CycleAddress.answers_write ((GprsKeep.iff _).1
      (GprsAuto.ArmFull.Functions.BranchRecordAllowed _)) s r h.off.brbeOff

/-- A GPR write keeps `DataAbortReady`. -/
theorem dataAbortReady_gprs (r : Regs) {s : State}
    (h : IsaWitness.ModelIface.Step.TwoRun.DataAbortReady s) :
    IsaWitness.ModelIface.Step.TwoRun.DataAbortReady (W gprsReg r s) where
  phase := ⟨stepReady_gprs s r h.phase.1, h.phase.2⟩
  lcfg := h.lcfg
  noTme := h.noTme
  noNv2 := h.noNv2
  notT16 := h.notT16

/-- A `SEE` write keeps `StepReady`. -/
theorem stepReady_See (s : State) (see : Int) (h : StepReady s) :
    StepReady (W Register.SEE see s) :=
  ⟨SeeScope.off_See see h.off,
    ⟨h.user.el0, h.user.aarch64, h.user.noAArch32Above, h.user.securityEncoding,
      h.user.aa64el0, h.user.pmuCounters⟩,
    ⟨h.cycle.emulatorOff, h.cycle.edesrZero⟩, h.btt⟩

/-- A `SEE` write keeps `DataAbortReady`. -/
theorem dataAbortReady_See (see : Int) {s : State}
    (h : IsaWitness.ModelIface.Step.TwoRun.DataAbortReady s) :
    IsaWitness.ModelIface.Step.TwoRun.DataAbortReady (W Register.SEE see s) where
  phase := ⟨stepReady_See s see h.phase.1, h.phase.2⟩
  lcfg := h.lcfg
  noTme := h.noTme
  noNv2 := h.noNv2
  notT16 := h.notT16

/-- A configuration's regime is the EL0 regime when that is EL2&0. -/
theorem regime_of_cfgAt {s : State} {x : BitVec 64} {c : Cfg} (hc : cfgAt s x = some c)
    (he : runVal (TranslationRegime EL0) s = some .Regime_EL20) :
    c.regime = .Regime_EL20 := by
  obtain ⟨_, hF⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hc
  have h1 := hF.regime
  rw [he] at h1
  exact Option.some.inj h1.symm

/-- The EL0 regime is the regime of any configuration of the state. -/
theorem el20_of_cfgAt {s : State} {va : BitVec 64} {c : Cfg} (hc : cfgAt s va = some c)
    (hr : c.regime = .Regime_EL20) :
    runVal (TranslationRegime EL0) s = some .Regime_EL20 := by
  obtain ⟨_, hF⟩ := IsaWitness.Std.Translate.Proof.cfgAt_facts hc
  rw [← hr]; exact hF.regime

/-- `MemPremises` moves to an EL0 state with the same registers. -/
theorem memPremises_sameRegs {s t : State} (M : Mem.Store.MemPremises s)
    (hel : s.regs.PSTATE.EL = 0#2) (regs : t.regs = s.regs) : Mem.Store.MemPremises t := by
  refine ⟨by rw [regs]; exact M.lse2, by rw [regs]; exact M.noMTE2, ?_⟩
  have det :=
    IsaWitness.ModelIface.Arch.ArchFacts.Memory.Internal.StoreUnaligned.Facts.alignmentEnforced_det
      s hel
  have e : runVal (AlignmentEnforced ()) t = runVal (AlignmentEnforced ()) s := by
    rcases det t s regs rfl with ⟨a, u, b, v, p, q, _, _, rfl⟩ | ⟨_, _, _, _, p, q⟩ <;>
      simp only [runVal, p, q]
  exact e.trans M.noAlignCheck

end IsaWitness.ModelIface.Step.Export.GprsScope
