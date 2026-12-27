/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.SvebEnvRebuild
public import IsaWitness.Release.Interface.InstructionBytes
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.S3Rebuild
/-!
# SvebEnvRebuild: the cycle-start bundle across a register-preserving state change (B2 hEnv)

An environment step of the thread keeps the thread's registers and may
change memory. `env_start`: from a rebuild `Start` at `s`, a state `p` with `p.regs = s.regs`, the
data-memory backing at `seeReset p` and the next word's facts at `seeReset p` (both about `p`'s
memory, supplied by the caller), there is a `Start` at `p` fetching that word. Every register fact
is carried by the register equality; every memory-dependent fact (the fetch, its walk and
translation outcome, `noResidual`, the data-memory backing) comes from the hypotheses at `p`.
-/
open IsaWitness.Release.Export.CycleKeepsUser (answers_unique census_of_agree keepLocs kmc_of_agree midLocs)
open IsaWitness.Release.Export.CycleKeepsUserOk (userP)
open IsaWitness.Release.Export.S3Rebuild (Start)
open IsaWitness.Release.Export.SvebEnvRebuild (SamePend)
@[expose] public noncomputable section
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.Memory.Translation.Scope357
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.CycleKeepsUser
open IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Release.Export.S3Rebuild.Start
open IsaWitness.Release.Export.S3RebuildCfg
open IsaWitness.Release.Export.S3RebuildCfg.CfgCarry
open IsaWitness.Release.Export.WordRunOfCode
open IsaWitness.Release.Instruction.Translation.Scope357
namespace IsaWitness.Release.Export.SvebEnvRebuild
open IsaWitness.Release.Export.CodeFetchView
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Regime IsaWitness.Std.Cycle.InstrFrame
open IsaWitness.Release.Export.CycleKeepsUser IsaWitness.Release.Export.CycleKeepsUserOk
open IsaWitness.Release.Export.S3RebuildCfg IsaWitness.Release.Export.S3Rebuild
open IsaWitness.Std.Release IsaWitness.Release.Export.CodeFetchView
set_option autoImplicit false

theorem seeReset_regs {s p : State} (h : p.regs = s.regs) :
    (seeReset p).regs = (seeReset s).regs := by
  simp only [seeReset, h]

/-- `CycleReadyKept` depends on the registers only: the debug-off answers are re-derived from the
registers at the new state (as in `cycleKeeps_gen`). -/
theorem kept_of_regs {a b : State} (h : b.regs = a.regs) (hNS : NonSecureCycle a.regs)
    (hK : CycleReadyKept a) : CycleReadyKept b := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  obtain ⟨hU, hScope, hEmu⟩ := hK
  obtain ⟨el0, nrw, aa64, na32, ipar, senc, cen, see, notx, ⟨kmc, off, cq, cr⟩⟩ := hU
  have hUserB : Debug.UserCtx b := by
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := (show Debug.UserCtx a from
      ⟨el0, nrw, na32, senc, aa64, cen.pmuCounters⟩)
    exact ⟨h ▸ u1, h ▸ u2, h ▸ u3, h ▸ u4, h ▸ u5, h ▸ u6⟩
  have hNSb : NonSecureCycle b.regs := h ▸ hNS
  have kmcB : KernelMaintainedCfg b.regs := h ▸ kmc
  have hOff : Debug.Off b := by
    obtain ⟨wv, hw, hde, tda, st⟩ := off.noHalt.edscr
    have ew := answers_unique hw (IsaWitness.Std.Debug.edscr_answers a)
    have eB : Exception.edscrB b.regs = Exception.edscrB a.regs := by rw [h]
    have e0 := answers_unique off.noHalt.edeccr (IsaWitness.Std.Debug.edeccr_answers a)
    have hecc := IsaWitness.Std.Debug.edeccr_answers b
    rw [show BitVec.slice (Register.OSECCR_EL1.get b.regs) 0 32 = 0#32 by
      rw [h]; exact e0.symm] at hecc
    refine ⟨h ▸ off.mdscr, ⟨⟨Exception.edscrB b.regs, IsaWitness.Std.Debug.edscr_answers b, ?_, ?_,
      ?_⟩, hecc, h ▸ off.noHalt.edecr⟩,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs hUserB hNSb kmcB,
      h ▸ off.speIdle,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs hUserB hNSb kmcB⟩
    · rw [eB, ← ew]; exact hde
    · rw [eB, ← ew]; exact tda
    · rw [eB, ← ew]; exact st
  have cqB : Exception.CatchQuiet b := by
    unfold Exception.CatchQuiet at cq ⊢; rw [h]; exact cq
  have scB : CfgScope b := by unfold CfgScope at hScope ⊢; rw [h]; exact hScope
  have emB : ModelEmulatorOff b := by unfold ModelEmulatorOff at hEmu ⊢; rw [h]; exact hEmu
  exact ⟨⟨h ▸ el0, h ▸ nrw, h ▸ aa64, h ▸ na32, h ▸ ipar, h ▸ senc, h ▸ cen, h ▸ see, h ▸ notx,
    ⟨kmcB, hOff, cqB, h ▸ cr⟩⟩, scB, emB⟩

/-- `kept_of_regs` when the pending interrupt may differ. -/
theorem kept_of_pend {a b : State} (h : SamePend a.regs b.regs) (hNS : NonSecureCycle a.regs)
    (hK : CycleReadyKept a) : CycleReadyKept b := by
  haveI := IsaWitness.Std.SveV1.stepSupplier
  have mid : Agree midLocs a.regs b.regs := h.agree (by decide +kernel)
  have loc : Agree keepLocs a.regs b.regs := h.agree (by decide +kernel)
  obtain ⟨x, h⟩ := h
  let m : State := { b with regs := a.regs }
  have hm : CycleReadyKept m := kept_of_regs (a := a) (b := m) rfl hNS hK
  obtain ⟨hU, hScope, hEmu⟩ := hm
  obtain ⟨el0, nrw, aa64, na32, ipar, senc, cen, see, notx, ⟨kmc, off, cq, cr⟩⟩ := hU
  have hUserB : Debug.UserCtx b := by
    obtain ⟨u1, u2, u3, u4, u5, u6⟩ := (show Debug.UserCtx m from
      ⟨el0, nrw, na32, senc, aa64, cen.pmuCounters⟩)
    exact ⟨by rw [h]; exact u1, by rw [h]; exact u2, by rw [h]; exact u3, by rw [h]; exact u4,
      by rw [h]; exact u5, by rw [h]; exact u6⟩
  have hNSb : NonSecureCycle b.regs := by rw [h]; exact hNS
  have cenB : CensusReady b.regs := census_of_agree loc cen
  have kmcB : KernelMaintainedCfg b.regs :=
    kmc_of_agree mid (by rw [h]; rfl) kmc cenB.encoding.mairEncodings
  have hOff : Debug.Off b := by
    obtain ⟨wv, hw, hde, tda, st⟩ := off.noHalt.edscr
    have ew := answers_unique hw (IsaWitness.Std.Debug.edscr_answers m)
    have eB : Exception.edscrB b.regs = Exception.edscrB m.regs := by rw [h]; rfl
    have e0 := answers_unique off.noHalt.edeccr (IsaWitness.Std.Debug.edeccr_answers m)
    have hecc := IsaWitness.Std.Debug.edeccr_answers b
    rw [show BitVec.slice (Register.OSECCR_EL1.get b.regs) 0 32 = 0#32 by
      rw [h]; exact e0.symm] at hecc
    refine ⟨by rw [h]; exact off.mdscr,
      ⟨⟨Exception.edscrB b.regs, IsaWitness.Std.Debug.edscr_answers b, ?_, ?_, ?_⟩, hecc,
        by rw [h]; exact off.noHalt.edecr⟩,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.speOff_of_regs hUserB hNSb kmcB,
      by rw [h]; exact off.speIdle,
      IsaWitness.ModelIface.Step.Export.UserDebugRegisters.brbeOff_of_regs hUserB hNSb kmcB⟩
    · rw [eB, ← ew]; exact hde
    · rw [eB, ← ew]; exact tda
    · rw [eB, ← ew]; exact st
  have cqB : Exception.CatchQuiet b := by
    unfold Exception.CatchQuiet at cq ⊢; rw [h]; exact cq
  have scB : CfgScope b := by unfold CfgScope at hScope ⊢; rw [h]; exact hScope
  have emB : ModelEmulatorOff b := by unfold ModelEmulatorOff at hEmu ⊢; rw [h]; exact hEmu
  exact ⟨⟨by rw [h]; exact el0, by rw [h]; exact nrw, by rw [h]; exact aa64, by rw [h]; exact na32,
    by rw [h]; exact ipar, by rw [h]; exact senc, cenB, by rw [h]; exact see,
    by rw [h]; exact notx, ⟨kmcB, hOff, cqB, ⟨by rw [h]; exact cr.emulatorOff, by rw [h]; exact cr.edesrZero⟩⟩⟩, scB, emB⟩

end IsaWitness.Release.Export.SvebEnvRebuild
