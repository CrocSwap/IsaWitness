/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Chip.GB10.PacVheRegime
public import IsaWitness.Chip.GB10.MemoryControls
public import IsaWitness.Chip.GB10.VheWitness
public import IsaWitness.Chip.GB10.ReleaseMemoryFaultOutcome
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Base.Readiness
import all IsaWitness.Chip.Readiness
import all IsaWitness.Chip.Discharge

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Exception IsaWitness.Std.Regime IsaWitness.Chip
namespace IsaWitness.Chip.GB10
set_option autoImplicit false

/-- The programmed controls of the release VHE host. The inactive MAIR banks need only
use encodings permitted by this PE. Their complete words are unrestricted. -/
structure ReleaseVheControls (s : State) : Prop where
  hcr : Register.HCR_EL2.get s.regs = vheHcr
  tcr : vheTcrMask.holds (Register.TCR_EL2.get s.regs)
  kernelT1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs)
  sctlr : vheSctlrMask.holds (Register.SCTLR_EL2.get s.regs)
  mair : Register.MAIR_EL2.get s.regs = vheMair
  inactiveMair : ∀ i < 8,
    MairByteOk s.regs (IsaWitness.Std.mairByte (Register.MAIR_EL1.get s.regs) i) ∧
    MairByteOk s.regs (IsaWitness.Std.mairByte (Register.MAIR_EL3.get s.regs) i)
  scr : ∀ bits, firmware.scrEl3 = some bits → bits.holds (Register.SCR_EL3.get s.regs)

/-- The processor identification and raw measured or documented implementation values
belong to the same PE. Both GB10 core kinds admit their documented PMU choices. -/
def ReleasePeCensus (s : State) : Prop :=
  ∃ pe, CoreMatches (gb10.core pe) s.regs ∧ CoreMatchesCensus (gb10.core pe) s.regs

theorem releasePeCensus_iff (s : State) : ReleasePeCensus s ↔
    ∃ pe, CoreMatches (gb10.core pe) s.regs ∧ CoreMatchesCensus (gb10.core pe) s.regs := Iff.rfl

theorem ReleasePeCensus.matches {s : State} (sample : ReleasePeCensus s)
    (matched : MatchesChipFull gb10 s.regs) : MatchesChipCensus gb10 s.regs := by
  obtain ⟨pe, ident, measured⟩ := sample
  obtain ⟨other, _, implementation⟩ := matched
  refine ⟨pe, ident, ⟨?_, ?_⟩, measured⟩
  · intro n known
    rw [gb10_sve_128] at known
    cases known
    exact implementation.1 128 (gb10_sve_128 other)
  · intro n known
    have noneOnAll : ∀ i : Fin gb10.peCount, (gb10.core i).microarchitecture.maxSmeVectorBits = none := by decide
    rw [noneOnAll] at known
    contradiction

theorem ReleaseVheControls.mairReady {s : State} (v : ReleaseVheControls s) :
    MairEncodingsWellFormed s.regs := by
  intro i range
  obtain ⟨el1, el3⟩ := v.inactiveMair i range
  refine ⟨el1, ?_, el3⟩
  rw [v.mair]
  iterate 8 (rcases i with _ | i; · simp (config := {decide := true}) [MairByteOk])
  omega

theorem ReleaseVheControls.shape {s : State} (v : ReleaseVheControls s)
    (sample : ReleasePeCensus s) (matched : MatchesChipFull gb10 s.regs) : VheWitnessShape s :=
  ⟨sample.matches matched, v.hcr, v.tcr, v.sctlr, v.mair, v.scr⟩

/-- Runtime EL0 execution and cycle-boundary observations. Branch state is supplied
by the observed entry or its preservation chain; the debug window supplies Off. -/
structure ReleaseEl0Cut (s : State) : Prop where
  el0 : s.regs.PSTATE.EL = EL0
  a64 : s.regs.PSTATE.nRW = 0#1
  debug : Debug.Off s
  emulator : s.regs.__emulator_termination_opcode = none
  externalDebug : Register.EDESR.get s.regs = 0#32
  branch : s.regs.Branchtypetaken ≠ BranchType.BranchType_RESET

/-- Chip-dependent state premises shared across the selected release rows. -/
structure ReleaseStateDischarge (s : State) : Prop where
  hardware : L1Discharge s
  vhe : VheWitnessShape s
  kernelT1sz : vheKernelTcrT1sz.holds (Register.TCR_EL2.get s.regs)
  pacSize : PacTxSZWellFormed s.regs
  sysAccess : SysTable.accessReady s.regs = true ∧ SysTable.writeReady s.regs = true
  form : ∀ f : Form, Register.SEE.get s.regs < f.seeIndex →
    (∀ k, f.seeFloor = some k → k ≤ Register.SEE.get s.regs) → UserReady f s
  step : StepReady s
  execution : CycleExecReady s
  epilogue : CycleEpilogueReady s
  entry : ∀ (target : BitVec 2), target ≠ EL0 → haveEL s.regs target = true →
    (target = EL2 → (el2Enabled s).1 = true) → Iesb.EntryCtx target s
  catchQuiet : CatchQuiet s

theorem gb10_release_state_discharge {s : State} (matched : MatchesChipFull gb10 s.regs)
    (sample : ReleasePeCensus s) (host : ReleaseVheControls s) (cut : ReleaseEl0Cut s) :
    ReleaseStateDischarge s := by
  have full := sample.matches matched
  have hw := gb10_discharges_L1 full host.mairReady
  have shape := host.shape sample matched
  have arch := gb10_core_l1_features matched
  obtain ⟨a64, _, _, level3, _, no1, no2, no3, _⟩ := arch
  have user : Debug.UserCtx s := ⟨cut.el0, cut.a64, ⟨no1,no2,no3⟩, hw.securityEncoding, a64, hw.census.pmuCounters⟩
  have step : StepReady s := ⟨cut.debug, user, ⟨cut.emulator, cut.externalDebug⟩, cut.branch⟩
  have available : haveEL s.regs EL3 = true := by
    simp [haveEL, EL0, EL1, EL2, EL3, level3]
  have ns : NonSecureCycle s.regs := ⟨hw.noRme, available, shape.nonSecure⟩
  have exec := (cycleExecReady_iff s).2 ⟨step, ns⟩
  exact ⟨hw, shape, host.kernelT1sz, vheHostPacTxSZ shape host.kernelT1sz, hw.sysTableReady cut.el0 cut.a64,
    fun f => hw.userReady f cut.el0 cut.a64, step, exec, exec_to_end exec,
    fun tgt nonzero present enabled => exceptionEntry_ctx_of_available s s (same_refl' s)
      user (haltedAt_of_off cut.debug) hw.noRme (gb10_no_tme matched) tgt nonzero present enabled,
    catchQuiet_of_off s s cut.debug (same_refl' s)⟩

end IsaWitness.Chip.GB10
end
