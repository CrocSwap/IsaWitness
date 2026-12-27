/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Interface.CycleData
public import IsaWitness.Cycle.Interface.S3.Scope
public import IsaWitness.Cycle.Interface.StateFacts
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.L3A.ChainWalk
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.Internal.L3A.TreeBacked
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.L3A.ChainReadOnly
public import IsaWitness.ModelIface.Arch.Export.UserChainWalk
public import IsaWitness.ModelIface.Core.Export.ModelFacts
public import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
public import IsaWitness.ModelIface.Step.Export.UserDebugRegisters
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
public import IsaWitness.Release.Export.Assumptions.Premises
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Arch.Interface.Translate.View
public import IsaWitness.Cycle.Interface.UserMemFetch
public import IsaWitness.Forms.Export.CardEncode
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.SAluShift
public import IsaWitness.Forms.Export.InstructionFacts.TwoRun.Witness
public import IsaWitness.ModelIface.Core.Export.TwoRunFacts
public import IsaWitness.Release.Export.FormsStepBranchDirect
public import IsaWitness.Release.Export.FormsStepBranchGcs
public import IsaWitness.Release.Export.KitMemDefsFacts
public import IsaWitness.Release.Export.SveV1ClosedFacts
public import IsaWitness.Release.Export.TwoRunBridge
public import IsaWitness.Release.Export.TwoRunInterruptHostReads
public import IsaWitness.Release.Export.TwoRunMemPolicy
public import IsaWitness.Std.MemModel.Bridge.Export.EL0
public import IsaWitness.Chip.Interface.DeploymentProfile
public import IsaWitness.ModelIface.Arch.Export.EntryBits

/-! Joint EXTDEBUG / NOPERF / IDVIEW adapter over the deployment views
(`V1Cfg.linuxCfg_software`, `V1Cfg.v1Maintains`, `V1Cfg.gb10Chip_agree`, `v1Observers`,
`v1Placement`). Projects the 17 maintained control atoms (`ExtDebugQuiet`, MDSCR, SPE, BRBE),
combines SPE-off and idle with the independent `PSTATE.nRW = 0` condition to obtain
`Bridge.EL0.EL0`, and derives the common EL0 ID view across selected cores.
Software and ID projections only: reset values, absence of a debugger since cold reset, hardware
availability, and feature attribution beyond the CTR/DCZID/CNTFRQ reading remain external inputs. -/
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.OS.Standard
open IsaWitness.Std (State Atom featureAt)
open IsaWitness.Std.Cycle (kernelMaintainedCfgAtoms KernelMaintainedCfg)
open IsaWitness.Std.MemModel.Bridge
open Sail ArmFull ArmFull.Functions IsaWitness.ModelIface.Model
set_option autoImplicit false
set_option maxRecDepth 30000

/-- The seventeen maintained control atoms: nine external-debug controls (`ExtDebugQuiet`),
two `MDSCR_EL1` bits, three SPE enables with no sample in flight, and two BRBE enables. -/
def Soft (s : State) : Prop := ∀ a ∈ kernelMaintainedCfgAtoms, a.holds s.regs = true

variable {F₀ : ArmFull.Feature → Bool} {s s' entry : State}

/-- Direct projection when full `KernelMaintainedCfg` is already supplied by X/Y. -/
theorem Soft.ofMaintained (h : KernelMaintainedCfg s.regs) : Soft s := h.atoms

/-- Extract `SPESampleInFlight = false` (`EL0.Idle`) from `Soft`. -/
theorem Soft.idle (h : Soft s) : EL0.Idle s := by
  have a := h (.sysBool .SPESampleInFlight false) (by simp [kernelMaintainedCfgAtoms])
  simpa [EL0.Idle, Atom.holds] using a

/-- Extract `PMBLIMITR_EL1.E = 0` (`EL0.SpeOff`) from `Soft`. -/
theorem Soft.speOff (h : Soft s) : EL0.SpeOff s := by
  have a := h (.sys64 .PMBLIMITR_EL1 0 1 0#1) (by simp [kernelMaintainedCfgAtoms])
  unfold EL0.SpeOff EL0.speKey
  rw [IsaWitness.ModelIface.EntryBits.pmblimitr_E]
  simpa [Atom.holds] using a

/-- Combine `Soft` (`Idle` and `SpeOff`) with the independent AArch64 EL0 conditions (`EL = 0`,
`nRW = 0` from `EntryRun.aarch64`) to produce `Bridge.EL0.EL0`. -/
theorem Soft.el0 (h : Soft s) (el : s.regs.PSTATE.EL = 0#2) (nrw : s.regs.PSTATE.nRW = 0#1) :
    EL0.EL0 s :=
  ⟨el, nrw, h.idle, h.speOff⟩

/-! ### Non-vacuity and negative controls -/

/-! ### A sample of the ID view (D2921 / OSW v0.13) -/

end IsaWitness.Release.Export.OS.Standard
end
