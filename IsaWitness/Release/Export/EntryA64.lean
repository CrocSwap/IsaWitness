/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.Export.DeploymentFacts
public import IsaWitness.Cycle.Interface.Kit
import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready

public section
namespace IsaWitness.Release.Export.EntryA64
open ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Chip IsaWitness.Chip.GB10
open IsaWitness.Release.Instruction.Atomic.Synthetic (st chipMatch)
set_option autoImplicit false

/-- Entry needs a fact about the last instruction. The PE profile alone
only supplies the feature and synchronous entry configuration. -/
theorem initialized (s : State) (matched : MatchesChipFull gb10 s.regs)
    (last : ThisInstrA64 s.regs) :
    featureAt s.regs .FEAT_AA32EL0 = false ∧ ExecFrame s.regs ∧
    s.regs.«__ThisInstrEnc» ≠ .__T16 := by
  have cfg := gb10_syncCfg matched
  refine ⟨cfg.1.2.1, ⟨cfg, last⟩, ?_⟩
  change s.regs.«__ThisInstrEnc» = .__A64 at last
  rw [last]
  intro h
  cases h

theorem initializedInput : ∃ s : State, MatchesChipFull gb10 s.regs ∧ ThisInstrA64 s.regs :=
  ⟨st, chipMatch, rfl⟩

/-- A register snapshot, without a reachability claim. Even keeping the
matched PE, EL and execution width fixed allows a stale T16 latch. -/
theorem staleLatch : ∃ a b : State,
    MatchesChipFull gb10 a.regs ∧ ThisInstrA64 a.regs ∧
    b.regs = Register.__ThisInstrEnc.set .__T16 a.regs ∧
    MatchesChipFull gb10 b.regs ∧ featureAt b.regs .FEAT_AA32EL0 = false ∧
    b.regs.PSTATE.EL = 0#2 ∧ b.regs.PSTATE.nRW = 0#1 ∧ b.regs.«__ThisInstrEnc» = .__T16 := by
  let b : State := { st with regs := Register.__ThisInstrEnc.set .__T16 st.regs }
  have hb : MatchesChipFull gb10 b.regs := by
    obtain ⟨i, ⟨midr, revidr, feat⟩, sve, sme⟩ := chipMatch
    exact ⟨i, ⟨midr, revidr, feat⟩, sve, sme⟩
  exact ⟨st, b, chipMatch, rfl, rfl, hb, (gb10_syncCfg hb).1.2.1, rfl, rfl, rfl⟩

end IsaWitness.Release.Export.EntryA64
end
