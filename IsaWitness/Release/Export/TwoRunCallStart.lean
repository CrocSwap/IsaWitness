/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.TwoRunCallProfile
public import IsaWitness.Release.Export.TwoRunReplayReady
public import IsaWitness.Release.Export.SveV1.V.Fetch
public import IsaWitness.Release.Export.SveV1.Step
public import IsaWitness.ModelIface.Arch.Export.InstructionFacts.Fetch.FetchWordCfg

/-! The control facts of memory calls at the state an instruction executes from, out of the fetch
hypotheses of its cycle. -/

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.Std.UserView IsaWitness.Std.Mem.Store IsaWitness.Std.Cycle
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.SveV1
namespace IsaWitness.Release.Export.TwoRunCallProfile
set_option autoImplicit false
attribute [local instance] stepSupplier

variable {s f m : State} {c : Cfg} {acc : AccessDescriptor}
  {d : __InstrEnc × BitVec 32} {w : BitVec 32} {v pc : BitVec 64}

/-- After a successful fetch the control facts hold, and data memory is still backed. -/
theorem Controls.ofFetch (h : FetchHyp s c acc) (reach : ReachExec s f m d w)
    (mem : MemPremises s) (regime : c.regime = .Regime_EL20)
    (stage1 : _get_SCTLR_EL2_Type_M (Register.SCTLR_EL2.get m.regs) = 1#1) :
    Controls m c ∧ DataMemoryBacked m := by
  obtain ⟨ready, backed, memory, _⟩ := sveFetchFrame h reach mem
  obtain ⟨_, frame, _⟩ := IsaWitness.Release.Export.TwoRunReplayReady.start h reach
  refine ⟨⟨ready, regime, stage1, memory, ?_, frame⟩, backed⟩
  have run := IsaWitness.Std.LdstKit.bigEndian_run m ready.1.user.el0 ready.1.user.aarch64
    ready.1.user.noAArch32Above ready.1.user.aa64el0
  have little := backed.littleEndian .AccessType_GPR
  unfold runVal at little
  rw [run] at little
  exact Option.some.inj little

/-- Backed data memory has every data walk present and off the device pages. -/
theorem walkOfBacked (backed : DataMemoryBacked m) (cfg : cfgAt m v = some c) :
    WalkPresent m c v := by
  intro ac data a ha i hi
  obtain ⟨present, regular⟩ := backed.walkBacked v c cfg ac data a ha i hi
  refine ⟨present, ?_⟩
  unfold isMMIO at regular
  simpa using regular

/-- Lower-half addresses share one configuration. -/
theorem cfgLow (cfg : cfgAt m pc = some c) (lowPc : pc.getLsbD 55 = false)
    (low : v.getLsbD 55 = false) : cfgAt m v = some c :=
  (IsaWitness.Std.UserView.cfgAt_sameVARange m v pc (low.trans lowPc.symm)).trans cfg

end IsaWitness.Release.Export.TwoRunCallProfile
end
