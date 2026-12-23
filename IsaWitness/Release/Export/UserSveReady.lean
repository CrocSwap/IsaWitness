/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Cycle.Export.SveV1.C
public import IsaWitness.ModelIface.Step.Export.SveV1.C
import IsaWitness.ModelIface.Step.Export.S3ExecChain
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved
import IsaWitness.Base.Tools.HostRegime

public section
namespace IsaWitness.Std.SveV1
open IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.ModelIface.Step.S3ExecChain IsaWitness.Std.UserView.LocAlg
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
attribute [local instance] stepSupplier

private theorem stableFields {before after : Regs}
    (frame : Footprint.restore userMidFp before after = before)
    (census : CensusReady before) (impl : ImplementationParametersWellFormed before)
    (see : Register.SEE.get before < 0) :
    CensusReady after ∧ ImplementationParametersWellFormed after ∧
      Register.SEE.get after < 0 ∧ after._PC = before._PC := by
  rw [← frame] at census impl see
  have pc := congrArg Regs._PC frame
  simp only [userMidFp, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy]
    at census impl see pc
  exact ⟨⟨census.debugResources, census.pmuCounters, census.paMax, census.zeroBlock,
    census.brbeRecords, census.rmeDependencies, ⟨census.encoding.res0Walk,
    (census.encoding.mairEncodings.congr rfl rfl rfl rfl rfl rfl), census.encoding.gptConfig, census.encoding.realmEL2⟩⟩,
    impl, see, pc⟩

private theorem fetchFields (r : Regs) (guard : Bool)
    (census : CensusReady r) (impl : ImplementationParametersWellFormed r)
    (see : Register.SEE.get r < 0) :
    let q := Register.InGuardedPage.set guard
      (Register.__InstructionStep.set false (Register.BTypeCompatible.set false r))
    CensusReady q ∧ ImplementationParametersWellFormed q ∧ Register.SEE.get q < 0 :=
  ⟨⟨census.debugResources, census.pmuCounters, census.paMax, census.zeroBlock,
    census.brbeRecords, census.rmeDependencies, ⟨census.encoding.res0Walk,
    (census.encoding.mairEncodings.congr rfl rfl rfl rfl rfl rfl), census.encoding.gptConfig, census.encoding.realmEL2⟩⟩,
    impl, see⟩

theorem reachedReady {s f x : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    (H : FetchHyp s c acc) (reach : ReachExec s f x drawn w) :
    (∀ k : DeltaKey, Ready k x) ∧ x.regs._PC = s.regs._PC := by
  obtain ⟨m, rf, fetch, mid⟩ := reach
  obtain ⟨regs, phase, _, start, _⟩ :=
    fetchInstrOk IsaWitness.ModelIface.Arch.S3Fetch.Facts.singleAlt
      IsaWitness.Export.S4.s4_fetchInstr H rf fetch
  obtain ⟨_, same, ready, _, _, _, _, frame⟩ := Facts.userMid_step f .__A64 w phase
  rw [mid] at same
  cases same
  have entry := (s4Chain H rf).2.1
  have stable := fetchFields m.regs (fetchGuarded m m.regs._PC) entry.census
    entry.implementationParameters entry.seeClean
  have field : CensusReady f.regs ∧ ImplementationParametersWellFormed f.regs ∧
      Register.SEE.get f.regs < 0 := by rw [regs]; exact stable
  obtain ⟨census, impl, see, pc⟩ := stableFields frame field.1 field.2.1 field.2.2
  have user := ready.1.user
  refine ⟨fun k => ⟨user.el0, user.aarch64, user.aa64el0, ?_, user.noAArch32Above, impl,
    user.securityEncoding, census⟩, pc.trans ?_⟩
  · exact Int.lt_trans see (by cases k <;> decide)
  · rw [regs]
    change m.regs._PC = s.regs._PC
    rw [start]
    rfl

end IsaWitness.Std.SveV1
