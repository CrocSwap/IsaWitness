/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.UserWalkContract
import IsaWitness.Release.Instruction.Atomic.Synthetic.ReadReceipt
import IsaWitness.Release.Instruction.Atomic.Synthetic.WriteBack
import IsaWitness.ModelIface.Arch.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.IgpCongr
import IsaWitness.ModelIface.Step.Export.S3MemHelpers
import IsaWitness.ModelIface.Step.Export.S3DcKit
import IsaWitness.ModelIface.Step.Export.S3Straddle
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.Release.Export.SveV1.Step

public section
namespace IsaWitness.Release.Export.WalkExamples
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.ModelIface
open IsaWitness.Std.Leak.TypedMem IsaWitness.Release.Instruction.Atomic
open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1700000
attribute [local instance] SveV1.stepSupplier

theorem readTraceReady :
    ∃ _ : Step.StepFacts,
    Arch.S3Straddle.Facts ∧
    Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts ∧
    ModelFacts.Add.PairReads.Facts ∧ Step.S3MemHelpers.Facts := by
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩

theorem completeRead :
    ∃ _ : Step.StepFacts,
    Arch.S3Straddle.Facts ∧
    Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts ∧
    ModelFacts.Add.PairReads.Facts ∧
    Step.S3MemHelpers.Facts ∧ Step.S3DcKit.Facts ∧ Step.S3Straddle.Facts := by
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance⟩

theorem corrected :
    ∃ _ : Step.StepFacts,
    ModelFacts.Add.PairReads.Facts ∧
    Step.S3MemHelpers.Facts ∧
    Step.S3DcKit.Facts ∧
    Step.S3Straddle.Facts ∧ Arch.S3Straddle.Facts ∧ Leak.TypedMem.ReadTraceOpen := by
  exact ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, IsaWitness.Std.Leak.TypedMem.readTraceReady⟩

theorem read_in_walk :
    ∃ _ : Step.StepFacts,
    Arch.S3Straddle.Facts ∧
    ∃ c : Translate.Cfg,
    ∃ m : Translate.PhysMem,
    ∃ ac : Translate.Access,
    ∃ va : BitVec 64,
    ∃ alt : Translate.Alt,
    alt ∈ (Translate.translate c m ac va).alts ∧
    ∃ events : List ConcurrencyInterfaceV1.Event,
    Translate.memAccesses events = Translate.accessesOf (Translate.translate c m ac va) alt.update ∧
    ∃ pa : Nat,
    ∃ n : Nat,
    ∃ v : Option Nat,
    ∃ k : ConcurrencyInterfaceV1.Access_kind ConcurrencyInterfaceV1.Arch.arch_ak,
    ∃ tag : Bool, ConcurrencyInterfaceV1.Event.memRead pa n v k tag ∈ events := by
  obtain ⟨_, _, _, _, alt, ha, es, log, v, k, tag, he⟩ := readReceipt
  exact ⟨inferInstance, inferInstance, config, Translate.memOf st,
    Translate.accessOf mappedCas true, 0#64, alt, ha, es, log, 0, 8, v, k, tag, he⟩

theorem walkRequestV3 :
    ∃ _ : Step.StepFacts,
    Arch.S3Straddle.Facts ∧
    Arch.ArchFacts.Open.Translate.Internal.IgpCongr.Facts ∧
    ModelFacts.Add.PairReads.Facts ∧
    Step.S3MemHelpers.Facts ∧
    ∃ W : Footprint,
    ∃ sX : State,
    ∃ s : State,
    ∃ va : BitVec 64,
    ∃ size : Nat,
    ∃ acc : AccessDescriptor,
    ∃ write : Bool,
    Leak.TypedMem.Access va size acc write ∧
    Cycle.DataMemoryBacked sX ∧
    Cycle.Proof.ExecInvW W sX s ∧
    Leak.WBMap sX ∧
    ((Register.__tlb_enabled.get s.regs = false ∧ featureAt s.regs Feature.FEAT_RME = false) ∧
    Translate.runVal (TranslationRegime EL0) s = some Regime.Regime_EL20 ∧
    _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get s.regs) = 0#1 ∧
    _get_EDSCR_Type_HDE (Register._EDSCR.get s.regs) = 0#1) ∧
    ∃ (request : Int),
    ∃ (aligned : Bool),
    ∃ (u : State),
    ∃ (m : State),
    ∃ (ad : AddressDescriptor),
    u.regs = s.regs ∧
    u.mem = s.mem ∧
    AArch64_TranslateAddress va acc aligned request u = EStateM.Result.ok ad m ∧
    IsFault ad = false := by
  obtain ⟨ad, m, run, good, _⟩ := readReceipt
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    [], st, st, 0#64, 1, mappedCas, true, ?_,
    dataBacked, ⟨⟨entry, fun k _ => UserView.LocAlg.copy_self k _⟩, rfl⟩, writeBack,
    ?_, 1, true, st, m, ad, rfl, rfl, run, good⟩
  · exact ⟨scope.el0, ⟨.inl rfl, scope.nonsecure, scope.plain⟩, rfl, .inl rfl, by decide⟩
  · exact ⟨⟨rfl, by decide +kernel⟩, rfl, rfl, rfl⟩

end IsaWitness.Release.Export.WalkExamples
