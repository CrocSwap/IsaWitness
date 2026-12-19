/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.RetPrecise
public import IsaWitness.ModelIface.Step.Export.UserMappedPage
import IsaWitness.ModelIface.Core.Export.RealCarrier
import IsaWitness.Release.Export.FormsStepBranchGcs
import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedAlu
import IsaWitness.ModelIface.Core.Export.TwoRunFacts
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Arch.Export.S3Fetch
import IsaWitness.ModelIface.Arch.Export.C3
import IsaWitness.ModelIface.Arch.Export.S6
import IsaWitness.ModelIface.Arch.Export.S4
import IsaWitness.ModelIface.Arch.Export.SpePre
import IsaWitness.ModelIface.Arch.Export.Pmu
import IsaWitness.ModelIface.Arch.Export.NoUserFrames
import IsaWitness.ModelIface.Arch.Export.EntryIesbObserved

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Std.UserView
open IsaWitness.ModelIface IsaWitness.Release.TwoRun
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 20000
attribute [local instance] SveV1.stepSupplier
set_option maxHeartbeats 1800000

namespace RetPrecise
export _root_.IsaWitness.Release.TwoRun.RetPrecise (gcsPushSites_off)
end RetPrecise
export _root_.IsaWitness.Release.TwoRun (see_mem_writes)

theorem noGcs : ∃ r : Regs, featureAt r .FEAT_GCS = false := ⟨start.regs, by decide +kernel⟩

theorem retFacts : ModelFacts.Model.LocFrame.Alg.Facts ∧
    Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ∧ Step.StepFacts ∧ ModelFacts.ForArch :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

namespace RetPrecise
export _root_.IsaWitness.Release.TwoRun.RetPrecise (tail_frames)
export _root_.IsaWitness.Release.TwoRun.RetPrecise (tail_reads)
export _root_.IsaWitness.Release.TwoRun.RetPrecise (tail_writes)
end RetPrecise

open IsaWitness.Forms IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl ArmFull.Functions
open IsaWitness.Std.UserView.SpeQuery (speReads)
export _root_.IsaWitness.Release.TwoRun (sret_decode_pair_offP)

private theorem retReady : UserReady Impl.Forms.Branch.RET.form start := by
  obtain ⟨⟨u, _, _, hi, hc⟩, hs⟩ := mappedAlu
  exact ⟨u.el0, u.aarch64, u.aa64el0, hs ▸ (by decide), (fun k hk => nomatch hk),
    u.noAArch32Above, hi, u.securityEncoding, hc⟩

private theorem retProfile : ProfOffInv start.regs := by
  refine profOffInv_of_off mappedAlu.1.2.1 ?_ ?_
  · unfold Arch.BranchProfOff.BrbeOffR Regime.haveEL
    decide +kernel
  · unfold ProfInv
    decide +kernel

/- RET through the public link register with an occupied EL0 start and profiling off. -/
set_option maxRecDepth 100000 in
theorem preciseInput : ∃ _ : Event → Event, ModelFacts.Model.LocFrame.Alg.Facts ∧
    Arch.ArchFacts.Exception.Internal.RestoreAlg.Facts ∧ Step.StepFacts ∧ ModelFacts.ForArch ∧
    Impl.Forms.Branch.RET.data.Step ∧
    ∃ (pub : List Loc) (pubMem : Nat → Prop) (sinv : State → Prop),
    Loc.field .FeatureImpl ∈ pub ∧ (∀ l ∈ pub, isVlow l = false) ∧
    ∃ x : Impl.Forms.Branch.RET.data.Fields,
    (∀ hn : x.Rn.toNat < 31, Loc.gpr ⟨x.Rn.toNat, hn⟩ ∈ pub) ∧
    (∀ l ∈ Impl.Forms.Branch.branchReads, l ∈ pub) ∧
    (∀ l ∈ speReads, l ∈ pub) ∧ Loc.bBitVec_64 .PMSIDR_EL1 ∈ pub ∧
    (∀ l ∈ pub, ∀ w ∈ CycleAmbient, w.overlaps l = false) ∧
    ∃ real : Type, Exists fun [SailReal real] => ∃ pc : Int,
    (∀ s t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .ok () t → sinv t) ∧
    (∀ s e t, UserReady Impl.Forms.Branch.RET.form s → sinv s →
      (__DecodeA64 (real := real) pc (Impl.Forms.Branch.RET.data.encode x) : SailM Unit) s =
        .error e t → sinv t) ∧
    ∃ s s' : State, UserReady Impl.Forms.Branch.RET.form s ∧
      UserReady Impl.Forms.Branch.RET.form s' ∧
      SLow ⟨⟨pub, pubMem, ProfOffInv⟩, sinv⟩ s s' := by
  obtain ⟨R, ⟨real⟩⟩ := Core.Export.realCarrier
  have hA : ModelFacts.Model.LocFrame.Alg.Facts := inferInstance
  refine ⟨id, hA, inferInstance, inferInstance, inferInstance,
    IsaWitness.Release.FormsStep.BranchGcs.step_ret_form, cyclePubP, fun _ => True,
    fun _ => True, by decide +kernel, by decide +kernel, ⟨30⟩,
    fun _ => (by decide +kernel : Loc.gpr 30 ∈ cyclePubP),
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    R, real, 0, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ _ => trivial,
    start, start, retReady, retReady,
    ⟨?_, rfl, rfl, fun _ _ => rfl, retProfile, retProfile⟩, trivial, trivial⟩
  exact fun l _ => hA.agree_of_frames (fp := []) (g := id) (fun _ => rfl)
    (fun _ h => nomatch h) start.regs l (List.mem_singleton_self l)

end IsaWitness.Release.Export.InstructionFacts.TwoRun
