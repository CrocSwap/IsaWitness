/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.D2049.SynStpOffW
public import IsaWitness.Release.Export.KitStpHalf
public import IsaWitness.Release.Export.WriteReadyNormalAF
public import IsaWitness.Release.Export.L6SveObserver
public import IsaWitness.Release.Export.SvebLeafFlags
@[expose] public noncomputable section
namespace IsaWitness.Release.Export.D2049.Half
open IsaWitness.Std IsaWitness.ModelIface.Model IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.UserView IsaWitness.Cycle.Proof.L6 IsaWitness.Cycle.Proof.S3V2.SeeRetryInv
open IsaWitness.Std.Mem.Store
open IsaWitness.Forms.Impl IsaWitness.Release.Export.SvebM1b IsaWitness.Release.Export.KitLdpPost
open IsaWitness.Release.Export.KitMem IsaWitness.Release.Export.KitStore
open IsaWitness.Release.Export.SveV1Closed
set_option autoImplicit false


open IsaWitness.Std.Translate IsaWitness.Release.Export.CardProgress
open IsaWitness.Release.Export.CodeFetchView
open IsaWitness.Release.Export.D2049.LineCertS3 (cclF s4F)
open IsaWitness.Release.Export.SynStpOff (stS)
open IsaWitness.ModelIface.Arch.Export.QuietPoll (QuietPend)
open IsaWitness.Release.Export.ReadReadyView
open IsaWitness.Release.Export.WriteReadyView
open Sail ArmFull
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier

abbrev dst : BitVec 64 := 0xffffe4337140#64

theorem destination :
    (∀ i < 16, NormalLeaf stS (dst + BitVec.ofNat 64 i)) ∧
    (∀ i < 16, (el0Write? stS (dst + BitVec.ofNat 64 i)).isSome) := by
  refine ⟨?_, fun i h => SynStpOffArm.writableWa_F ⟨i, h⟩⟩
  intro i hi
  unfold dst
  rw [SynStpOffArm.va140Wa]
  exact SynStpOff.normalLeaf_F ⟨0xffffe4337140 + i, by omega⟩

theorem reach :
    ∃ (c : Translate.Cfg) (acc : AccessDescriptor) (f u : State) (d : __InstrEnc × BitVec 32),
      S3HypFullG L6Retry.fullInventory L6Retry.fullInventory stS c acc ∧
      ReachExec stS f u d 0xa9042408#32 := by
  letI := RatCarrier.ratReal
  haveI := RatCarrier.ratLaws
  obtain ⟨c, acc, _, B⟩ := SynStpOffArm.startWa Rat
  have H := B.H
  rw [SynStpOff.seeReset_stS] at H
  have r := H.ready
  have user : Debug.UserCtx stS :=
    ⟨r.el0, r.aarch64, r.noAArch32Above, r.securityEncoding, r.aa64el0, r.census.pmuCounters⟩
  have q : QuietPend stS.regs := by unfold QuietPend; decide +kernel
  obtain ⟨_, _, draw, poll, -⟩ := quiet_cycleTakePending user (noNmi_of_intCfg H.intCfg) q
  have hyp := reachFetchHyp H
  have hw := fetchWord_of_code SynStpOffArm.codeWa
  rw [SynStpOffArm.hwWa] at hw
  have al : stS.regs._PC.toNat % 4 = 0 := by rw [SynStpOff.pc]; decide
  obtain ⟨d, f, u, h⟩ := SveV1.observedReach hyp
    ((SveV1.observedView hyp draw poll al).mpr hw)
  exact ⟨c, acc, f, u, d, H, h⟩

end IsaWitness.Release.Export.D2049.Half
