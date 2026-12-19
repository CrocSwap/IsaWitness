/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.VectorEorWord
public import IsaWitness.Forms.Export.TwoRun
public import IsaWitness.Release.Export.FormsStepVectorLogicalReg
import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedAlu
import IsaWitness.ModelIface.Core.Export.RealCarrier
import IsaWitness.ModelIface.Core.Export.TwoRunFacts

public section
namespace IsaWitness.Release.Export.InstructionFacts.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull
open IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.ModelIface
open IsaWitness.Forms.TwoRun
open IsaWitness.Release.TwoRun.AluWord
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
open IsaWitness.Forms.Impl.Forms.VectorLogical.Eor
set_option autoImplicit false
set_option maxRecDepth 20000
set_option exponentiation.threshold 2048

export _root_.IsaWitness.Forms.TwoRun (seorVector_decode_pair)

private noncomputable def inputZ (z : BitVec 2048) : State :=
  { start with regs := IsaWitness.Forms.Impl.SimdReg.updateZ 1 z start.regs }

private theorem readyZ (z : BitVec 2048) : UserReady form (inputZ z) := by
  have h : UserReady form start := (aluBase_stepInv 0).ready (by decide) rfl mappedAlu.1 mappedAlu.2
  exact ⟨h.el0, h.aarch64, h.aa64el0, h.seeLt, h.seeGe, h.noAArch32Above,
    h.implementationParameters, h.securityEncoding,
    ⟨h.census.1, h.census.2, h.census.3, h.census.4, h.census.5, h.census.6,
      ⟨h.census.7.1, h.census.7.2, h.census.7.3, h.census.7.4⟩⟩⟩

private theorem mappedGranted : Simd.Granted (Simd.view start.regs) := by
  have h1 : (Simd.view start.regs).isHost = true := by decide +kernel
  have h2 : (if (Simd.view start.regs).fpen then (Simd.view start.regs).deny2
    else (Simd.view start.regs).tfp) = false := by decide +kernel
  have h3 : ((Simd.view start.regs).el3 && (Simd.view start.regs).deny3) = false :=
    by decide +kernel
  have hs : (Simd.view start.regs).streamingMode = false := by decide +kernel
  exact ⟨fun a => by rw [h1] at a; contradiction,
    fun _ => h2, h3,
    fun a => by rw [hs] at a; contradiction⟩

/-- Synthetic, accessible 16B operation on states differing at Z1. -/
theorem eorVectorInput : ModelFacts.Model.LocFrame.Alg.Facts ∧ ∃ er : Event → Event,
    data.Step ∧ ∃ (pub : List Loc) (pubMem : Nat → Prop) (I : State → Prop),
    Loc.field .FeatureImpl ∈ pub ∧ SInvOccIndep I ∧
    (∀ s, I s → I { s with regs := Register.SEE.set form.seeIndex s.regs }) ∧
    ∃ v : Simd.View, (∀ s, I s → Simd.view s.regs = v) ∧
    ∃ real : Type, Exists fun [SailReal real] => ∃ x : Fields,
      (∀ z s, I s → I { s with regs := IsaWitness.Forms.Impl.SimdReg.updateZ (dst x) z s.regs }) ∧
      Simd.Traps er ⟨aluLab pub pubMem,I⟩ ((⟨aluLab pub pubMem,I⟩ : SLab).drop [.z (dst x)]) v ∧
      ∃ (_pc : Int) (s t : State), UserReady form s ∧ UserReady form t ∧
        SLow ⟨aluLab pub pubMem,I⟩ s t := by
  obtain ⟨R, ⟨inst⟩⟩ := Core.Export.realCarrier
  have nb (z : BitVec 2048) : NoBti (inputZ z).regs := by
    intro s hs
    have hz : (inputZ z).regs.PSTATE.BTYPE = 0#2 := mappedAlu.1.2.2.1
    simp [btiFault, hs, hz]
  refine ⟨inferInstance, id, FormsStepVectorLogicalReg.step_Eor,
    [.field .FeatureImpl], fun _ => True, fun s => Simd.view s.regs = Simd.view start.regs,
    List.mem_singleton_self _, fun _ _ h => h, fun _ h => h, Simd.view start.regs,
    fun _ h => h, R, inst, ⟨1, 1, 2, 0⟩, fun _ _ h => h, Simd.traps_of_granted mappedGranted _ _ _,
    0, inputZ 0, inputZ 1, readyZ 0, readyZ 1,
    ⟨?_, rfl, rfl, fun _ _ => rfl, nb 0, nb 1⟩, rfl, rfl⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  rfl

export _root_.IsaWitness.Release.TwoRun (vectorWord_eor)

/-- Accessible 8B instance. The invariant fixes the control view and halt bit only. -/
theorem vectorWordInput : ∃ (I : State → Prop) (real : Type), Exists fun [SailReal real] =>
    ∃ (pub : List Loc) (_ : Nat → Prop) (R : State → Prop) (x : Fields) (v : Simd.View),
      Simd.Granted v ∧ Loc.field .FeatureImpl ∈ pub ∧ Loc.field ._PC ∈ pub ∧ SInvOccIndep I ∧
      (∀ s, I s → I { s with regs := Register.SEE.set form.seeIndex s.regs }) ∧
      (∀ z s, I s → I { s with regs := IsaWitness.Forms.Impl.SimdReg.updateZ (dst x) z s.regs }) ∧
      (∀ s, I s → Simd.view s.regs = v) ∧ (∀ s, I s → haltedAt s.regs = false) ∧
      (∃ s, I s ∧ R s) ∧
      ∀ s, R s → UserReady form s ∧ s.regs.PSTATE.BTYPE = 0#2 := by
  obtain ⟨real, ⟨inst⟩⟩ := Core.Export.realCarrier
  refine ⟨fun s => Simd.view s.regs = Simd.view start.regs ∧ haltedAt s.regs = false, real, inst,
    [.field .FeatureImpl, .field ._PC], fun _ => True, fun s => s = start,
    ⟨0, 1, 2, 0⟩, Simd.view start.regs, mappedGranted, by simp, by simp, fun _ _ h => h,
    fun _ h => h, fun _ _ h => h, fun _ h => h.1, fun _ h => h.2,
    ⟨start, ⟨rfl, (aluBase_stepInv 0).halt _ mappedAlu.1⟩, rfl⟩, ?_⟩
  rintro _ rfl
  exact ⟨(aluBase_stepInv 0).ready (by decide) rfl mappedAlu.1 mappedAlu.2, mappedAlu.1.2.2.1⟩

end IsaWitness.Release.Export.InstructionFacts.TwoRun
