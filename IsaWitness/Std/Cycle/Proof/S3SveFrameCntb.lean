/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3WritesFine
public import IsaWitness.Std.Cycle.Proof.S3HeavyCntd
public import IsaWitness.Std.Cycle.Proof.S3ViewSve
public import IsaWitness.Std.Cycle.Proof.S3ViewTS
public import IsaWitness.Std.Forms.Sve.Cntb.Effects
import all IsaWitness.Std.Cycle.Proof.S3HeavyCntd
import all IsaWitness.Std.Cycle.Proof.S3WritesFine
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.GprResult
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Kit.SimdControlFacts

import all IsaWitness.Std.Kit.UserView.SimdEffectsAuto
open IsaWitness.Std.UserView.SimdEffectsAuto IsaWitness.Std.Cycle.Proof.S3SeeRaisesSimd IsaWitness.Std.Cycle.Proof.S3SeeRaisesMore
open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Forms.Sve IsaWitness.Std.SimdControlFacts
open IsaWitness.Std.Cycle.Proof.S3ViewAuto IsaWitness.Std.Cycle.Proof.S3SeeRaises
namespace IsaWitness.Std.Cycle.Proof.Sve
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

/-- The census facts independent of the inventory constructor and its SEE index. -/
@[expose] public def Frame (p : Prog) : Prop :=
  p.Writes s3DataLocs ∧ p.ViewQuiet Exception.Iesb.entryReadLocs ∧ p.Raises seeFreeKinds

public theorem frame_cases {F : Type} {body : Bool → F → Prog} (h : ∀ b x, Frame (body b x))
    (see : Int) (c : Case F) (hc : c ∈ EodCases.cases body see [])
    (real : Type) [SailReal real] (x : F) : Frame (c.prog real x) := by
  have each (b : Bool) : Frame (BtiStep.decodePrefix see [] (body b x)) :=
    ⟨.setRegs S3WritesFine.see_sub (h b x).1,
     vq_setRegs (by intro l hl; simp only [BtiStep.seeFootprint, List.mem_singleton] at hl; subst hl; decide)
       (h b x).2.1, .setRegs (h b x).2.2⟩
  rcases List.mem_cons.1 hc with rfl | tail
  · exact each false
  · obtain rfl := List.mem_singleton.mp tail
    exact each true

public theorem frame_control : ControlClosed Frame :=
  ⟨fun h k => ⟨.test h.1 k.1, .test h.2.1 k.2.1, .test h.2.2 k.2.2⟩,
    fun h => ⟨.bump h.1, .bump h.2.1, .bump h.2.2⟩⟩

public theorem frame_gate (b : Bool) {p : Prog} (h : Frame p) :
    Frame (SimdAccess.testRegs Cntb.available (EodCases.eodW b (SveAccess.checkSVE p)) (EodCases.eodW b Cntb.undef)) := by
  have enterV : ∀ kind code target, Prog.ViewQuiet Exception.Iesb.entryReadLocs
      (SveAccess.enterTrap kind code target) := by
    intro kind code target
    unfold SveAccess.enterTrap
    exact .choose fun _ => .choose fun _ => .choose fun _ => .call fun _ => .done
  have next := SveAccess.checkSVE_closed frame_control
    (fun k c t => ⟨S3WritesFine.vEnter k c t, enterV k c t, cntd_enter k c t⟩)
    (fun t => ⟨S3WritesFine.vFP t, vq_fpTrap t, S3SeeRaisesSimd.raises_fpTrap t⟩)
    ⟨.raise, .raise, cntd_undef⟩ h
  have eod {k : Prog} (a : Frame k) : Frame (EodCases.eodW b k) :=
    ⟨S3WritesFine.vEod b a.1, vq_eod b a.2.1, cntd_eod b a.2.2⟩
  exact frame_control.test (eod next) (eod ⟨.raise, .raise, cntd_undef⟩)

public theorem cntb_frame (see : Int) (c : Case Cntb.Fields) (hc : c ∈ EodCases.cases Cntb.body see [])
    (real : Type) [SailReal real] (x : Cntb.Fields) : Frame (c.prog real x) := by
  refine frame_cases ?_ see c hc real x
  intro b y
  apply frame_gate b (p := Cntb.finish y.imm4 y.pattern y.rd)
  have last : Frame (GprResult.prog [1743] y.rd (Cntb.countValue y.imm4 y.pattern)) := by
    unfold Frame GprResult.prog
    refine ⟨?_, ?_, ?_⟩
    · simd_effects_auto
    · repeat' view_step
    · repeat' (first | srk_kont | srk_kind | srf_step_g | ssimd_rk_step | (intro _) | split | contradiction | srk_delta)
  exact frame_control.test (lengthSetup frame_control true last) (lengthSetup frame_control false last)

end IsaWitness.Std.Cycle.Proof.Sve
