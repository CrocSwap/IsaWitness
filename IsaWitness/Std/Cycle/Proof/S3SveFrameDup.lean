/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3SveFrameCntb
public import IsaWitness.Std.Forms.Sve.Cntb.Effects
public import IsaWitness.Std.Forms.Sve.Dup.Effects
public import IsaWitness.Std.Forms.Sve.Ptrue.Effects
public import IsaWitness.Std.Forms.Sve.Whilelo.Effects
import all IsaWitness.Std.Forms.Sve.Cntb.Defs
import all IsaWitness.Std.Forms.Sve.Cntb.FinishDefs
import all IsaWitness.Std.Forms.Sve.Dup.Body
import all IsaWitness.Std.Forms.Sve.Ptrue.Body
import all IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Kit.SimdReg
public import IsaWitness.Std.Cycle.Proof.S3WritesFine
public import IsaWitness.Std.Cycle.Proof.S3HeavyCntd
public import IsaWitness.Std.Cycle.Proof.S3ViewSve
public import IsaWitness.Std.Cycle.Proof.S3ViewTS
import all IsaWitness.Std.Cycle.Proof.S3HeavyCntd
import all IsaWitness.Std.Cycle.Proof.S3WritesFine
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.GprResult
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
open IsaWitness.Std.SimdAccess
private theorem setup {p : Prog} (h : Frame p) :
    Frame (testRegs streaming (SimdLength.lengthSetup true p) (SimdLength.lengthSetup false p)) :=
  frame_control.test (lengthSetup frame_control true h) (lengthSetup frame_control false h)

private theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ v, Frame (k v)) :
    Frame (.peek f k) := ⟨.peek fun v => (h v).1, .peek fun v => (h v).2.1, .peek fun v => (h v).2.2⟩

private theorem vlGuard (b : Bool) {k : Nat → Prog} (h : ∀ vl, Frame (k vl)) :
    Frame (withVL fun vl => gate b (EodCases.eodW b (SveAccess.checkSVE (k vl)))) :=
  setup (peek (fun v => frame_gate b (h v)))

private theorem bits {n site : Nat} {k : BitVec n → Prog} (h : ∀ v, Frame (k v)) :
    Frame (.choose site (.bits n) k) := ⟨.choose fun v => (h v).1, .choose fun v => (h v).2.1, .choose fun v => (h v).2.2⟩

private theorem dup (b : Bool) (x : Dup.Fields) : Frame (Dup.body b x) := by
  unfold Dup.body
  apply vlGuard
  intro vl
  unfold Dup.finish
  apply frame_control.bump
  apply peek
  intro v
  apply bits
  intro init
  apply setup
  refine ⟨.choose (fun _ => .setRegs ?_ .done), .choose (fun _ => vq_late .done .done),
    .choose (fun _ => .setRegs .done)⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  exact S3WritesFine.z_mem _

public theorem dup_frame (see : Int) (c : Case Dup.Fields)
    (hc : c ∈ EodCases.cases Dup.body see []) (real : Type) [SailReal real] (x : Dup.Fields) : Frame (c.prog real x) :=
  frame_cases dup see c hc real x

end IsaWitness.Std.Cycle.Proof.Sve
