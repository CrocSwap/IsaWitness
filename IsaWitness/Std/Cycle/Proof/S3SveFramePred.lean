/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Kit.UserView.Liftable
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

/-- Predicate writes are local to successful retirement. This does not change takenLocs. -/
@[expose] public def regDataLocs : List Loc := (List.finRange 16).map Loc.p ++ s3DataLocs

private theorem orig_mem : ∀ l ∈ s3DataLocs, l ∈ regDataLocs :=
  fun _ h => List.mem_append_right _ h

private theorem p_mem (d : Fin 16) : Loc.p d ∈ regDataLocs :=
  List.mem_append_left _ (List.mem_map.mpr ⟨d,List.mem_finRange d,rfl⟩)

private theorem wide_eod (b : Bool) {p : Prog} (h : p.Writes regDataLocs) :
    (EodCases.eodW b p).Writes regDataLocs := by
  cases b
  · exact h
  · exact .test (.call fun _ => h) h

/-- The census facts independent of the inventory constructor and its SEE index. -/
@[expose] public def RegFrame (p : Prog) : Prop :=
  p.Writes regDataLocs ∧ p.ViewQuiet Exception.Iesb.entryReadLocs ∧ p.Raises seeFreeKinds

public theorem reg_frame_cases {F : Type} {body : Bool → F → Prog} (h : ∀ b x, RegFrame (body b x))
    (see : Int) (c : Case F) (hc : c ∈ EodCases.cases body see [])
    (real : Type) [SailReal real] (x : F) : RegFrame (c.prog real x) := by
  have each (b : Bool) : RegFrame (BtiStep.decodePrefix see [] (body b x)) :=
    ⟨.setRegs (fun l hl => orig_mem l (S3WritesFine.see_sub l hl)) (h b x).1,
     vq_setRegs (by intro l hl; simp only [BtiStep.seeFootprint, List.mem_singleton] at hl; subst hl; decide)
       (h b x).2.1, .setRegs (h b x).2.2⟩
  rcases List.mem_cons.1 hc with rfl | tail
  · exact each false
  · obtain rfl := List.mem_singleton.mp tail
    exact each true

public theorem reg_frame_control : ControlClosed RegFrame :=
  ⟨fun h k => ⟨.test h.1 k.1, .test h.2.1 k.2.1, .test h.2.2 k.2.2⟩,
    fun h => ⟨.bump h.1, .bump h.2.1, .bump h.2.2⟩⟩

public theorem reg_frame_gate (b : Bool) {p : Prog} (h : RegFrame p) :
    RegFrame (SimdAccess.testRegs Cntb.available (EodCases.eodW b (SveAccess.checkSVE p)) (EodCases.eodW b Cntb.undef)) := by
  have enterV : ∀ kind code target, Prog.ViewQuiet Exception.Iesb.entryReadLocs
      (SveAccess.enterTrap kind code target) := by
    intro kind code target
    unfold SveAccess.enterTrap
    exact .choose fun _ => .choose fun _ => .choose fun _ => .call fun _ => .done
  have next := SveAccess.checkSVE_closed reg_frame_control
    (fun k c t => ⟨Prog.Writes.mono orig_mem (S3WritesFine.vEnter k c t), enterV k c t, cntd_enter k c t⟩)
    (fun t => ⟨Prog.Writes.mono orig_mem (S3WritesFine.vFP t), vq_fpTrap t, S3SeeRaisesSimd.raises_fpTrap t⟩)
    ⟨.raise, .raise, cntd_undef⟩ h
  have eod {k : Prog} (a : RegFrame k) : RegFrame (EodCases.eodW b k) :=
    ⟨wide_eod b a.1, vq_eod b a.2.1, cntd_eod b a.2.2⟩
  exact reg_frame_control.test (eod next) (eod ⟨.raise, .raise, cntd_undef⟩)

private theorem setup {p : Prog} (h : RegFrame p) :
    RegFrame (testRegs streaming (SimdLength.lengthSetup true p) (SimdLength.lengthSetup false p)) :=
  reg_frame_control.test (lengthSetup reg_frame_control true h) (lengthSetup reg_frame_control false h)

private theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ v, RegFrame (k v)) :
    RegFrame (.peek f k) := ⟨.peek fun v => (h v).1, .peek fun v => (h v).2.1, .peek fun v => (h v).2.2⟩

private theorem vlGuard (b : Bool) {k : Nat → Prog} (h : ∀ vl, RegFrame (k vl)) :
    RegFrame (withVL fun vl => gate b (EodCases.eodW b (SveAccess.checkSVE (k vl)))) :=
  setup (peek (fun v => reg_frame_gate b (h v)))

private theorem bits {n site : Nat} {k : BitVec n → Prog} (h : ∀ v, RegFrame (k v)) :
    RegFrame (.choose site (.bits n) k) := ⟨.choose fun v => (h v).1, .choose fun v => (h v).2.1, .choose fun v => (h v).2.2⟩


private theorem pred {n : Nat} (pd : Fin 16) (v : BitVec n) : RegFrame (Write.writeP pd v) := by
  apply setup
  refine ⟨.choose (fun _ => .setRegs ?_ .done), .choose (fun _ => vq_late .done .done),
    .choose (fun _ => .setRegs .done)⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  exact p_mem _

private theorem latePred {n : Nat} (pd : Fin 16) (v : BitVec n) :
    (Write.writeP pd v).Calls [] ∧ (Write.writeP pd v).Raises [.undefined,.see,.unpredictable] := by
  let P := fun p : Prog => p.Calls [] ∧ p.Raises [.undefined,.see,.unpredictable]
  have C : ControlClosed P :=
    ⟨fun h k => ⟨.test h.1 k.1,.test h.2 k.2⟩, fun h => ⟨.bump h.1,.bump h.2⟩⟩
  have last : P (Write.storeP pd v) :=
    ⟨.choose fun _ => .setRegs .done, .choose fun _ => .setRegs .done⟩
  exact C.test (lengthSetup C true last) (lengthSetup C false last)

private theorem commit {p : Nat} (pd : Fin 16) (w : Nat) (result : BitVec p) :
    RegFrame (Whilelo.commit pd w result) := by
  have h := pred pd result
  have t := latePred pd result
  exact ⟨.setRegs (fun l hl => orig_mem l (by obtain rfl := List.mem_singleton.mp hl; decide)) h.1,
    vq_late t.1 t.2, .setRegs h.2.2⟩

private theorem skipped {p : Prog} {ks : Regs → List Nat} (h : RegFrame p) : RegFrame (.skip ks p) :=
  ⟨.skip h.1, .skip h.2.1, .skip h.2.2⟩

private theorem ptrue (b : Bool) (x : Ptrue.Fields) : RegFrame (Ptrue.body b x) := by
  unfold Ptrue.body
  apply vlGuard
  intro vl
  apply setup
  apply reg_frame_control.bump
  apply bits
  exact fun _ => pred _ _

private theorem whilelo (b : Bool) (x : Whilelo.Fields) : RegFrame (Whilelo.body b x) := by
  unfold Whilelo.body
  apply vlGuard
  intro vl
  apply peek
  intro a
  apply peek
  intro v
  apply bits
  intro init
  exact skipped (commit _ _ _)

public theorem ptrue_frame (see : Int) (c : Case Ptrue.Fields)
    (hc : c ∈ EodCases.cases Ptrue.body see []) (real : Type) [SailReal real] (x : Ptrue.Fields) : RegFrame (c.prog real x) :=
  reg_frame_cases ptrue see c hc real x

public theorem whilelo_frame (see : Int) (c : Case Whilelo.Fields)
    (hc : c ∈ EodCases.cases Whilelo.body see []) (real : Type) [SailReal real] (x : Whilelo.Fields) : RegFrame (c.prog real x) :=
  reg_frame_cases whilelo see c hc real x

end IsaWitness.Std.Cycle.Proof.Sve
