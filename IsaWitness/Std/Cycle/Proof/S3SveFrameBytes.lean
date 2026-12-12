/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3DrawsCntd
import all IsaWitness.Std.Cycle.Proof.S3DrawsCntd
public import IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
import all IsaWitness.Std.Kit.Memory.Defs.AccDescSVEAll
public import IsaWitness.Std.Forms.Sve.Bytes.Load
public import IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Bytes.Store
import all IsaWitness.Std.Forms.Sve.Bytes.Walk
import all IsaWitness.Std.Forms.Sve.Write.Vector
public import IsaWitness.Std.Forms.Sve.Bytes.Read
public import IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
public import IsaWitness.Std.Forms.Sve.Length.Gate
public import IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Forms.Sve.Length.Defs
public import IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Fields
public import IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Fields
public import IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
public import IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Fields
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

namespace ByteFrame
open S3Draws LdstKit Bytes
private def Good (p : Prog) := Frame p ∧ p.DrawsSafe
private theorem closed : ControlClosed Good :=
  ⟨fun h k => ⟨frame_control.test h.1 k.1, h.2,k.2⟩, fun h => ⟨frame_control.bump h.1,h.2⟩⟩
private theorem setup {p : Prog} (h : Good p) :
    Good (testRegs streaming (SimdLength.lengthSetup true p) (SimdLength.lengthSetup false p)) :=
  closed.test (lengthSetup closed true h) (lengthSetup closed false h)
private theorem undef (b : Bool) : Good (EodCases.eodW b undefinedBody) :=
  ⟨⟨S3WritesFine.vEod b (p := undefinedBody) .raise, vq_eod b .raise, cntd_eod b cntd_undef⟩, cntd_deod b cntd_dundef⟩
private theorem guarded (b : Bool) {p : Prog} (h : Good p) :
    Good (gate b (EodCases.eodW b (SveAccess.checkSVE p))) :=
  ⟨frame_gate b h.1, cntd_deod b (SveAccess.checkSVE_closed cntd_dclosed cntd_denter cntd_dfp cntd_dundef h.2),
    cntd_deod b cntd_dundef⟩
private theorem peek {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ v, Good (k v)) :
    Good (.peek f k) :=
  ⟨⟨.peek fun v => (h v).1.1,.peek fun v => (h v).1.2.1,.peek fun v => (h v).1.2.2⟩,fun v => (h v).2⟩
private theorem choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog}
    (hu : u.Safe) (h : ∀ v, Good (k v)) : Good (.choose site u k) :=
  ⟨⟨.choose fun v => (h v).1.1,.choose fun v => (h v).1.2.1,.choose fun v => (h v).1.2.2⟩,hu,fun v => (h v).2⟩
private theorem call {α : Type} {c : State → Call α} {k : α → Prog} (h : ∀ v, Good (k v)) :
    Good (.call c k) :=
  ⟨⟨.call fun v => (h v).1.1,.call fun v => (h v).1.2.1,.call fun v => (h v).1.2.2⟩,fun v => (h v).2⟩
private theorem skipped {p : Prog} {ks : Regs → List Nat} (h : Good p) : Good (.skip ks p) :=
  ⟨⟨.skip h.1.1,.skip h.1.2.1,.skip h.1.2.2⟩,h.2⟩
private theorem sized {α : Type} {f : Regs → α} {k : α → Prog} (h : ∀ v, Good (k v)) :
    Good (readSized f k) := setup (peek h)
private theorem descriptor (op : MemOp) (tag : Bool) {k : AccessDescriptor → Prog} (h : ∀ d, Good (k d)) :
    Good (Mem.accSVEProgV2 op false true tag k) := by
  unfold Mem.accSVEProgV2
  refine choose ?_ fun _ => skipped (peek h)
  intro _ _
  exact ⟨_,rfl⟩
private theorem aligned {p : Prog} (h : Good p) : Good (spCheckProg p) :=
  closed.bump (skipped (closed.test (call fun _ => h) h))
private theorem select (rn : BitVec 5) (active : Bool) {idle fetch : Prog}
    (a : Good idle) (b : Good fetch) : Good (selectBase rn active idle fetch) := by
  unfold selectBase
  split
  · split
    · exact choose trivial fun check => by split; exact aligned a; exact a
    · exact a
  · split
    · exact aligned b
    · exact b

private theorem writeZ {vl : Nat} (zt : Fin 32) (v : BitVec vl) : Good (Write.writeZ zt v) := by
  apply setup
  refine choose trivial fun _ => ⟨⟨.setRegs ?_ .done,vq_late .done .done,.setRegs .done⟩,trivial⟩
  intro l hl
  obtain rfl := List.mem_singleton.mp hl
  exact S3WritesFine.z_mem _
private theorem load {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (n : Nat)
    (addr : Int → BitVec 64) (d : AccessDescriptor) (data : BitVec 8) (init : BitVec vl) :
    Good (Bytes.load mask zt n addr d data init) := by
  unfold Bytes.load
  generalize (0 : Nat) = i
  generalize (data, init) = b
  induction n generalizing i b with
  | zero => exact writeZ _ _
  | succ n ih =>
    rw [Bytes.walk, Bytes.loadStep]
    split
    · exact call fun _ => ih (i+1) _
    · exact ih (i+1) _

private theorem store {p vl : Nat} (mask : BitVec p) (src : BitVec vl) (w n : Nat)
    (addr : Int → BitVec 64) (d : AccessDescriptor) :
    Good (Bytes.store mask src w n addr d) := by
  unfold Bytes.store
  generalize (0 : Nat) = i
  induction n generalizing i with
  | zero => exact ⟨⟨.done,.done,.done⟩,trivial⟩
  | succ n ih =>
    rw [Bytes.walk, Bytes.storeStep]
    split
    · exact call fun _ => ih (i+1)
    · exact ih (i+1)


private theorem cases_good {F : Type} {body : Bool → F → Prog} (h : ∀ b x, Good (body b x))
    (see : Int) (c : Case F) (hc : c ∈ EodCases.cases body see [])
    (real : Type) [SailReal real] (x : F) : Frame (c.prog real x) ∧ (c.prog real x).DrawsSafe := by
  refine ⟨frame_cases (fun b x => (h b x).1) see c hc real x,?_⟩
  rcases List.mem_cons.1 hc with rfl | tail
  · exact (h false x).2
  · obtain rfl := List.mem_singleton.mp tail
    exact (h true x).2

section
open Forms.Sve.Ld1bBi

private theorem validFinishLd1bBi (x : Fields) (vl : Nat) :
    Good (finish x vl) := by
  unfold finish
  refine choose trivial fun b => sized fun mask =>
    choose trivial fun init => choose trivial fun data => ?_
  unfold access
  apply descriptor _ _
  intro d
  have ok (ptr : BitVec 64) : Good (transfer x mask init data d ptr) := by
    unfold transfer
    exact load mask (zt x) _ _ d data init
  exact select _ _ (ok b) (peek ok)

private theorem validBodyLd1bBi (bti : Bool) (x : Fields) :
    Good (body bti x) := by
  unfold body withVL
  refine setup (peek fun vl => ?_)
  exact guarded bti (validFinishLd1bBi x vl)

end

section
open Forms.Sve.Ld1bBr

private theorem validFinishLd1bBr (x : Fields) (vl : Nat) :
    Good (finish x vl) := by
  unfold finish
  refine choose trivial fun b => sized fun mask =>
    choose trivial fun init => choose trivial fun data =>
      choose trivial fun off => ?_
  unfold access
  apply descriptor _ _
  intro d
  have ok (ptr : BitVec 64 × BitVec 64) : Good (transfer x mask init data d ptr) := by
    unfold transfer
    exact load mask (zt x) _ _ d data init
  exact select _ _ (ok (b,off)) (peek fun ptr =>
    peek fun v => ok (ptr,v))

private theorem validBodyLd1bBr (bti : Bool) (x : Fields) :
    Good (body bti x) := by
  unfold body withVL
  refine setup (peek fun vl => ?_)
  split
  · exact closed.test (undef bti) (undef bti)
  · exact guarded bti (validFinishLd1bBr x vl)

end

section
open Forms.Sve.St1bBi

private theorem validFinishSt1bBi (x : Fields) (vl : Nat) :
    Good (finish x vl) := by
  unfold finish
  refine choose trivial fun b => sized fun mask =>
    choose trivial fun init => ?_
  unfold access
  apply descriptor _ _
  intro d
  have ok (ptr : BitVec 64) (src : BitVec vl) : Good (transfer x mask d ptr src) := by
    unfold transfer
    exact store mask src _ _ _ d
  exact select _ _ (ok b init)
    (peek fun ptr => sized (ok ptr))

private theorem validBodySt1bBi (bti : Bool) (x : Fields) :
    Good (body bti x) := by
  unfold body withVL
  refine setup (peek fun vl => ?_)
  exact guarded bti (validFinishSt1bBi x vl)

end

section
open Forms.Sve.St1bBr

private theorem validFinishSt1bBr (x : Fields) (vl : Nat) :
    Good (finish x vl) := by
  unfold finish
  refine choose trivial fun b => sized fun mask =>
    choose trivial fun off => choose trivial fun init => ?_
  unfold access
  apply descriptor _ _
  intro d
  have ok (ptr : BitVec 64 × BitVec 64) (src : BitVec vl) : Good (transfer x mask d ptr src) := by
    unfold transfer
    exact store mask src _ _ _ d
  exact select _ _ (ok (b,off) init) (peek fun ptr =>
    peek fun v => sized (ok (ptr,v)))

private theorem validBodySt1bBr (bti : Bool) (x : Fields) :
    Good (body bti x) := by
  unfold body withVL
  refine setup (peek fun vl => ?_)
  split
  · exact closed.test (undef bti) (undef bti)
  · exact guarded bti (validFinishSt1bBr x vl)

end
end ByteFrame

public theorem ld1bBi_frame (see : Int) (c : Case Ld1bBi.Fields)
    (hc : c ∈ EodCases.cases Ld1bBi.body see []) (real : Type) [SailReal real] (x : Ld1bBi.Fields) :
    Frame (c.prog real x) ∧ (c.prog real x).DrawsSafe :=
  ByteFrame.cases_good ByteFrame.validBodyLd1bBi see c hc real x

public theorem ld1bBr_frame (see : Int) (c : Case Ld1bBr.Fields)
    (hc : c ∈ EodCases.cases Ld1bBr.body see []) (real : Type) [SailReal real] (x : Ld1bBr.Fields) :
    Frame (c.prog real x) ∧ (c.prog real x).DrawsSafe :=
  ByteFrame.cases_good ByteFrame.validBodyLd1bBr see c hc real x

public theorem st1bBi_frame (see : Int) (c : Case St1bBi.Fields)
    (hc : c ∈ EodCases.cases St1bBi.body see []) (real : Type) [SailReal real] (x : St1bBi.Fields) :
    Frame (c.prog real x) ∧ (c.prog real x).DrawsSafe :=
  ByteFrame.cases_good ByteFrame.validBodySt1bBi see c hc real x

public theorem st1bBr_frame (see : Int) (c : Case St1bBr.Fields)
    (hc : c ∈ EodCases.cases St1bBr.body see []) (real : Type) [SailReal real] (x : St1bBr.Fields) :
    Frame (c.prog real x) ∧ (c.prog real x).DrawsSafe :=
  ByteFrame.cases_good ByteFrame.validBodySt1bBr see c hc real x

end IsaWitness.Std.Cycle.Proof.Sve
