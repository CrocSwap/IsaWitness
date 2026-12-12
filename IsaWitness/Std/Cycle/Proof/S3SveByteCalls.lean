/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3SveCallKit
public import IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBi.Fields
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
public import IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Fields
public import IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Body
import all IsaWitness.Std.Forms.Sve.St1bBi.Fields
public import IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Body
import all IsaWitness.Std.Forms.Sve.St1bBr.Fields

/- Adapted from lane-a3 D266 (732cb04ca) for the additive registry. -/
public section
namespace IsaWitness.Std.Cycle.Proof.SveBytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Forms.Sve
set_option autoImplicit false

open Forms.Sve.Ld1bBi

private theorem validFinishLd1bBi (x : Fields) (vl : Nat) (G : Regs → Prop) :
    (finish x vl).CallArgs @CensusQV3 G := by
  unfold finish
  refine .choose fun b => sized fun mask =>
    .choose fun init => .choose fun data => ?_
  unfold access
  apply descriptor _ _
  intro d
  have ok (ptr : BitVec 64) : (transfer x mask init data d ptr).CallArgs @CensusQV3
      (matchesOp .MemOp_LOAD d) := by
    unfold transfer
    exact load mask (zt x) _ _ d data init
  exact select _ _ (ok b) (peek ok)

private theorem validBodyLd1bBi (bti : Bool) (x : Fields) (G : Regs → Prop) :
    (body bti x).CallArgs @CensusQV3 G := by
  unfold body withVL
  refine setup (peek fun vl => ?_)
  exact guarded bti (validFinishLd1bBi x vl) _

theorem ld1bBiCallArgs (see : Int) (c : Case Fields)
    (member : c ∈ EodCases.cases body see []) (real : Type) [SailReal real] (x : Fields)
    (G : Regs → Prop) : (c.prog real x).CallArgs @CensusQV3 G := by
  rcases List.mem_cons.1 member with rfl | later
  · exact .setRegs (validBodyLd1bBi false x _)
  · obtain rfl := List.mem_singleton.mp later
    exact .setRegs (validBodyLd1bBi true x _)

end IsaWitness.Std.Cycle.Proof.SveBytes
end

public section
namespace IsaWitness.Std.Cycle.Proof.SveBytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Forms.Sve
set_option autoImplicit false

open Forms.Sve.Ld1bBr

private theorem validFinishLd1bBr (x : Fields) (vl : Nat) (G : Regs → Prop) :
    (finish x vl).CallArgs @CensusQV3 G := by
  unfold finish
  refine .choose fun b => sized fun mask =>
    .choose fun init => .choose fun data =>
      .choose fun off => ?_
  unfold access
  apply descriptor _ _
  intro d
  have ok (ptr : BitVec 64 × BitVec 64) : (transfer x mask init data d ptr).CallArgs @CensusQV3
      (matchesOp .MemOp_LOAD d) := by
    unfold transfer
    exact load mask (zt x) _ _ d data init
  exact select _ _ (ok (b,off)) (peek fun ptr =>
    peek fun v => ok (ptr,v))

private theorem validBodyLd1bBr (bti : Bool) (x : Fields) (G : Regs → Prop) :
    (body bti x).CallArgs @CensusQV3 G := by
  unfold body withVL
  refine setup (peek fun vl => ?_)
  split
  · exact .test (eod bti (fun _ => .raise) _) (eod bti (fun _ => .raise) _)
  · exact guarded bti (validFinishLd1bBr x vl) _

theorem ld1bBrCallArgs (see : Int) (c : Case Fields)
    (member : c ∈ EodCases.cases body see []) (real : Type) [SailReal real] (x : Fields)
    (G : Regs → Prop) : (c.prog real x).CallArgs @CensusQV3 G := by
  rcases List.mem_cons.1 member with rfl | later
  · exact .setRegs (validBodyLd1bBr false x _)
  · obtain rfl := List.mem_singleton.mp later
    exact .setRegs (validBodyLd1bBr true x _)

end IsaWitness.Std.Cycle.Proof.SveBytes
end

public section
namespace IsaWitness.Std.Cycle.Proof.SveBytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Forms.Sve
set_option autoImplicit false

open Forms.Sve.St1bBi

private theorem validFinishSt1bBi (x : Fields) (vl : Nat) (G : Regs → Prop) :
    (finish x vl).CallArgs @CensusQV3 G := by
  unfold finish
  refine .choose fun b => sized fun mask =>
    .choose fun init => ?_
  unfold access
  apply descriptor _ _
  intro d
  have ok (ptr : BitVec 64) (src : BitVec vl) : (transfer x mask d ptr src).CallArgs @CensusQV3
      (matchesOp .MemOp_STORE d) := by
    unfold transfer
    exact store mask src _ _ _ d
  exact select _ _ (ok b init)
    (peek fun ptr => sized (ok ptr))

private theorem validBodySt1bBi (bti : Bool) (x : Fields) (G : Regs → Prop) :
    (body bti x).CallArgs @CensusQV3 G := by
  unfold body withVL
  refine setup (peek fun vl => ?_)
  exact guarded bti (validFinishSt1bBi x vl) _

theorem st1bBiCallArgs (see : Int) (c : Case Fields)
    (member : c ∈ EodCases.cases body see []) (real : Type) [SailReal real] (x : Fields)
    (G : Regs → Prop) : (c.prog real x).CallArgs @CensusQV3 G := by
  rcases List.mem_cons.1 member with rfl | later
  · exact .setRegs (validBodySt1bBi false x _)
  · obtain rfl := List.mem_singleton.mp later
    exact .setRegs (validBodySt1bBi true x _)

end IsaWitness.Std.Cycle.Proof.SveBytes
end

public section
namespace IsaWitness.Std.Cycle.Proof.SveBytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Forms.Sve
set_option autoImplicit false

open Forms.Sve.St1bBr

private theorem validFinishSt1bBr (x : Fields) (vl : Nat) (G : Regs → Prop) :
    (finish x vl).CallArgs @CensusQV3 G := by
  unfold finish
  refine .choose fun b => sized fun mask =>
    .choose fun off => .choose fun init => ?_
  unfold access
  apply descriptor _ _
  intro d
  have ok (ptr : BitVec 64 × BitVec 64) (src : BitVec vl) : (transfer x mask d ptr src).CallArgs @CensusQV3
      (matchesOp .MemOp_STORE d) := by
    unfold transfer
    exact store mask src _ _ _ d
  exact select _ _ (ok (b,off) init) (peek fun ptr =>
    peek fun v => sized (ok (ptr,v)))

private theorem validBodySt1bBr (bti : Bool) (x : Fields) (G : Regs → Prop) :
    (body bti x).CallArgs @CensusQV3 G := by
  unfold body withVL
  refine setup (peek fun vl => ?_)
  split
  · exact .test (eod bti (fun _ => .raise) _) (eod bti (fun _ => .raise) _)
  · exact guarded bti (validFinishSt1bBr x vl) _

theorem st1bBrCallArgs (see : Int) (c : Case Fields)
    (member : c ∈ EodCases.cases body see []) (real : Type) [SailReal real] (x : Fields)
    (G : Regs → Prop) : (c.prog real x).CallArgs @CensusQV3 G := by
  rcases List.mem_cons.1 member with rfl | later
  · exact .setRegs (validBodySt1bBr false x _)
  · obtain rfl := List.mem_singleton.mp later
    exact .setRegs (validBodySt1bBr true x _)

end IsaWitness.Std.Cycle.Proof.SveBytes
end
