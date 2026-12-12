/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3WithWriteV2
public import IsaWitness.Std.Cycle.Proof.S3GapStoreArgs
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
public import IsaWitness.Std.Forms.SimdFpOrdered
public import IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Forms.SimdFpOrdered
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.SimdAccess IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Cycle.Proof.Stlur
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

variable {u : State} {n : Nat} {a : AccessDescriptor} {v : BitVec (n * 8)} {va : BitVec 64}

/-- Every previously admitted write remains admitted. -/
public theorem old_write (h : PartTakenQ u (.mem (.write va n a v))) :
    WriteArgsV2 u.regs.PSTATE.EL (security0 u.regs) (tmeFlag u.regs) n a := by
  obtain ⟨w,e,s,t,x,f,g,l,j,b,y,r,k,c,d,o⟩ := h
  exact ⟨w,e,s,t,x,f,g,l,j,b,y,r,k,c,d,fun ho => .inl (o ho)⟩

/-- Within V2, the precise difference from V1 is the SIMD release case. -/
public theorem delta (va : BitVec 64) (v : BitVec (n * 8))
    (h : WriteArgsV2 u.regs.PSTATE.EL (security0 u.regs) (tmeFlag u.regs) n a) :
    ¬ PartTakenQ u (.mem (.write va n a v)) ↔ SimdRelease a := by
  obtain ⟨w,e,s,t,x,f,g,l,j,b,y,r,k,c,d,o⟩ := h
  constructor
  · intro notOld
    by_cases z : (a.acqsc || a.acqpc || a.relsc) = true
    · rcases o z with gpr | simd
      · exact (notOld ⟨w,e,s,t,x,f,g,l,j,b,y,r,k,c,d,fun _ => gpr⟩).elim
      · exact simd
    · exact (notOld ⟨w,e,s,t,x,f,g,l,j,b,y,r,k,c,d,fun p => (z p).elim⟩).elim
  · intro rel old
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,ord⟩ := old
    have gpr := ord (by rw [rel.2.1]; exact Bool.or_true _)
    cases rel.1.symm.trans gpr

public theorem writeQV2_of {W : Footprint} {sX : State} (hI : ExecInvW W sX u)
    (h : WriteArgsV2 u.regs.PSTATE.EL (security0 u.regs) (tmeFlag u.regs) n a) :
    WriteQV2 n a := by
  obtain ⟨w,e,s,t,x,flags⟩ := h
  obtain ⟨el,ns,tx⟩ := accFixed_of_execInvW hI e s x
  exact ⟨w,el,ns,t,tx,flags⟩

/-- The actual descriptor passes the revised gate at every width. -/
public theorem release_admitted (u : State) (seed : AccessDescriptor) (tag : Bool)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) :
    WriteArgsV2 u.regs.PSTATE.EL (security0 u.regs) (tmeFlag u.regs) n
      (markASIMDAcqRel .MemOp_STORE (accASIMD0 .MemOp_STORE false tag seed u.regs)) := by
  exact ⟨width, .inl rfl, .inl rfl, .inr rfl, .inl rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, fun h => (Bool.noConfusion h), fun _ =>
      .inr ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end IsaWitness.Std.Cycle.Proof.Stlur
