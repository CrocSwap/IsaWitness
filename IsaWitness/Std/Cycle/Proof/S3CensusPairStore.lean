/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3CensusPairBase
public import IsaWitness.Std.Cycle.Proof.S3CallArgsLoopKit
public import IsaWitness.Std.Cycle.Proof.S3CensusQ
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Arch.LoadStore.Pair.Defs
public import IsaWitness.Std.Kit.LoadStore.WbDecode.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3CallArgsAuto IsaWitness.Std.Cycle.Proof.S3CallArgsLoop
namespace IsaWitness.Std.Cycle.Proof.S3CensusPair
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
set_option autoImplicit false
variable {G : Regs → Prop}

public theorem dataAt (z : Nat) (r : BitVec 5) (u : Bool) {k : BitVec z → Prog}
    (h : ∀ v, (k v).CallArgs ExcArgsOK G) : (storeDataProg z r u k).CallArgs ExcArgsOK G := by
  unfold storeDataProg
  split
  · exact .choose fun _ => h _
  · exact .peek fun _ => Prog.CallArgs.mono (fun _ e => e.1) (h _)

private theorem wp {s : State} {z : Nat} (hz : z = 32 ∨ z = 64) (v : BitVec 64)
    (tc : Bool) (seed : AccessDescriptor) (x : BitVec (pbytes2 z * 8)) :
    ExcArgsOK s (.mem (.writeP v (pbytes2 z) (accGPR0 .MemOp_STORE false false tc seed s.regs) true x)) := by
  rcases hz with rfl | rfl <;> ca_red <;> ca_mem

public theorem wr {s : State} {z : Nat} (hz : z = 32 ∨ z = 64) (v : BitVec 64)
    (nt tc : Bool) (seed : AccessDescriptor) (x : BitVec (pbytes z * 8)) :
    ExcArgsOK s (.mem (.write v (pbytes z) (accGPR0 .MemOp_STORE nt false tc seed s.regs) x)) := by
  rcases hz with rfl | rfl <;> ca_red <;> ca_mem

public theorem store {z : Nat} (hz : z = 32 ∨ z = 64) (n t t2 : BitVec 5)
    (off : BitVec 64) (post w u unk tc : Bool) :
    (pairStoreProg z n t t2 off post w u unk tc).CallArgs ExcArgsOK G := by
  unfold pairStoreProg accGPRProg
  refine .bump (.bump (.bump (.choose fun seed => .skip (.peek fun acc => base n fun a => ?_))))
  refine dataAt _ _ _ fun _ => dataAt _ _ _ fun _ => ?_
  refine .test (.bump (.bump (.skip (.bump (.peek fun _ => .call ?_ fun _ => wbEnd ..)))))
    (.call ?_ fun _ => .call ?_ fun _ => wbEnd ..)
  · intro s hs
    rw [← hs.1.1.2]
    exact wp hz _ _ _ _
  · intro s hs
    rw [← hs.1.2]
    exact wr hz _ _ _ _ _
  · rintro s ⟨p, q, hp, ok, eq⟩
    have hf := S3CallsQ.okAcc_of ok eq (by trivial)
    have e : inR p.regs = inR s.regs := by
      unfold inR
      rw [hf.1, hf.2.1, hf.2.2]
    refine excArgs_write_transfer (a := a) (x := 0) ?_ e
    rw [← hp.1.2]
    exact wr hz _ _ _ _ _

/-- Overlap may suppress the operation, raise an exception, or select unknown store data. -/
public theorem storeOverlap (b ov : Bool) {k : Bool → Prog}
    (h : ∀ u, (k u).CallArgs ExcArgsOK G) : (wbOverlapST b ov k).CallArgs ExcArgsOK G := by
  unfold wbOverlapST
  split
  · refine .choose fun _ => ?_
    split
    · exact ca_eod _ (h false)
    · exact ca_eod _ .raise
    · exact ca_eod _ .raise
    · exact ca_eod _ (h true)
  · exact ca_eod _ (h false)

end IsaWitness.Std.Cycle.Proof.S3CensusPair
