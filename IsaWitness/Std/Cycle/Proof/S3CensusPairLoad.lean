/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3CensusPairBase
public import IsaWitness.Std.Cycle.Proof.S3CallArgsLoopKit
public import IsaWitness.Std.Cycle.Proof.S3CensusQ
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Arch.LoadStore.Pair.Defs
public import IsaWitness.Std.Arch.LoadStore.PairDecode.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3CallArgsAuto IsaWitness.Std.Cycle.Proof.S3CallArgsLoop
namespace IsaWitness.Std.Cycle.Proof.S3CensusPair
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
set_option autoImplicit false
variable {G : Regs → Prop}

private theorem rp {s : State} {z : Nat} (hz : z = 32 ∨ z = 64) (v : BitVec 64)
    (tc : Bool) (seed : AccessDescriptor) :
    ExcArgsOK s (.mem (.readP v (pbytes2 z) (accGPR0 .MemOp_LOAD false false tc seed s.regs) true)) := by
  rcases hz with rfl | rfl <;> ca_red <;> ca_mem

private theorem rd {s : State} {z : Nat} (hz : z = 32 ∨ z = 64) (v : BitVec 64)
    (tc : Bool) (seed : AccessDescriptor) :
    ExcArgsOK s (.mem (.read v (pbytes z) (accGPR0 .MemOp_LOAD false false tc seed s.regs))) := by
  rcases hz with rfl | rfl <;> ca_red <;> ca_mem

public theorem load {z : Nat} (hz : z = 32 ∨ z = 64) (sign : Bool) (n t t2 : BitVec 5)
    (off : BitVec 64) (post w u unk tc : Bool) :
    (pairLoadProg z sign n t t2 off post w u unk tc).CallArgs ExcArgsOK G := by
  unfold pairLoadProg accGPRProg
  refine .bump (.bump (.bump (.choose fun seed => .skip (.peek fun acc => base n fun a => ?_))))
  refine .test (.call ?_ (fun _ => .bump (.skip (.bump (.peek fun _ => setEnd ..)))))
    (.call ?_ fun _ => .call ?_ fun _ => setEnd ..)
  · intro s hs
    rw [← hs.1.2]
    exact rp hz _ _ _
  · intro s hs
    rw [← hs.1.2]
    exact rd hz _ _ _
  · rintro s ⟨p, q, hp, ok, eq⟩
    have hf := S3CallsQ.okAcc_of ok eq (by trivial)
    have e : inR p.regs = inR s.regs := by
      unfold inR
      rw [hf.1, hf.2.1, hf.2.2]
    refine excArgs_read_transfer (a := a) ?_ e
    rw [← hp.1.2]
    exact rd hz _ _ _

private theorem overlap (b ov : Bool) {k : Bool → Prog}
    (h : ∀ u, (k u).CallArgs ExcArgsOK G) :
    (ldpOverlap b ov k).CallArgs ExcArgsOK G := by
  unfold ldpOverlap
  split
  · refine .choose fun v => ?_
    split
    · exact ca_eod _ .raise
    · exact ca_eod _ .raise
    · exact ca_eod _ (h true)
  · exact ca_eod _ (h false)

/-- Both overlap checks may end decoding before the load. Otherwise the continuation
covers every permitted choice of unknown data and writeback. -/
public theorem loadOverlap (b wbOv regOv wb : Bool) {k : Bool → Bool → Bool → Prog}
    (h : ∀ r u w, (k r u w).CallArgs ExcArgsOK G) :
    (pairOverlapLD b wbOv regOv wb k).CallArgs ExcArgsOK G := by
  unfold pairOverlapLD
  split
  · refine .choose fun _ => ?_
    split
    · exact ca_eod _ .raise
    · exact ca_eod _ .raise
    · exact overlap _ _ fun _ => h _ _ _
    · exact overlap _ _ fun _ => h _ _ _
  · exact overlap _ _ fun _ => h _ _ _

end IsaWitness.Std.Cycle.Proof.S3CensusPair
