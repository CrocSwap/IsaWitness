/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3CensusPairStore
public import IsaWitness.Std.Forms.LoadStore.Pair.Stnp
import all IsaWitness.Std.Forms.LoadStore.Pair.Stnp
public import IsaWitness.Std.Cycle.Proof.S3CallArgsLoopKit
public import IsaWitness.Std.Cycle.Proof.S3CensusQ
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
public import IsaWitness.Std.Arch.LoadStore.Pair.Defs

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.Cycle.Proof IsaWitness.Std.Cycle.Proof.S3CallArgsAuto IsaWitness.Std.Cycle.Proof.S3CallArgsLoop
namespace IsaWitness.Std.Cycle.Proof.S3CensusPair
set_option maxHeartbeats 1500000
set_option maxRecDepth 16384
set_option autoImplicit false
variable {G : Regs → Prop}
open IsaWitness.Std.Forms.LoadStore.Stnp

private theorem storeNA {z : Nat} (hz : z = 32 ∨ z = 64) (n t t2 : BitVec 5)
    (off : BitVec 64) (unk tc : Bool) :
    (pairStoreNAProg z n t t2 off unk tc).CallArgs ExcArgsOK G := by
  unfold pairStoreNAProg accGPRProg
  refine .bump (.bump (.bump (.choose fun seed => .skip (.peek fun acc => base n fun a => ?_))))
  refine dataAt _ _ _ fun _ => dataAt _ _ _ fun _ => ?_
  refine .call ?_ fun _ => .call ?_ fun _ => .test (.setRegs .done) .done
  · intro s hs
    rw [← hs.2]
    exact wr hz _ _ _ _ _
  · rintro s ⟨p, q, hp, ok, eq⟩
    have hf := S3CallsQ.okAcc_of ok eq (by trivial)
    have e : inR p.regs = inR s.regs := by
      unfold inR
      rw [hf.1, hf.2.1, hf.2.2]
    refine excArgs_write_transfer (a := a) (x := 0) ?_ e
    rw [← hp.2]
    exact wr hz _ _ _ _ _

private theorem body (b : Bool) (x : Fields) : (D b x).CallArgs ExcArgsOK G := by
  have hz : dsz x = 32 ∨ dsz x = 64 := by unfold dsz; split <;> simp
  unfold D ldpOverlap
  simp only [Bool.false_eq_true, ↓reduceIte]
  exact ca_eod _ (storeNA hz _ _ _ _ _ _)

public theorem qx_LoadStore_Stnp : ∀ c ∈ (IsaWitness.Std.Forms.LoadStore.Stnp.witness).spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs PartTakenQ (fun _ => True)
    := by
  intro c hc real _ x
  apply callArgs_partTakenQ
  cases_head hc
  repeat' (rcases hc with _ | ⟨_, hc⟩)
  · exact .setRegs (body false x)
  · exact .setRegs (body true x)
end IsaWitness.Std.Cycle.Proof.S3CensusPair
