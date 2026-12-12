/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.S3CensusWriteV2
public import IsaWitness.Std.Cycle.Proof.S3CensusQ
import all IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Forms.SimdFpOrdered
import all IsaWitness.Std.Model.SimdAccess.Defs
import all IsaWitness.Std.Kit.LoadStore.SIMDFP.Defs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.SimdAccess IsaWitness.Std.Mem IsaWitness.Std.LdstKit
open IsaWitness.Std.Cycle.Proof.S3CallArgsAuto
namespace IsaWitness.Std.Cycle.Proof
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
set_option autoImplicit false
local notation "Q₂" => (WithWriteV2 @PartTakenQ Mem.security0 Mem.tmeFlag)
variable {G : Regs → Prop} {p : Prog}

private theorem liftExc (h : p.CallArgs ExcArgsOK G) : p.CallArgs Q₂ G :=
  Prog.CallArgs.monoQD partTakenQ_writeV2 (callArgs_partTakenQ h)

private theorem el3 (h : p.CallArgs Q₂ (fun _ => True)) : (checkEL3 p).CallArgs Q₂ G := by
  have k := liftExc (ca_checkEL3 (G := G) (p := .done) .done)
  unfold checkEL3 testRegs at k ⊢
  rw [Prog.CallArgs] at k
  exact .test k.1 (ca_mono _ (fun _ _ => trivial) h)

private theorem cptr (h : p.CallArgs Q₂ (fun _ => True)) : (checkCptr p).CallArgs Q₂ G := by
  unfold checkCptr
  apply ca_askEL2
  intro b
  cases b
  · exact el3 h
  · refine .test (.bump (.test ?_ (el3 h))) (.test ?_ (el3 h))
    all_goals exact .call (fun _ g => .inl (.inr ⟨rfl, g.1.1.2⟩)) fun _ => .done

private theorem adv (h : p.CallArgs Q₂ (fun _ => True)) : (checkAdvSimd p).CallArgs Q₂ G := by
  have hs : (checkStreaming p).CallArgs Q₂ (fun _ => True) := by
    refine .test (ca_askFullA64 fun b => ?_) (ca_mono _ (fun _ _ => trivial) h)
    cases b
    · exact liftExc ca_streamingTrap
    · exact ca_mono _ (fun _ _ => trivial) h
  unfold checkAdvSimd checkFpen
  apply ca_askHost
  intro b
  cases b
  · exact .bump (.test (.call (fun _ _ => .inl (.inl rfl)) fun _ => .done) (cptr hs))
  · exact cptr hs

private theorem base (R : BitVec 5) {k : BitVec 64 → Prog}
    (h : ∀ a, (k a).CallArgs Q₂ G) : (baseProg R k).CallArgs Q₂ G := by
  unfold baseProg
  split
  · unfold spCheckProg
    refine .bump (.skip (.test (.call (fun _ _ => .inl trivial) ?_) ?_))
    · intro _
      refine .peek fun a => ca_mono _ ?_ (h a)
      rintro _ ⟨⟨_, _, _, ok, _⟩, _⟩
      exact (dead_sp ok).elim
    · exact .peek fun a => ca_mono _ (fun _ e => e.1.1) (h a)
  · exact .peek fun a => ca_mono _ (fun _ e => e.1) (h a)

private theorem vector (w : VectorTransferSize) (rn : BitVec 5) (rt : Fin 32) (off : BitVec 64) :
    (orderedVectorProg w false rn rt off).CallArgs Q₂ G := by
  refine adv (.bump (.bump (.choose fun seed => .skip (.peek fun a => base rn fun addr =>
    .peek fun v => .call ?_ fun _ => .test (.setRegs .done) .done))))
  intro s g
  have e := g.1.2
  subst a
  apply Stlur.release_admitted
  cases w <;> decide

open IsaWitness.Std.Forms.SimdFpOrdered
private theorem programV2 (x : Forms.SimdFpOrdered.Stlur.Fields) :
    (Forms.SimdFpOrdered.Stlur.program x).CallArgs Q₂ G := by
  unfold Forms.SimdFpOrdered.Stlur.program orderedProg
  split
  · exact .raise
  · exact vector ..

public theorem qx_SimdFpOrdered_StlurV2 :
    ∀ c ∈ (Forms.SimdFpOrdered.Stlur.witness).spec.cases,
      ∀ (real : Type) [SailReal real] x, (c.prog real x).CallArgs Q₂ (fun _ => True) := by
  intro c hc real _ x
  cases_head hc
  repeat' (rcases hc with _ | ⟨_, hc⟩)
  · exact .setRegs (programV2 x)
  · exact .setRegs (.test (.call (fun _ _ => .inl trivial) fun _ => programV2 x) (programV2 x))
end IsaWitness.Std.Cycle.Proof
