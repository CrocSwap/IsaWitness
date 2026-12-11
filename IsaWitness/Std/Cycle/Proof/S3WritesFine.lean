module
public import IsaWitness.Std.Cycle.Proof.S3Exact
public import IsaWitness.Std.Kit.UserView.EffectsAuto
public import IsaWitness.Std.Kit.UserView.SimdEffectsAuto
public import IsaWitness.Std.Forms.Sve.Bundle
public import IsaWitness.Std.Kit.SveAccess.Control
import all IsaWitness.Std.Kit.UserView.SimdEffectsAuto
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Forms.Sve.Cntd
public import IsaWitness.Std.Forms.VectorArithmetic.IntegerReciprocalForms
import all IsaWitness.Std.Cycle.Proof.S3Exact

/-! S3 (c): the last three write censuses (recursive lane loop; SVE CNTD), against `s3DataLocs`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
namespace IsaWitness.Std.Cycle.Proof.S3WritesFine
set_option maxHeartbeats 4000000

private theorem z_mem (d : Fin 32) : Loc.z d ∈ s3DataLocs := by
  simp [s3DataLocs, List.mem_append, List.mem_map, List.mem_finRange]

section Cntd
open IsaWitness.Std.Forms.Sve.Cntd SimdAccess IsaWitness.Std.UserView.SimdEffectsAuto SimdControlFacts

private def V (p : Prog) : Prop := p.Writes s3DataLocs

private theorem closedV : ControlClosed V := ⟨fun h k => .test h k, fun h => .bump h⟩

private theorem vEnter (kind : Exception) (code : BitVec 25) (target : BitVec 2) : V (SveAccess.enterTrap kind code target) := by
  unfold V SveAccess.enterTrap; simd_effects_auto

private theorem vFP (target : BitVec 2) : V (fpTrap target) := by
  unfold V fpTrap; simd_effects_auto

private theorem vUndef : V undef := .raise

private theorem vFinish (x : Fields) : V (SveCount.finish x.imm4 x.pattern x.rd) := by
  have last : V (GprResult.prog [1743] x.rd (SveCount.countValue x.imm4 x.pattern)) := by
    unfold V GprResult.prog; simd_effects_auto
  exact closedV.test (SimdControlFacts.lengthSetup closedV true last) (SimdControlFacts.lengthSetup closedV false last)

private theorem vEod (bti : Bool) {p : Prog} (h : V p) : V (EodCases.eodW bti p) := by
  cases bti
  · exact h
  · exact closedV.test (.call fun _ => h) h

private theorem vBody (bti : Bool) (x : Fields) : V (body bti x) :=
  closedV.test (vEod bti (SveAccess.checkSVE_closed closedV vEnter vFP vUndef (vFinish x))) (vEod bti vUndef)

private theorem see_sub : ∀ l ∈ BtiStep.seeFootprint, l ∈ s3DataLocs := by decide +kernel

public theorem w_Cntd : ∀ c ∈ (IsaWitness.Std.Forms.Sve.Cntd.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Writes s3DataLocs := by
  intro c member real _ x
  change c ∈ EodCases.cases body form.seeIndex [] at member
  have each (bti : Bool) : V (BtiStep.decodePrefix form.seeIndex [] (body bti x)) :=
    .setRegs see_sub (vBody bti x)
  rcases List.mem_cons.1 member with rfl | later
  · exact each false
  · obtain rfl := List.mem_singleton.mp later
    exact each true
end Cntd

public section
theorem w_Urecpe : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Urecpe.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Writes s3DataLocs := by
  simd_effects_cases <;> exact Forms.VectorArithmetic.IntegerReciprocalVector.loop_writes _ _ _ _ _ (z_mem _)
theorem w_Ursqrte : ∀ c ∈ (IsaWitness.Std.Forms.VectorArithmetic.Ursqrte.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).Writes s3DataLocs := by
  simd_effects_cases <;> exact Forms.VectorArithmetic.IntegerReciprocalVector.loop_writes _ _ _ _ _ (z_mem _)
end
end IsaWitness.Std.Cycle.Proof.S3WritesFine
