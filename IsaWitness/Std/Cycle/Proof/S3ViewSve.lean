/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.Std.Cycle.Proof.S3ViewAuto
public import IsaWitness.Std.Forms.Sve.CntdEffects
public import IsaWitness.Std.Forms.Sve.Bundle
import all IsaWitness.Std.Kit.UserView.SimdEffectsAuto
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep

/-! S3 (c): entry-read quietness for `CNTD`, composed like `Sve.Cntd.cntdCaseEffects`. -/

public section
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView SimdAccess
open IsaWitness.Std.Cycle.Proof.S3ViewAuto

namespace IsaWitness.Std.Cycle.Proof.S3View
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

local notation "VQ" => Prog.ViewQuiet IsaWitness.Std.Exception.Iesb.entryReadLocs

theorem v_Sve_Cntd : ∀ c ∈ (IsaWitness.Std.Forms.Sve.Cntd.witness).spec.cases, ∀ (real : Type) [SailReal real] x,
    (c.prog real x).ViewQuiet Exception.Iesb.entryReadLocs := by
  intro c member real _ x
  change c ∈ EodCases.cases Forms.Sve.Cntd.body Forms.Sve.Cntd.form.seeIndex [] at member
  have enterV : ∀ kind code target, VQ (SveAccess.enterTrap kind code target) := by
    intro kind code target
    unfold SveAccess.enterTrap
    exact .choose fun _ => .choose fun _ => .choose fun _ => .call fun _ => .done
  have last : VQ (GprResult.prog [1743] x.rd (SveCount.countValue x.imm4 x.pattern)) := by
    unfold GprResult.prog
    repeat' view_step
  have fin : VQ (SveCount.finish x.imm4 x.pattern x.rd) :=
    Prog.ViewQuiet.test (vq_lengthSetup true last) (vq_lengthSetup false last)
  have body (bti : Bool) : VQ (Forms.Sve.Cntd.body bti x) :=
    .test (vq_eod bti (SveAccess.checkSVE_closed vq_closed enterV vq_fpTrap .raise fin)) (vq_eod bti .raise)
  have each (bti : Bool) :
      VQ (BtiStep.decodePrefix Forms.Sve.Cntd.form.seeIndex [] (Forms.Sve.Cntd.body bti x)) :=
    vq_setRegs (by intro l hl; simp only [BtiStep.seeFootprint, List.mem_singleton] at hl; subst hl; decide)
      (body bti)
  rcases List.mem_cons.1 member with rfl | later
  · exact each false
  · obtain rfl := List.mem_singleton.mp later
    exact each true

end IsaWitness.Std.Cycle.Proof.S3View
end

#print axioms IsaWitness.Std.Cycle.Proof.S3View.v_Sve_Cntd
