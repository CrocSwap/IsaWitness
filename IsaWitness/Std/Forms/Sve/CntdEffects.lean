/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Cntd
public import IsaWitness.Std.Kit.SveAccess.Control
public import IsaWitness.Std.Kit.UserView.Liftable
import all IsaWitness.Std.Kit.UserView.SimdEffectsAuto
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep

public section
namespace IsaWitness.Std.Forms.Sve.Cntd
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView SimdAccess
open IsaWitness.Std.UserView.SimdEffectsAuto SimdControlFacts
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

private def writes : List Loc := userLocs ++ [Loc.bInt .SEE]
private def calls : List CallKind := [.branchTargetException, .fpAccessTrap, .takeException]
private def choices : List Nat := [721, 137, 6]

private def ValidEffects (p : Prog) : Prop := p.Writes writes ∧ p.Calls calls ∧ p.ChoiceSites choices

private theorem closed : ControlClosed ValidEffects :=
  ⟨fun h k => ⟨.test h.1 k.1, .test h.2.1 k.2.1, .test h.2.2 k.2.2⟩,
   fun h => ⟨.bump h.1, .bump h.2.1, .bump h.2.2⟩⟩

private theorem validEnter (kind : Exception) (code : BitVec 25) (target : BitVec 2) :
    ValidEffects (SveAccess.enterTrap kind code target) := by
  unfold ValidEffects SveAccess.enterTrap
  refine ⟨?_, ?_, ?_⟩ <;> simd_effects_auto <;> simp [calls, Call.kind, Exc.kind]

private theorem validFP (target : BitVec 2) : ValidEffects (fpTrap target) := by
  unfold ValidEffects fpTrap
  refine ⟨?_, ?_, ?_⟩ <;> simd_effects_auto <;> simp [calls, Call.kind, Exc.kind]

private theorem validUndef : ValidEffects undef :=
  ⟨.raise, .raise, .raise⟩

private theorem validFinish (x : Fields) : ValidEffects (SveCount.finish x.imm4 x.pattern x.rd) := by
  have last : ValidEffects (GprResult.prog [1743] x.rd (SveCount.countValue x.imm4 x.pattern)) := by
    unfold ValidEffects GprResult.prog writes
    refine ⟨?_, ?_, ?_⟩ <;> simd_effects_auto <;> simp [calls, Call.kind, Exc.kind]
  exact closed.test (SimdControlFacts.lengthSetup closed true last) (SimdControlFacts.lengthSetup closed false last)

private theorem validEod (bti : Bool) {p : Prog} (h : ValidEffects p) : ValidEffects (EodCases.eodW bti p) := by
  cases bti
  · exact h
  · apply closed.test _ h
    exact ⟨.call (fun _ => h.1), .call (by intro; simp [calls, Call.kind, Exc.kind]) (fun _ => h.2.1),
      .call (fun _ => h.2.2)⟩

private theorem validBody (bti : Bool) (x : Fields) : ValidEffects (body bti x) :=
  closed.test (validEod bti (SveAccess.checkSVE_closed closed validEnter validFP validUndef (validFinish x)))
    (validEod bti validUndef)

theorem cntdCaseEffects (c : Case Fields) (member : c ∈ spec.cases)
    (real : Type) [SailReal real] (x : Fields) :
    (c.prog real x).Writes (userLocs ++ [Loc.bInt .SEE]) ∧
      (c.prog real x).Calls [.branchTargetException, .fpAccessTrap, .takeException] ∧
      (c.prog real x).ChoiceSites [721, 137, 6] := by
  change c ∈ EodCases.cases body form.seeIndex [] at member
  have each (bti : Bool) : ValidEffects (BtiStep.decodePrefix form.seeIndex [] (body bti x)) := by
    have h := validBody bti x
    exact ⟨.setRegs (by intro l hl; simpa [BtiStep.seeFootprint, writes] using (Or.inr hl :
      l ∈ userLocs ∨ l ∈ [Loc.bInt .SEE])) h.1, .setRegs h.2.1, .setRegs h.2.2⟩
  rcases List.mem_cons.1 member with rfl | later
  · exact each false
  · obtain rfl := List.mem_singleton.mp later
    exact each true

@[expose] noncomputable def effects : FormEffects spec where
  writes := userLocs ++ [Loc.bInt .SEE]
  writes_ok c h real _ x := (cntdCaseEffects c h real x).1
  calls := [.branchTargetException, .fpAccessTrap, .takeException]
  calls_ok c h real _ x := (cntdCaseEffects c h real x).2.1
  choices := [721, 137, 6]
  choices_ok c h real _ x := (cntdCaseEffects c h real x).2.2
  raises := true
  raises_ok := fun h => absurd h (by decide)

end IsaWitness.Std.Forms.Sve.Cntd
end
