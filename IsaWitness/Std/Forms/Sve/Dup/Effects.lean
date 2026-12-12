/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Dup.Body
public import IsaWitness.Std.Forms.Sve.Dup.Footprint
import all IsaWitness.Std.Forms.Sve.Dup.Body
import all IsaWitness.Std.Forms.Sve.Dup.Footprint
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
public import IsaWitness.Std.Kit.SveAccess.Control
public import IsaWitness.Std.Kit.UserView.Liftable
import all IsaWitness.Std.Kit.UserView.SimdEffectsAuto
import all IsaWitness.Std.Kit.SimdControlFacts
import all IsaWitness.Std.Kit.EodCases
import all IsaWitness.Std.Model.BtiStep

public section
namespace IsaWitness.Std.Forms.Sve.Dup
open Sail ArmFull IsaWitness.Std IsaWitness.Std.UserView SimdAccess
open IsaWitness.Std.UserView.SimdEffectsAuto SimdControlFacts
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 2500000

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

private theorem validUndef : ValidEffects undefinedBody :=
  ⟨.raise, .raise, .raise⟩

private theorem setup {p : Prog} (h : ValidEffects p) :
    ValidEffects (testRegs streaming (SimdLength.lengthSetup true p) (SimdLength.lengthSetup false p)) :=
  closed.test (SimdControlFacts.lengthSetup closed true h) (SimdControlFacts.lengthSetup closed false h)

private theorem choose {α : Type} {site : Nat} {u : Undef α} {k : α → Prog}
    (member : site ∈ choices) (h : ∀ v, ValidEffects (k v)) : ValidEffects (.choose site u k) :=
  ⟨.choose fun v => (h v).1, .choose fun v => (h v).2.1, .choose member fun v => (h v).2.2⟩

private theorem validFinish (zd : Fin 32) (vl w : Nat) (rn : BitVec 5) :
    ValidEffects (finish zd vl w rn) := by
  have tail (v : BitVec 64) : ValidEffects (Prog.choose 5407 (.bits vl) fun init =>
      Write.writeZ zd (Fill.fill (Sail.Int.toNatChecked (Int.ediv vl w)) (fun _ => element w v) init)) := by
    apply choose (by decide)
    intro init
    apply setup
    unfold SimdReg.store SimdReg.storeWith
    apply choose (by decide)
    intro z
    exact ⟨.setRegs (by intro l hl; simp only [List.mem_singleton] at hl; simp [hl, writes, vectors]) .done,
      .setRegs .done, .setRegs .done⟩
  unfold finish
  apply closed.bump
  exact ⟨.peek fun v => (tail v).1, .peek fun v => (tail v).2.1, .peek fun v => (tail v).2.2⟩

private theorem validEod (bti : Bool) {p : Prog} (h : ValidEffects p) : ValidEffects (EodCases.eodW bti p) := by
  cases bti
  · exact h
  · apply closed.test _ h
    exact ⟨.call (fun _ => h.1), .call (by intro; simp [calls, Call.kind, Exc.kind]) (fun _ => h.2.1),
      .call (fun _ => h.2.2)⟩

private theorem validBody (bti : Bool) (x : Fields) : ValidEffects (body bti x) := by
  have next (vl : Nat) : ValidEffects (gate bti (EodCases.eodW bti (SveAccess.checkSVE
      (finish (destination x) vl (width x) x.rn)))) := closed.test
    (validEod bti (SveAccess.checkSVE_closed closed validEnter validFP validUndef
      (validFinish (destination x) vl (width x) x.rn))) (validEod bti validUndef)
  unfold body withVL
  apply setup
  exact ⟨.peek fun v => (next v).1, .peek fun v => (next v).2.1, .peek fun v => (next v).2.2⟩

theorem dupCaseEffects (see : Int) (c : Case Fields) (member : c ∈ EodCases.cases body see [])
    (real : Type) [SailReal real] (x : Fields) :
    (c.prog real x).Writes writes ∧ (c.prog real x).Calls calls ∧
      (c.prog real x).ChoiceSites choices := by
  have each (bti : Bool) : ValidEffects (BtiStep.decodePrefix see [] (body bti x)) := by
    have h := validBody bti x
    exact ⟨.setRegs (by intro l hl; simpa [BtiStep.seeFootprint, writes] using (Or.inr hl :
      l ∈ vectors ∨ l ∈ [Loc.bInt .SEE])) h.1, .setRegs h.2.1, .setRegs h.2.2⟩
  rcases List.mem_cons.1 member with rfl | later
  · exact each false
  · obtain rfl := List.mem_singleton.mp later
    exact each true

end IsaWitness.Std.Forms.Sve.Dup
end
