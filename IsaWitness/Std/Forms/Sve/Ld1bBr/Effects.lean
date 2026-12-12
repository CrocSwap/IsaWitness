/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ld1bBr.Body
public import IsaWitness.Std.Forms.Sve.Ld1bBr.Choices
import IsaWitness.Std.Forms.Sve.Bytes.LoopEffects
import IsaWitness.Std.Forms.Sve.Bytes.GateEffects
import all IsaWitness.Std.Forms.Sve.Bytes.Effect
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Choices
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Body
import all IsaWitness.Std.Forms.Sve.Ld1bBr.Fields
import all IsaWitness.Std.Forms.Sve.Length.Defs
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.Forms.Sve.Ld1bBr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std Bytes
set_option autoImplicit false

private theorem validFinish (x : Fields) (vl : Nat) : effects true choices (finish x vl) := by
  unfold finish
  refine effects.choose (by decide) fun b => effects.sized fun mask =>
    effects.choose (by decide) fun init => effects.choose (by decide) fun data =>
      effects.choose (by decide) fun off => ?_
  unfold access
  apply effects.descriptor _ _ (by decide)
  intro d
  have ok (ptr : BitVec 64 × BitVec 64) : effects true choices (transfer x mask init data d ptr) :=
    effects.load_ok _ _ _ _ _ _ _ (by decide)
  exact effects.base _ _ (by decide) (ok (b,off)) (effects.peek fun ptr =>
    effects.peek fun v => ok (ptr,v))

private theorem validBody (bti : Bool) (x : Fields) : effects true choices (body bti x) := by
  unfold body withVL
  refine effects.setup (effects.peek fun vl => ?_)
  split
  · have bad : effects true choices undefinedBody := ⟨.raise,.raise,.raise⟩
    exact effects.closed.test (effects.validEod bti bad) (effects.validEod bti bad)
  · exact effects.guarded (by decide) (by decide) (by decide) bti (validFinish x vl)

theorem ld1bBrCaseEffects (see : Int) (c : Case Fields) (member : c ∈ EodCases.cases body see [])
    (real : Type) [SailReal real] (x : Fields) :
    (c.prog real x).Writes loadWrites ∧ (c.prog real x).Calls (calls true) ∧
      (c.prog real x).ChoiceSites choices := by
  rcases List.mem_cons.1 member with rfl | later
  · exact effects.decodePrefix see (validBody false x)
  · obtain rfl := List.mem_singleton.mp later
    exact effects.decodePrefix see (validBody true x)

end IsaWitness.Std.Forms.Sve.Ld1bBr
end
