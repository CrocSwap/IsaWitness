/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Chip.GB10.SveEmptyBase
import all IsaWitness.Chip.GB10.SveEmptyBase
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Schema.Defs

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false

theorem sve_active_base (rn : BitVec 5) (idle fetch : Prog) (s : State)
    (ok : rn.toNat ≠ 31 ∨ spBad s.regs = false) :
    ∃ t : State, t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events ∧
      (selectBase rn true idle fetch).run s = fetch.run t := by
  by_cases sp : rn.toNat = 31
  · have aligned := ok.resolve_left (fun h => h sp)
    have frame (ls : List Nat) (u : State) :
        (skipState ls u).mem = u.mem ∧ (skipState ls u).events = u.events := by
      induction ls generalizing u with
      | nil => exact ⟨rfl,rfl⟩
      | cons l ls ih => exact ih (bumpState l u)
    let ks := regime0Sites s.regs ++ [667]
    have h := frame ks (bumpState 1352 s)
    refine ⟨skipState ks (bumpState 1352 s), BtiStep.bumpsState_regs _ _, h.1, h.2, ?_⟩
    simp only [selectBase, Bool.not_true, Bool.false_eq_true, ite_false, sp, beq_self_eq_true, ite_true]
    exact pass_run fetch s aligned
  · exact ⟨s,rfl,rfl,rfl,by simp [selectBase, sp]⟩

end IsaWitness.Chip.GB10
end
