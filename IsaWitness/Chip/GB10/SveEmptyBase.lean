/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Base
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Model.BtiStep
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw

public section
namespace IsaWitness.Chip.GB10
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.LdstKit IsaWitness.Std.Forms.Sve.Bytes
set_option autoImplicit false

private theorem pass_run (p : Prog) (s : State) (h : spBad s.regs = false) :
    (spCheckProg p).run s =
      p.run (skipState (regime0Sites s.regs ++ [667]) (bumpState 1352 s)) := by
  rw [spCheckProg, Prog.run_bump, Prog.run_skip, Prog.run_test]
  have pass : spBad (skipState (regime0Sites (bumpState 1352 s).regs ++ [667])
      (bumpState 1352 s)).regs = false := by
    exact (congrArg spBad (BtiStep.bumpsState_regs _ (bumpState 1352 s))).trans h
  rw [pass, ite_eq_right (by decide)]
  rfl

/-- No active lane reads a base. Checking an aligned SP consumes draws but
leaves the register file, memory and event log intact. -/
theorem sve_empty_base (rn : BitVec 5) (idle fetch : Prog) (s : State)
    (ok : rn.toNat ≠ 31 ∨ spBad s.regs = false) :
    ∃ t : State, t.regs = s.regs ∧ t.mem = s.mem ∧ t.events = s.events ∧
      (selectBase rn false idle fetch).run s = idle.run t := by
  by_cases sp : rn.toNat = 31
  · have aligned := ok.resolve_left (fun h => h sp)
    let a := bumpState 514 s
    obtain ⟨check, took⟩ := undef_pure .bool trivial (nextLabel 514 s) a
    simp only [selectBase, Bool.not_false, ite_true, sp, beq_self_eq_true]
    rw [Prog.run_choose, took]
    cases check
    · exact ⟨a, rfl, rfl, rfl, rfl⟩
    · let ks := regime0Sites a.regs ++ [667]
      let t := skipState ks (bumpState 1352 a)
      have same : t.regs = s.regs := BtiStep.bumpsState_regs _ _
      have frame (ls : List Nat) (u : State) :
          (skipState ls u).mem = u.mem ∧ (skipState ls u).events = u.events := by
        induction ls generalizing u with
        | nil => exact ⟨rfl,rfl⟩
        | cons l ls ih => exact ih (bumpState l u)
      have h := frame ks (bumpState 1352 a)
      refine ⟨t, same, h.1, h.2, ?_⟩
      exact pass_run idle a aligned
  · exact ⟨s, rfl, rfl, rfl, by simp [selectBase, sp]⟩

end IsaWitness.Chip.GB10
end
