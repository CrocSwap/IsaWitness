/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Whilelo.Commit
import all IsaWitness.Std.Forms.Sve.Whilelo.Model
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Forms.Sve.Whilelo.Loop
import IsaWitness.Std.Forms.Sve.Whilelo.LoopRun
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Run.Defs
import all IsaWitness.Std.Model.BtiStep.Defs
import IsaWitness.Std.Base.Draw
import IsaWitness.Std.Model.EndOfDecode

public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open SimdAccess SimdLength

theorem tail_run {r : Nat} (pd : Fin 16) (p n lanes w : Nat) (lhs rhs : BitVec r)
    (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (hp : (p : Int) = Int.ediv (Sail.Int.toNatChecked (lengthAt s.regs)) 8)
    (hn : n = p) (hw : (w : Int) ∈ [8,16,32,64])
    (bound : lanes * Sail.Int.toNatChecked (Int.ediv w 8) ≤ p) :
    modelTail pd p n lanes w lhs rhs s =
      (Prog.choose 5232 (.bits p) fun init =>
        .skip (fun _ => List.replicate lanes 5233)
          (commit pd w (generate lanes (Sail.Int.toNatChecked (Int.ediv w 8)) lhs rhs init))).run s := by
  subst n
  let t := bumpState 5232 s
  let u := BtiStep.bumpsState (List.replicate lanes 5233) t
  have same : u.regs = s.regs := BtiStep.bumpsState_regs _ _
  obtain ⟨init, hv⟩ := undef_pure (.bits p) trivial (nextLabel 5232 s) t
  simp only [Undef.run, t] at hv
  have h := commit_run pd p w (generate lanes (Sail.Int.toNatChecked (Int.ediv w 8)) lhs rhs init)
    u (same.symm ▸ cfg) (by rw [same]; exact hp) hw
  simp only [modelTail, Prog.run_choose, Undef.run, Prog.run_skip, bind, EStateM.bind, occLabel_run,
    Functor.map, EStateM.map, hv, Sail.BitVec.castWidth_eq, loop_run _ _ _ _ _ _ bound]
  exact h

end IsaWitness.Std.Forms.Sve.Whilelo
end
