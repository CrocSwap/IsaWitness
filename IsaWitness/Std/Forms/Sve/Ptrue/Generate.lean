/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Ptrue.Model
import all IsaWitness.Std.Forms.Sve.Ptrue.Model
import all IsaWitness.Std.Forms.Sve.Ptrue.FinishDefs
import IsaWitness.Std.Forms.Sve.Fill.Run
import all IsaWitness.Std.Kit.RangeFold.Defs
public import IsaWitness.Std.Forms.Sve.Write.StoreRun
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw
import IsaWitness.Std.Model.EndOfDecode

public section
namespace IsaWitness.Std.Forms.Sve.Ptrue
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false

theorem generate_run (pd : Fin 16) (n lanes size : Nat) (count : Int) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (hw : (n : Int) = Int.ediv (Sail.Int.toNatChecked (lengthAt s.regs)) 8)
    (bound : lanes * size ≤ n) :
    modelGenerate pd n lanes size count s = (generate pd n lanes size count).run s := by
  have checked : Sail.Int.toNatChecked (n : Int) = n := by
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]
  obtain ⟨v, hv⟩ := undef_pure (.bits n) trivial (nextLabel 5414 s) (bumpState 5414 s)
  have loop := Fill.fill_run lanes (pbit size count) v (bumpState 5414 s) bound
  simp only [Undef.run] at hv
  unfold modelGenerate
  rw [checked]
  simp only [generate, Prog.run_choose, Undef.run,
    bind, EStateM.bind, occLabel_run, Functor.map, EStateM.map, hv, Sail.BitVec.castWidth_eq]
  erw [loop]
  exact Write.writeP_run pd _ (bumpState 5414 s) cfg hw

end IsaWitness.Std.Forms.Sve.Ptrue
end
