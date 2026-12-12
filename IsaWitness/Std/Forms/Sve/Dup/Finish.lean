/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Dup.Model
import all IsaWitness.Std.Forms.Sve.Dup.Model
import all IsaWitness.Std.Forms.Sve.Dup.Body
import IsaWitness.Std.Forms.Sve.Fill.Run
import all IsaWitness.Std.Kit.RangeFold.Defs
public import IsaWitness.Std.Forms.Sve.Write.VectorRun
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Base.Draw
import IsaWitness.Std.Model.EndOfDecode
import IsaWitness.Std.Base.Regs.SP
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Std.Forms.Sve.Dup
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess SimdLength
set_option autoImplicit false

private theorem source_run (rn : BitVec 5) (s : State) (el : s.regs.PSTATE.EL = 0#2) :
    source rn s = .ok (operand rn s.regs) s := by
  by_cases h : rn.toNat = 31
  · simp [source, operand, h, Regs.sp_read_el0 s el]
  · simp [source, operand, h, Regs.x_read64_total_spec _ _ rn.isLt]

private theorem fill_run (vl w : Nat) (v : BitVec 64) (init : BitVec vl) (s : State) :
    modelFill vl w v init s =
      .ok (Fill.fill (Sail.Int.toNatChecked (Int.ediv vl w)) (fun _ => element w v) init) s := by
  have bound : Sail.Int.toNatChecked (Int.ediv vl w) * w ≤ vl := by
    change Sail.Int.toNatChecked ((vl : Int) / w) * w ≤ vl
    rw [← Int.natCast_ediv]
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (Int.natCast_nonneg _), Int.toNat_natCast]
    exact Nat.div_mul_le_self _ _
  have h := Fill.fill_run _ (fun _ => element w v) init s bound
  unfold modelFill
  simp only [bind, EStateM.bind]
  erw [h]
  rfl

theorem finish_run (zd : Fin 32) (vl w : Nat) (rn : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (len : lengthAt s.regs = vl) :
    modelFinish zd vl w rn s = (finish zd vl w rn).run s := by
  have checked : Sail.Int.toNatChecked (vl : Int) = vl := by
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (Int.natCast_nonneg vl), Int.toNat_natCast]
  let t := bumpState 5406 s
  let u := bumpState 5407 t
  obtain ⟨_, hd⟩ := undef_pure (.bits 64) trivial (nextLabel 5406 s) t
  obtain ⟨init, hv⟩ := undef_pure (.bits vl) trivial (nextLabel 5407 t) u
  have hr := source_run rn t cfg.el0
  simp only [t, u, Undef.run] at hd hv hr
  unfold modelFinish
  rw [checked]
  simp only [finish, Prog.run_bump, Prog.run_peek, Prog.run_choose, Undef.run,
    bind, EStateM.bind, occLabel_run, Functor.map, EStateM.map, hd, hv, hr,
    Sail.BitVec.castWidth_eq, fill_run]
  exact Write.writeZ_run zd _ u cfg len.symm

end IsaWitness.Std.Forms.Sve.Dup
end
