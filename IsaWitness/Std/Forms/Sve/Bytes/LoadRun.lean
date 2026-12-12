/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Load
import all IsaWitness.Std.Forms.Sve.Bytes.Load
import IsaWitness.Std.Forms.Sve.Bytes.WalkRun
import IsaWitness.Std.Forms.Sve.Bytes.Active
import IsaWitness.Std.Forms.Sve.Bytes.Length
import IsaWitness.Std.Forms.Sve.Fill.Run
public import IsaWitness.Std.Forms.Sve.Write.VectorRun
import IsaWitness.Std.Kit.UserView.ReadOk
import all IsaWitness.Std.Kit.Core.SuccessFrame.Defs
import all IsaWitness.Std.Kit.RangeFold.Defs
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Base.Memory.Call

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open SimdLength ReadyBtiStep

private theorem extend_run (v : BitVec 8) (s : State) : Extend v 8 true s = .ok v s := by
  simp [Extend, Sail.BitVec.length, Sail.BitVec.zeroExtend, ArmFull.assert, PreSail.assert, bind,
    EStateM.bind, pure, EStateM.pure]

theorem load_run {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl)
    (s : State) (cfg : ExecutionConfig s.regs) (len : (vl : Int) = lengthAt s.regs)
    (bound : lanes * 8 ≤ vl) (bits : lanes ≤ p) :
    modelLoad mask zt lanes addr acc data result s = (load mask zt lanes addr acc data result).run s := by
  unfold modelLoad load
  refine walk_run lanes (fun t => ExecutionConfig t.regs ∧ (vl : Int) = lengthAt t.regs)
    (modelLoadStep mask addr acc) _
    (fun b => Z_set zt.val vl (Sail.BitVec.castWidth b.2)) _ ?_ ?_ (data,result) s ⟨cfg,len⟩
  · intro b t ht
    rw [Sail.BitVec.castWidth_eq]
    exact Write.writeZ_run zt _ t ht.1 ht.2
  intro i hi b m k ih t ht
  obtain ⟨v, z⟩ := b
  have lim := Nat.le_trans (Nat.mul_le_mul_right 8 hi) bound
  have small : (i+1) * Sail.Int.toNatChecked (Int.ediv (8 : Nat) 8) ≤ p := by
    rw [show Sail.Int.toNatChecked (Int.ediv (8 : Nat) 8) = 1 by decide, Nat.mul_one]
    omega
  have active := active_run mask 8 i t (by decide) small
  change ActivePredicateElement mask i 8 t = .ok (Mask.active mask 8 i) t at active
  cases h : Mask.active mask 8 i <;>
    simp only [modelLoadStep, loadStep, bind, EStateM.bind, active, h, Bool.false_eq_true,
      ite_false, ite_true, pure, EStateM.pure, Functor.map, EStateM.map,
      Sail.BitVec.castWidth_eq, Prog.run_call, Call.run, Mem.Call.run]
  · simp only [Fill.put_run i _ z t lim]
    exact ih _ t ht
  cases hmem : Mem_read (addr i) 1 acc t with
  | error => rfl
  | ok byte u =>
    have c := UserView.execConfig_of_readCfg (UserView.memRead_readCfg _ _ _ t byte u hmem) ht.1
    have size := read_length (addr i) acc t byte u hmem
    simp only [extend_run, Fill.put_run i _ z u lim]
    exact ih _ u ⟨c, ht.2.trans size.symm⟩

end IsaWitness.Std.Forms.Sve.Bytes
end
