/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Forms.Sve.Write.Vector
import all IsaWitness.Std.Kit.SimdReg
import all IsaWitness.Std.Kit.SimdReg.Defs
import all IsaWitness.Std.Base.Schema.Defs
import IsaWitness.Std.Model.EndOfDecode
public import IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Kit.SimdLengthQuery

public section
namespace IsaWitness.Std.Forms.Sve.Write
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.SimdReg

private theorem fullWidth {n : Nat} (old : BitVec 2048) (v : BitVec n) (z : Bool) :
    updatedZValue old v n z =
      if z then v.zeroExtend 2048
      else Sail.BitVec.castWidth (Sail.BitVec.updateSubrange old
        (Sail.Int.toNatChecked ((n : Int) - 1)) 0 (Sail.BitVec.castWidth v)) := by
  have checked : Sail.Int.toNatChecked (n : Int) = n := by
    unfold Sail.Int.toNatChecked
    rw [ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast]
  unfold updatedZValue
  rw [checked]
  simp

theorem storeZ_run {n : Nat} (i : Fin 32) (v : BitVec n) (s t : State)
    (hvl : CurrentVL_read () s = .ok (n : Int) t) :
    Z_set i.val n v s = (store i (fun _ => v) n).run t := by
  have hi : (i.val : Int) ≤ 31 := by omega
  simp [Z_set, hvl, store, storeWith, fullWidth, updateZ, ConstrainUnpredictableBool, hi,
    ArmFull.assert, PreSail.assert, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
    PreSail.writeReg_apply, occLabel_run, Prog.run_choose, Prog.run_setRegs, Undef.run,
    undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
    EStateM.get, bumpState, i.isLt, vectorUpdate_eq, Functions.MAX_VL,
    Sail.BitVec.castWidth_eq, Sail.BitVec.zeroExtend, sail_ite_apply]
  cases oracleChoiceSource.chooseAt .bool (nextLabel 514 t) t.choiceState <;> rfl

theorem writeZ_run {n : Nat} (i : Fin 32) (v : BitVec n) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (hw : (n : Int) = lengthAt s.regs) :
    Z_set i.val n v s = (writeZ i v).run s := by
  have h := currentLength_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0 cfg.implementationParameters
  rw [← hw] at h
  rw [storeZ_run i v _ _ h]
  cases hs : streaming s.regs <;> simp [writeZ, testRegs, hs, lengthSetup_run]

end IsaWitness.Std.Forms.Sve.Write
end
