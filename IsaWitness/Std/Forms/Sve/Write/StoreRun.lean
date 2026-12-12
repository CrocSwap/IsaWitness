/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Write.Store
import all IsaWitness.Std.Forms.Sve.Write.Predicate
import all IsaWitness.Std.Forms.Sve.Write.Store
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

theorem storeP_run {n : Nat} (i : Fin 16) (v : BitVec n) (vl : Int) (s t : State)
    (hvl : CurrentVL_read () s = .ok vl t)
    (hw : (n : Int) = Int.ediv (Sail.Int.toNatChecked vl) 8) :
    P_set i.val n v s = (storeP i v).run t := by
  have hi : (i.val : Int) ≤ 31 := by omega
  have hi' : (i.val : Int) < 16 := by omega
  simp [P_set, hvl, ← hw, storeP, predicateValue, updateP, ConstrainUnpredictableBool, hi, hi',
    ArmFull.assert, PreSail.assert, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
    PreSail.writeReg_apply, occLabel_run, Prog.run_choose, Prog.run_setRegs, Undef.run,
    undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
    EStateM.get, bumpState, i.isLt, vectorUpdateP, Functions.MAX_PL,
    Sail.BitVec.castWidth_eq, Sail.BitVec.zeroExtend, sail_ite_apply]
  cases oracleChoiceSource.chooseAt .bool (nextLabel 514 t) t.choiceState <;> rfl

open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength

theorem writeP_run {n : Nat} (i : Fin 16) (v : BitVec n) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (hw : (n : Int) = Int.ediv (Sail.Int.toNatChecked (lengthAt s.regs)) 8) :
    P_set i.val n v s = (writeP i v).run s := by
  have h := currentLength_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0 cfg.implementationParameters
  rw [storeP_run i v _ _ _ h hw]
  cases hs : streaming s.regs <;> simp [writeP, testRegs, hs, lengthSetup_run]

end IsaWitness.Std.Forms.Sve.Write
end
