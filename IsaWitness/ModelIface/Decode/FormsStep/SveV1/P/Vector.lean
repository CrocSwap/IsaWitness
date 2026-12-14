/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Access
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.SimdReg
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.SimdReg

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Write
open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength IsaWitness.Std.SimdReg
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
variable [hZ : IsaWitness.ModelIface.ModelFacts.Kit.SimdReg.Facts]
variable [hGpr : IsaWitness.ModelIface.ModelFacts.Base.Regs.GPR.Facts]
variable [hReg : IsaWitness.ModelIface.ModelFacts.Model.Regime.Facts]
variable [hRun : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part0]
variable [hSimd : IsaWitness.ModelIface.ModelFacts.Model.SimdAccess.Facts]
variable [hAe : IsaWitness.ModelIface.ModelFacts.Model.AlwaysErr.Facts]
variable [hEnd : IsaWitness.ModelIface.ModelFacts.Model.EndOfDecode.Facts]
variable [hBti : IsaWitness.ModelIface.ModelFacts.Model.BtiStep.Facts]
variable [hRdy : IsaWitness.ModelIface.ModelFacts.Kit.ReadyBtiStep.Facts]
variable [hTrap : IsaWitness.ModelIface.ModelFacts.Kit.SveAccess.Trap.Facts]
variable [hLen : IsaWitness.ModelIface.ModelFacts.Kit.SimdLengthQuery.Facts]
variable [hGprRes : IsaWitness.ModelIface.ModelFacts.Kit.GprResult.Facts]
variable [hEod : IsaWitness.ModelIface.ModelFacts.Kit.EodCases.Facts]

variable [hProg : IsaWitness.ModelIface.ModelFacts.Model.Run.Facts.Part1]

def writeZ {n : Nat} (i : Fin 32) (v : BitVec n) : Prog :=
  let store := SimdReg.store i (fun _ => v) n
  testRegs streaming (lengthSetup true store) (lengthSetup false store)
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
    PreSail.writeReg_apply, hRun.occLabel_run, hProg.run_choose, hProg.run_setRegs, Undef.run,
    undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
    EStateM.get, bumpState, i.isLt, hZ.vectorUpdate_eq, Functions.MAX_VL,
    Sail.BitVec.castWidth_eq, Sail.BitVec.zeroExtend, sail_ite_apply_u]
  cases oracleChoiceSource.chooseAt .bool (nextLabel 514 t) t.choiceState <;> rfl

theorem writeZ_run {n : Nat} (i : Fin 32) (v : BitVec n) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (hw : (n : Int) = lengthAt s.regs) :
    Z_set i.val n v s = (writeZ i v).run s := by
  have h := hLen.currentLength_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0
      cfg.implementationParameters
  rw [← hw] at h
  rw [storeZ_run i v _ _ h]
  cases hs : streaming s.regs <;> simp [writeZ, testRegs, hProg.run_test, hs, hLen.lengthSetup_run]

end IsaWitness.Std.SveV1.Write
