/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Access
public import IsaWitness.ModelIface.Decode.Interface.SveV1.P.Predicate

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
namespace IsaWitness.Std.SveV1.Write
open SimdAccess SimdLength
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck
open IsaWitness.ModelIface.Decode.FormsStep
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

theorem updateP_frames (i : Fin 16) (value : BitVec 256) :
    Footprint.Frames [(.p i : Loc)] (updateP i value) := by
  intro r
  simp only [Footprint.restore, List.foldl, Loc.copy, updateP]
  congr 1
  apply Vector.ext
  intro n hn
  by_cases he : n = i.val <;> simp [he]

theorem vectorUpdateP (p : Vector (BitVec 256) 16) (i : Fin 16) (v : BitVec 256) :
    vectorUpdate p i.val v = p.set i v := by
  simp [vectorUpdate, Vector.set!, Array.setIfInBounds, Array.set]

def storeP {n : Nat} (i : Fin 16) (v : BitVec n) : Prog :=
  .choose 514 .bool fun zero =>
    .setRegs (fun _ r => updateP i (predicateValue r._P[i] v zero) r) [.p i]
      .done

def writeP {n : Nat} (i : Fin 16) (v : BitVec n) : Prog :=
  testRegs streaming (lengthSetup true (storeP i v)) (lengthSetup false (storeP i v))

theorem storeP_run {n : Nat} (i : Fin 16) (v : BitVec n) (vl : Int) (s t : State)
    (hvl : CurrentVL_read () s = .ok vl t)
    (hw : (n : Int) = Int.ediv (Sail.Int.toNatChecked vl) 8) :
    P_set i.val n v s = (storeP i v).run t := by
  have hi : (i.val : Int) ≤ 31 := by omega
  have hi' : (i.val : Int) < 16 := by omega
  simp [P_set, hvl, ← hw, storeP, predicateValue, updateP, ConstrainUnpredictableBool, hi, hi',
    ArmFull.assert, PreSail.assert, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply,
    PreSail.writeReg_apply, hRun.occLabel_run, hProg.run_choose, hProg.run_setRegs, Undef.run,
    undefined_bool_at, PreSail.undefined_bool_at, PreSail.chooseAt, get, getThe, MonadStateOf.get,
    EStateM.get, bumpState, i.isLt, vectorUpdateP, Functions.MAX_PL,
    Sail.BitVec.castWidth_eq, Sail.BitVec.zeroExtend, sail_ite_apply_u]
  cases oracleChoiceSource.chooseAt .bool (nextLabel 514 t) t.choiceState <;> rfl

open IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength

theorem writeP_run {n : Nat} (i : Fin 16) (v : BitVec n) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (hw : (n : Int) = Int.ediv (Sail.Int.toNatChecked (lengthAt s.regs)) 8) :
    P_set i.val n v s = (writeP i v).run s := by
  have h := hLen.currentLength_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0
      cfg.implementationParameters
  rw [storeP_run i v _ _ _ h hw]
  cases hs : streaming s.regs <;> simp [writeP, testRegs, hProg.run_test, hs, hLen.lengthSetup_run]

end IsaWitness.Std.SveV1.Write
