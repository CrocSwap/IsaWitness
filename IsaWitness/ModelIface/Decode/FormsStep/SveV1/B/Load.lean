/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Walk
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Length
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Vector
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Fill
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Core.Interface.ModelFactsAdd.PairReads

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
namespace IsaWitness.Std.SveV1.Bytes
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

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
variable [hRange : IsaWitness.ModelIface.ModelFacts.Kit.RangeFold.Facts]
variable [hPair : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
variable [hOk : IsaWitness.ModelIface.ModelFacts.Kit.UserView.ReadOk.Facts.Part1]
open SimdLength ReadyBtiStep

private theorem extend_run (v : BitVec 8) (s : State) : Extend v 8 true s = .ok v s := by
  simp [Extend, Sail.BitVec.length, Sail.BitVec.zeroExtend, ArmFull.assert, PreSail.assert, bind,
    EStateM.bind, pure, EStateM.pure]

theorem load_run {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl)
    (s : State) (cfg : ExecutionConfig s.regs) (len : (vl : Int) = lengthAt s.regs)
    (bound : lanes * 8 ≤ vl) (bits : lanes ≤ p) :
    modelLoad mask zt lanes addr acc data result s = (load mask zt lanes addr acc data
        result).run s := by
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
      Sail.BitVec.castWidth_eq, hProg.run_call, Call.run, Mem.Call.run]
  · simp only [Fill.put_run i _ z t lim]
    exact ih _ t ht
  cases hmem : Mem_read (addr i) 1 acc t with
  | error => rfl
  | ok byte u =>
    have c := hOk.execConfig_of_readCfg (hPair.memRead_readCfg _ _ _ t byte u hmem) ht.1
    have size := read_length (addr i) acc t byte u hmem
    simp only [extend_run, Fill.put_run i _ z u lim]
    exact ih _ u ⟨c, ht.2.trans size.symm⟩

end IsaWitness.Std.SveV1.Bytes
