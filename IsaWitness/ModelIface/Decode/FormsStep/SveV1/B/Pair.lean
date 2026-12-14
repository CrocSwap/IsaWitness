/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Load

@[expose] public noncomputable section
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

noncomputable def modelLoadPair {p vl : Nat} (mask : BitVec p) (zt : Fin 32) (lanes : Nat)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl) :
    SailM Unit := do
  let (_, out) ← (do
    let mut b := (data, result)
    for i in [0:lanes -i 1:1]i do
      b ← modelLoadStep mask addr acc i b
    pure b : SailM (BitVec 8 × BitVec vl))
  Z_set zt.val vl (Sail.BitVec.castWidth out)

open ReadyBtiStep SimdLength

theorem pair_run {p vl : Nat} (mask : BitVec p) (zt : Fin 32)
    (addr : Int → BitVec 64) (acc : AccessDescriptor) (data : BitVec 8) (result : BitVec vl)
    (s : State) (cfg : ExecutionConfig s.regs) (len : (vl : Int) = lengthAt s.regs)
    (bound : p * 8 ≤ vl) :
    modelLoadPair mask zt p addr acc data result s = (load mask zt p addr acc data
        result).run s := by
  rw [← load_run mask zt p addr acc data result s cfg len bound (by omega)]
  unfold modelLoadPair modelLoad
  simp only [bind_assoc, pure_bind]

end IsaWitness.Std.SveV1.Bytes
