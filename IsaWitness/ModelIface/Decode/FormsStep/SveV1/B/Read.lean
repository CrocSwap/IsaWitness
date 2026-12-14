/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.B.Model
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Vector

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
open SimdAccess SimdLength ReadyBtiStep

theorem readSized_run {α : Type} (value : Regs → α) (k : α → Prog) (s : State) :
    (readSized value k).run s =
      (k (value s.regs)).run (BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s) := by
  cases h : streaming s.regs <;>
    simp [readSized, testRegs, hProg.run_test, hProg.run_peek, h, hLen.lengthSetup_run,
        hBti.bumpsState_regs]

theorem pRead_run (pg : Fin 16) (p : Nat) (s : State) (cfg : ExecutionConfig s.regs)
    (hp : (p : Int) = Int.ediv (Sail.Int.toNatChecked (lengthAt s.regs)) 8) :
    P_read pg.val p s = .ok (pValue pg p s.regs)
      (BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s) := by
  have hi : (pg.val : Int) ≤ 31 := by omega
  have h := hLen.currentLength_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0
      cfg.implementationParameters
  simp [P_read, pValue, h, ← hp, hi, pg.isLt, ArmFull.assert, PreSail.assert, bind,
    EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, hBti.bumpsState_regs]

theorem zRead_run (zt : Fin 32) (vl : Nat) (s : State) (cfg : ExecutionConfig s.regs)
    (len : (vl : Int) = lengthAt s.regs) :
    Z_read zt.val vl s = .ok (zValue zt vl s.regs)
      (BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s) := by
  have hi : (zt.val : Int) ≤ 31 := by omega
  have h := hLen.currentLength_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0
      cfg.implementationParameters
  simp [Z_read, zValue, h, ← len, hi, zt.isLt, ArmFull.assert, PreSail.assert, bind,
    EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, hBti.bumpsState_regs]

end IsaWitness.Std.SveV1.Bytes
