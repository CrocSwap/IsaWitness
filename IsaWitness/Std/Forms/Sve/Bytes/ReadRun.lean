/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Forms.Sve.Bytes.Read
import all IsaWitness.Std.Kit.SimdLengthQuery
import all IsaWitness.Std.Model.SimdAccess
public import IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Std.Forms.Sve.Bytes
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open SimdAccess SimdLength ReadyBtiStep

theorem readSized_run {α : Type} (value : Regs → α) (k : α → Prog) (s : State) :
    (readSized value k).run s =
      (k (value s.regs)).run (BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s) := by
  cases h : streaming s.regs <;>
    simp [readSized, testRegs, h, lengthSetup_run, BtiStep.bumpsState_regs]

theorem pRead_run (pg : Fin 16) (p : Nat) (s : State) (cfg : ExecutionConfig s.regs)
    (hp : (p : Int) = Int.ediv (Sail.Int.toNatChecked (lengthAt s.regs)) 8) :
    P_read pg.val p s = .ok (pValue pg p s.regs)
      (BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s) := by
  have hi : (pg.val : Int) ≤ 31 := by omega
  have h := currentLength_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0 cfg.implementationParameters
  simp [P_read, pValue, h, ← hp, hi, pg.isLt, ArmFull.assert, PreSail.assert, bind,
    EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, BtiStep.bumpsState_regs]

theorem zRead_run (zt : Fin 32) (vl : Nat) (s : State) (cfg : ExecutionConfig s.regs)
    (len : (vl : Int) = lengthAt s.regs) :
    Z_read zt.val vl s = .ok (zValue zt vl s.regs)
      (BtiStep.bumpsState (lengthSites (streaming s.regs) s.regs) s) := by
  have hi : (zt.val : Int) ≤ 31 := by omega
  have h := currentLength_run s cfg.el0 cfg.noAArch32Above cfg.aa64el0 cfg.implementationParameters
  simp [Z_read, zValue, h, ← len, hi, zt.isLt, ArmFull.assert, PreSail.assert, bind,
    EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, BtiStep.bumpsState_regs]

end IsaWitness.Std.Forms.Sve.Bytes
end
