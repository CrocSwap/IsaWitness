/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Whilelo.Model
import all IsaWitness.Std.Forms.Sve.Whilelo.Model
import all IsaWitness.Std.Forms.Sve.Whilelo.Body
import all IsaWitness.Std.Kit.AddSubImm.Core.Defs
import IsaWitness.Std.Forms.Sve.Whilelo.Flags
public import IsaWitness.Std.Forms.Sve.Write.StoreRun
import all IsaWitness.Std.Kit.ReadyBtiStep

public section
namespace IsaWitness.Std.Forms.Sve.Whilelo
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false

open SimdLength

theorem commit_run (pd : Fin 16) (p w : Nat) (result : BitVec p) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (hp : (p : Int) = Int.ediv (Sail.Int.toNatChecked (lengthAt s.regs)) 8)
    (hw : (w : Int) ∈ [8,16,32,64]) :
    modelCommit pd p w result s = (commit pd w result).run s := by
  let mask : BitVec p := Ones (n := p)
  let nzcv := flags mask result w
  let t : State := {s with regs := AddSubImm.setNZCV nzcv s.regs}
  have ready : ReadyBtiStep.ExecutionConfig t.regs :=
    ⟨cfg.el0, cfg.aarch64, cfg.aa64el0, cfg.noAArch32Above, cfg.implementationParameters⟩
  have wr := Write.writeP_run pd result t ready hp
  simp only [modelCommit, commit, Prog.run_setRegs, bind, EStateM.bind, flags_run _ _ _ s hw,
    PreSail.readReg_apply, PreSail.writeReg_apply, Register.PSTATE_get, Register.PSTATE_set,
    Sail.BitVec.castWidth_eq]
  exact wr

end IsaWitness.Std.Forms.Sve.Whilelo
end
