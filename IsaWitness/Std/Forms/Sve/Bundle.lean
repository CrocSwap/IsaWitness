/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.CntdExecute
import all IsaWitness.Std.Kit.SveAccess.Check
import all IsaWitness.Std.Kit.SveAccess.Modes
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.Forms.Sve.Cntd
open Sail ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.SveAccess IsaWitness.Std.SveCount
set_option autoImplicit false
set_option maxRecDepth 14000

theorem exec_eq (x : Fields) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (on : available s.regs = true) :
    execBody x s = (checkSVE (finish x.imm4 x.pattern x.rd)).run s :=
  exec_eq_of_access x s cfg (fun next => checkSVE_run_of_modes originalAccess_run streamingAccess_run next s cfg on)

theorem step : StepTheorem spec :=
  EodCases.spec_step (decode_eq_of_exec exec_eq)

@[expose] noncomputable def witness : FormWitness form where
  spec := spec
  step := step
  effects := effects

end IsaWitness.Std.Forms.Sve.Cntd
end
