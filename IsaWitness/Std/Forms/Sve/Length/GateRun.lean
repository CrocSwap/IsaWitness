/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Forms.Sve.Length.Gate
import all IsaWitness.Std.Model.SimdAccess
import all IsaWitness.Std.Model.Regime
import all IsaWitness.Std.Kit.ReadyBtiStep
import all IsaWitness.Std.Kit.EodCases

public section
namespace IsaWitness.Std.Forms.Sve
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std SimdAccess
set_option autoImplicit false

theorem gate_run (bti : Bool) (s : State) (cfg : ReadyBtiStep.ExecutionConfig s.regs)
    (hb : featureAt s.regs .FEAT_BTI = bti) (m : SailM Unit) (p : Prog)
    (go : enabled s.regs = true → m s = p.run s) :
    gateModel m s = (gate bti p).run s := by
  cases hs : featureAt s.regs .FEAT_SVE <;> cases hm : featureAt s.regs .FEAT_SME
  · simp only [gateModel, HaveSVE, HaveSME, feature_run, hs, hm, Bool.not_false,
      Bool.false_or, Bool.false_eq_true, ite_false, ite_true, bind, EStateM.bind, Regime.pure_apply,
      gate, testRegs, Prog.run_test, enabled]
    exact EodCases.eod_bind bti (sailThrow (.Error_Undefined ())) undefinedBody s hb cfg.aarch64 cfg.aa64el0 rfl
  all_goals
    have on : enabled s.regs = true := by simp [enabled, hs, hm]
    simp only [gateModel, HaveSVE, HaveSME, feature_run, hs, hm, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, bind, EStateM.bind, Regime.pure_apply, gate, testRegs,
      Prog.run_test, on, go on]

end IsaWitness.Std.Forms.Sve
end
