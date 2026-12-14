/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Decode.FormsStep.SveV1.P.Count

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.SimdLength
open IsaWitness.ModelIface.Decode IsaWitness.ModelIface.Decode.SimdRouting
open IsaWitness.ModelIface.Decode.FormsStep.IntKit
open IsaWitness.ModelIface.Decode.FormsStep.SveAccessCheck


open IsaWitness.Std.SveV1 IsaWitness.ModelIface.Decode.SveV1
namespace IsaWitness.ModelIface.Decode.FormsStep.SveCntb
open SveCntd (available undef)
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

def executeCount (imm4 : BitVec 4) (pattern rd : BitVec 5) : SailM Unit := do
  CheckSVEEnabled ()
  let count ← DecodePredCount pattern 8
  X_set (rd.toNat : Int) 64 (integer_subrange (count *i ((imm4.toNat : Int) + 1)) 63 0)

theorem executeCount_eq (imm4 : BitVec 4) (pattern rd : BitVec 5) (s : State)
    (cfg : ReadyBtiStep.ExecutionConfig s.regs) (on : featureAt s.regs .FEAT_SVE = true) :
    executeCount imm4 pattern rd s = (checkSVE (finish imm4 pattern rd)).run s := by
  have avail : available s.regs = true := by simp [available, on]
  rw [← checkSVE_run _ s cfg avail]
  simp only [executeCount, bind, Bind.bind, EStateM.bind]
  cases hc : CheckSVEEnabled () s with
  | error e t => rfl
  | ok u t =>
    have hd := (checkSVE_run .done s cfg avail).symm
    simp only [Bind.bind, EStateM.bind, hc, Prog.run, pure, EStateM.pure] at hd
    have hr := checkSVE_preserves s t hd
    have config : ReadyBtiStep.ExecutionConfig t.regs := hr ▸ cfg
    have count := IsaWitness.Std.SveV1.Ptrue.decodePredCount_run t config pattern 8 (by decide)
    have lengthRegs (stream : Bool) :
        (BtiStep.bumpsState (lengthSites stream t.regs) t).regs = t.regs :=
      hBti.bumpsState_regs _ _
    have one (v : State) : BtiStep.bumpsState [1743] v = bumpState 1743 v := rfl
    have write (v : BitVec 64) (a : State) : X_set (rd.toNat : Int) 64 v a =
        .ok () { a with regs := IsaWitness.Std.Forms.AddSubShift.writeX64 rd v a.regs } := by
      rw [hGpr.x_write64_total_spec rd.toNat v a rd.isLt]
      unfold IsaWitness.Std.Forms.AddSubShift.writeX64
      split <;> rfl
    cases mode : streaming t.regs <;>
      simp only [finish, testRegs, hProg.run_test, count, mode, Bool.false_eq_true,
        ite_false, ite_true, hLen.lengthSetup_run, hGprRes.run, countValue, lengthRegs, one,
        bind, EStateM.bind, hReg.bump_regs]
      <;> simpa only [hReg.bump_regs, lengthRegs, countValue] using
        (write (countValue imm4 pattern t.regs)
          (bumpState 1743 (BtiStep.bumpsState (lengthSites _ t.regs) t)))

end IsaWitness.ModelIface.Decode.FormsStep.SveCntb
