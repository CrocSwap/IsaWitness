/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.Assumptions.PremisesFacts
public import IsaWitness.Release.Export.Retry
public import IsaWitness.Release.Export.Proof.Entry.SvcHost
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.SvcDecoded
public import IsaWitness.Release.Export.Defs.SvcForm
public import IsaWitness.Release.Export.Proof.PremisesApi
public import IsaWitness.Cycle.Export.InstructionFacts.Proof.User.Syndrome.EntryCycle387
public import IsaWitness.Release.Export.Proof.Entry.ResetRunFacts
public import IsaWitness.Forms.Export.SeeClean
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring

public section
open IsaWitness.Release.Export.Assumptions
open IsaWitness.Release.Export.FormInventory
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release
open IsaWitness.Cycle.Proof.S3V2 IsaWitness.Cycle.Proof.User.Entry IsaWitness.Release.Export.Proof.Entry
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
namespace IsaWitness.Release.Export.Host
set_option autoImplicit false

theorem svcNoSee {real : Type} [SailReal real] [SailReal.Laws real]
    (W : FormWitness svcForm) (cs : Case W.spec.Fields) (x : W.spec.Fields)
    (sX s1 : State) (e : exception)
    (hw : fullInventory svcForm = some W) (hc : cs ∈ W.spec.cases)
    (_ctx : cs.ctx.Holds sX.regs) (run : (cs.prog real x).run sX = .error (.User e) s1) :
    IsSEE e = false := by
  unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at hw
  split at hw
  · rename_i d hd
    cases hw
    have hdf : IsaWitness.Forms.Table.SeeCleanData.fullData svcForm = some d := hd
    have hv := fullInstance.valid svcForm d hd
    have no : svcForm ∉ IsaWitness.Forms.Export.SeeClean.seeRaiserForms18 := by decide
    have raises : (cs.prog real x).Raises IsaWitness.Cycle.Proof.CensusSee.seeFreeKinds :=
      IsaWitness.Cycle.Proof.CensusMono.raises_mono
        (IsaWitness.Forms.Export.SeeClean.nonRaiser_raiseKinds_seeFree svcForm d hdf no)
        (hv.raiseKinds_ok cs hc real x)
    exact SeeRetryInv.Prog.NoSee.run
      ⟨IsaWitness.Export.CallNoSee.primNoSee_call
        IsaWitness.ModelIface.Step.Export.ModelCallsNoSee.modelCallsNoSee⟩
      (SeeRetryInv.Prog.NoSee.of_raises_calls SeeRetryInv.see_not_mem_seeFreeKinds
        (IsaWitness.Forms.Export.SeeClean.all_noQuery svcForm d hdf) raises
        (hv.calls_ok cs hc real x))
      (hv.drawsSafe_ok cs hc real x) run
  · cases hw

end IsaWitness.Release.Export.Host
end
