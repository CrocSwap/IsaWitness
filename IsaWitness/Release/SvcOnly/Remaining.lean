/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.SvcOnly.Cases
public import IsaWitness.Release.SvcOnly.Fetch
public import IsaWitness.Release.SvcOnly.Retry
public import IsaWitness.Release.SvcOnly.Skeleton

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception
open IsaWitness.ModelIface.Model IsaWitness.Release.Export.FormInventory
open IsaWitness.Release.Export.InstructionFacts IsaWitness.Release.Export.Faults
open IsaWitness.Cycle.Proof.User.Effects

set_option autoImplicit false
set_option maxRecDepth 8192

namespace IsaWitness.Release.Export.SvcOnly

local instance : IsaWitness.ModelIface.Step.StepFacts := IsaWitness.Std.SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl


def systemArg (W : Footprint) (x : State) {α : Type} (u : State) (a : Call α) : Prop :=
  a.kind ∈ systems → ExecInvW W x u → ErrorCallQ u a → callPost W x u a

def AllArgs (real : Type) [SailReal real]
    (Q : Footprint → State → ∀ {α : Type}, State → Call α → Prop) : Prop :=
  ∀ {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {sF sX sExec : State} {drawn : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields},
    S3HypFullG fullInventory inv s c acc → CfgScope s → WitnessedRetry inv s c acc →
    S3RunScope real @LandScopeQ357S inv s → SvcDecode.IsSvcWord w = false →
    ReachExec s sF sX drawn w → ExecForm real inv w sX sExec d cs →
    (cs.prog real d.fields).CallArgs (Q (censusWritesFp d.witness) sX) (fun _ => True)

private theorem raiseExit {W : Footprint} {sX u : State} {e : exception}
    (hrk : RaiseKind.of e ∈ ([.undefined, .see, .exceptionTaken, .unpredictable] : List RaiseKind))
    (hu : ExecInvW W sX u) :
    RunOK2 (ExecInvW W sX) (ExecW sX) NonSvcExit
      (.error (.User e) u : EStateM.Result (Sail.Error exception) State Unit) := by
  have hall : AllowedExc e := by
    cases e <;> simp [RaiseKind.of, AllowedExc, IsSEE, IsUNDEFINED, IsUNPREDICTABLE,
      IsExceptionTaken] at hrk ⊢
  refine ⟨hall, ?_⟩
  split
  · intro nz
    exact absurd hu.1.1.1.1.user.el0 nz
  · exact hu.1.1


theorem every_of_args (real : Type) [SailReal real] [SailReal.Laws real]
    (direct : AllArgs real (fun _ _ => @directArg))
    (sys : AllArgs real systemArg) : Every real := by
  unfold Every
  refine onlySvc_of_cases real _ fetch_ne_svc ?_ retry_ne_svc
  intro inv s t c acc cls sF sX sExec tE drawn w d cs H cfg wr scope _ ns reach form hrun _ hend nz
  have hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have hL : IsaWitness.Cycle.Proof.S3V2Top.Leaves := inferInstance
  have hc2 := hF.census_enc_v2 inv s c acc H d.form d.witness d.inInv
  have hInit : ExecInvW (censusWritesFp d.witness) sX sExec := (formGapCtx H reach form).2.1
  have hArgs : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and (scope sF sX sExec drawn w d cs reach form)
      (hc2.2.2.2.1 real cs form.1 d.fields)
  let W := censusWritesFp d.witness
  let Q : ∀ {α : Type}, State → Call α → Prop :=
    fun u a => ErrorCallQ u a ∧ directArg u a ∧ systemArg W sX u a
  have args : (cs.prog real d.fields).CallArgs @Q (fun _ => True) :=
    Prog.CallArgs.and hArgs (Prog.CallArgs.and (direct H cfg wr scope ns reach form)
      (sys H cfg wr scope ns reach form))
  have calls : ∀ {α : Type} (a : Call α) u, a.kind ∈ d.witness.effects.calls →
      ExecInvW W sX u → Q u a → callPost W sX u a := by
    intro α a u hk hi hq
    by_cases sy : a.kind ∈ systems
    · exact hq.2.2 sy hi hq.1
    by_cases dr : a.kind = .takeException
    · exact direct_nonSvc dr hi hq.1 hq.2.1
    exact covered H reach form ns hk sy dr a u (by simp) hi hq.1
  have hRunOK : RunOK (ExecW sX) NonSvcExit ((cs.prog real d.fields).run sExec) :=
    hL.prog_runOK_execInvTS_sets sX (censusWritesFp d.witness) hc2.1.2.2.2.1
      (fun a u hk hi hq hnt => (calls a u hk hi hq).1 hnt)
      (fun a u hk hi hq ht => (calls a u hk hi hq).2 ht)
      (fun e u hrk hi => raiseExit hrk hi)
      (cs.prog real d.fields)
      (hc2.2.1 real cs form.1 d.fields)
      (hc2.1.1 real cs form.1 d.fields)
      (d.witness.effects.calls_ok cs form.1 real d.fields)
      (hc2.2.2.1 real cs form.1 d.fields)
      (hF.drawsSafe_s3_free inv s c acc H d.form d.witness d.inInv real cs form.1 d.fields)
      (hF.framesOk_s3_free inv s c acc H d.form d.witness d.inInv real cs form.1 d.fields)
      args sExec hInit
  rw [hrun] at hRunOK
  have hExit : NonSvcExit tE := by
    simpa [RunOK, IsExceptionTaken] using hRunOK.2
  exact syncEnd_nonSvc hend hExit nz

end IsaWitness.Release.Export.SvcOnly
