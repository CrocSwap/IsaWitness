/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.L6HintOrder
public import IsaWitness.Release.Export.L6HintProjection
public import IsaWitness.Release.Export.L6SysEsbActual
public import IsaWitness.Release.Export.L6SysCensusRest
public import IsaWitness.Release.L6.L5A.WaitProjection
public import IsaWitness.Release.Export.L6FaultVectorKit
public import IsaWitness.Release.Export.L6CheckedFpImm
public import IsaWitness.Release.Export.L6WordScope357
import IsaWitness.ModelIface.Arch.Export.L6EntryVlow
import IsaWitness.ModelIface.Step.Export.L6Svc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.L6EntryFlags
import IsaWitness.ModelIface.Step.Export.L6Bti
import IsaWitness.ModelIface.Step.Export.L6SyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.L6Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.L6
open IsaWitness.Release.Export.L6Faults
namespace IsaWitness.Release.L6.L5A
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
local instance : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory :=
  s3V2Facts_of_remaining fullInstance rfl

open IsaWitness.Cycle.Proof.L6.L5A IsaWitness.Cycle.Proof.L6.L2
open IsaWitness.Cycle.Proof.L6.L5B (BranchTail projRegs_of_execInvP)
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Forms.Impl.SimdControlFacts



open IsaWitness.Std.Regime IsaWitness.Cycle.Proof.L6.L1
open IsaWitness.Release.Export.L6Host IsaWitness.Release.Export.L6SystemCases
open IsaWitness.Forms.Impl
open IsaWitness.Cycle.Proof.L6.L5B
open IsaWitness.ModelIface.Step.S3TimedWait IsaWitness.ModelIface.Step.S3DcVa

open IsaWitness.Release.Export IsaWitness.Cycle.Proof.L6.L5C
open IsaWitness.ModelIface.Model
variable {real : Type} [SailReal real] [SailReal.Laws real] {inv : InventoryWitnesses}
    {s t : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {f x r : State} {dr : __InstrEnc × BitVec 32} {w : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}

theorem hintCase (start : L1CycleStartPremises357S fullInventory inv s c acc)
    (reach : ReachExec s f x dr w) (form : ExecForm real inv w x r d cs)
    (h : d.form ∈ systemUserSys) : CaseExit s w d.form (cs.prog real d.fields) x r := by
  have H := l1CycleStart357S_toS3HypFullG start

  have hF : IsaWitness.Cycle.Proof.S3V2Top.Facts fullInventory := inferInstance
  have args := scope357 (real := real) start f x r dr w d cs reach form
  have canon := H.invCanon _ _ d.inInv
  have cen := hF.census_enc_v2 inv s c acc H _ _ d.inInv
  have safe := hF.drawsSafe_s3_free inv s c acc H _ _ d.inInv real cs form.1 d.fields
  have frames := hF.framesOk_s3_free inv s c acc H _ _ d.inInv real cs form.1 d.fields
  have sets := cen.1.1 real cs form.1 d.fields
  have allowed := cen.2.2.1 real cs form.1 d.fields
  have structural := cen.2.2.2.1 real cs form.1 d.fields
  have scope : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args structural
  let W := censusWritesFp d.witness
  have hd : W.Pairwise Exception.Disj := cen.1.2.2.2.1

  obtain ⟨order,restrict⟩ := L6HintOrder.checked h canon cs form.1 real d.fields
  have hq := ErrorOrder.quiet order.1 safe
  have init := (formGapCtx H reach form).2
  have esb := L6SysEsb.actual_callArgs IsaWitness.Export.S4.s4_fetchInstr H reach form
  have args' := Prog.CallArgs.and (Prog.CallArgs.and scope (restrict _)) esb
  have hn : featureAt x.regs .FEAT_NMI = false := by
    unfold featureAt
    rw [(hF.reachExec_execInv H reach).2.2.2]
    exact H.intCfg.2.1
  have callsOK : ErrorCalls (fun {_} v a =>
      (ErrorCallQ v a ∧ L6HintOrder.Only v a) ∧ EsbRunR W x v a) W
      d.witness.effects.calls x @PartTakenTerm := by
    intro α a v hk hi ha
    obtain ⟨⟨q,only⟩,hs⟩ := ha
    cases a with
    | exc e =>
      cases e with
      | branchTargetException =>
        exact L6Primitive.simpleCalls W x _ v (List.mem_cons.mpr (.inl rfl)) hi q
      | _ => contradiction
    | userSys op =>
      cases op with
      | hint op =>
        exact ⟨fun h => absurd trivial h, fun _ => L6SysErrorCalls.allHints_errorOK hi hn op q hs⟩
      | _ => contradiction
    | _ => contradiction
  have eq : projRegs r = projRegs x := projRegs_of_execInvP init
  have hrun := faultRun hd init hq sets (d.witness.effects.calls_ok cs form.1 real d.fields)
    allowed safe frames args' callsOK
  have hrun' : RunOK2 (fun _ => True) (fun v => projRegs v = projRegs r)
      (fun v => v.regs.PSTATE.EL ≠ 0#2 → CycleEpilogueReady v ∧ projRegs v = projRegs r)
      ((cs.prog real d.fields).run r) := by
    rw [eq]
    exact hrun

  have ex : ExactFormExit (cs.prog real d.fields) x r := exactFormExit_of_runOK2P hrun'
  intro u
  refine ⟨(ex u).1, fun run nz => ?_⟩
  obtain ⟨ep,proj⟩ := (ex u).2 run nz
  exact ⟨ep,.inl proj⟩

end IsaWitness.Release.L6.L5A
