/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.BranchProof
import IsaWitness.ModelIface.Step.Export.UserPacEntry
import IsaWitness.ModelIface.Arch.Export.S3PacWpDet
import IsaWitness.ModelIface.Step.Export.UserSvc
import IsaWitness.Release.Export.SveV1.Step
import IsaWitness.Release.Export.InstructionFacts.S3V2Wiring
import IsaWitness.ModelIface.Arch.Export.UserEntryFlags
import IsaWitness.ModelIface.Step.Export.UserBti
import IsaWitness.ModelIface.Step.Export.UserSyncEnd
import IsaWitness.ModelIface.Step.Export.S3Undef

@[expose] public noncomputable section
open IsaWitness.Release
open IsaWitness.Release.Export.FormInventory
open Sail ArmFull ArmFull.Functions
open IsaWitness.Release.Export.FormInventory IsaWitness.Release.Export.Retry
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Release IsaWitness.Std.Exception IsaWitness.Cycle.Proof.User IsaWitness.Release.Export.Proof
open IsaWitness.Forms.Impl.Forms
namespace IsaWitness.Release.Export.Faults
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

local instance : IsaWitness.ModelIface.Step.StepFacts := SveV1.stepSupplier
local instance : IsaWitness.Cycle.Proof.S3V2Top.Leaves := s3V2Leaves_of_remaining
open IsaWitness.Std.Cycle.Proof.S3V2Surge
open IsaWitness.Cycle.Proof.User.Effects IsaWitness.Release.Export.Proof.Effects IsaWitness.Cycle.Proof.User.Faults IsaWitness.Release.Export.Proof.Faults
open IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal
open IsaWitness.Forms.Impl.Forms.Branch
open IsaWitness.Forms IsaWitness.Release.Instruction.Lanes IsaWitness.Release.Export.Memory.Lanes
open IsaWitness.Release.Export.FaultOrderProfile
namespace BranchOrder

theorem link {k : Prog} (h : BranchTail k) : BranchOrder (BL.pushRecord k) :=
  peek fun _ => call (fun _ h => h) fun _ => tail h

theorem direct (imm : BitVec 26) : BranchOrder (BL.program imm) :=
  skip (test (link (IsaWitness.Release.Export.Faults.BranchTail.directLink imm)) (tail (IsaWitness.Release.Export.Faults.BranchTail.directLink imm)))

theorem indirect (addr : BitVec 64) : BranchOrder (Indirect.pushThenLink addr) :=
  skip (test (link (IsaWitness.Release.Export.Faults.BranchTail.indirectLink addr)) (tail (IsaWitness.Release.Export.Faults.BranchTail.indirectLink addr)))

theorem ret (addr : BitVec 64) (kind : GCSInstruction) :
    BranchOrder (Return.targetCheck addr kind) :=
  skip (test (call (fun _ h => h) fun a =>
      tail (IsaWitness.Release.Export.Faults.BranchTail.bump (IsaWitness.Release.Export.Faults.BranchTail.write (IsaWitness.Release.Export.Faults.BranchTail.ret a))))
    (tail (IsaWitness.Release.Export.Faults.BranchTail.ret addr)))

theorem auth (kind : PAuth.Kind) (rn rm : BitVec 5) (sp key : Bool) :
    BranchOrder (PAuth.program PAuth.authCall kind rn rm sp key) := by
  unfold PAuth.program PAuth.authenticate
  refine bump (peek fun _ => peek fun _ => call (fun _ h => h) fun a => ?_)
  cases kind
  · exact tail (IsaWitness.Release.Export.Faults.BranchTail.jump _ _)
  · exact indirect _
  · exact ret _ _

theorem notTaken : BranchOrder Cond.notTaken :=
  test (choice trivial fun _ => call (fun _ h => h) fun _ => tail IsaWitness.Release.Export.Faults.BranchTail.done)
    (tail IsaWitness.Release.Export.Faults.BranchTail.done)

theorem conditional (cond : BitVec 4) (imm : BitVec 19) : BranchOrder (Cond.program cond imm) :=
  bump (test (peek fun _ => tail (IsaWitness.Release.Export.Faults.BranchTail.target _ _ _)) notTaken)

theorem compare (z : Bool) (sf : BitVec 1) (rt : BitVec 5) (imm : BitVec 19) :
    BranchOrder (Compare.program z sf rt imm) :=
  test (peek fun _ => tail (IsaWitness.Release.Export.Faults.BranchTail.target _ _ _)) notTaken

theorem bitTest (v b : BitVec 1) (n rt : BitVec 5) (imm : BitVec 14) :
    BranchOrder (BitTest.program v b n rt imm) :=
  test (peek fun _ => tail (IsaWitness.Release.Export.Faults.BranchTail.target _ _ _)) notTaken

theorem bti (b : Bool) (x : BTI.Fields) : BranchOrder (BTI.body b x) :=
  by
    exact quietWrite Syndrome.btypeCompat_disjoint_projection
      (eod b (tail (IsaWitness.Release.Export.Faults.BranchTail.write IsaWitness.Release.Export.Faults.BranchTail.done)))

end BranchOrder

def CheckedBranch (fs : List Form) : Prop :=
  ∀ g ∈ fs, ∀ w : FormWitness g, fullInventory g = some w →
    ∀ cs ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, BranchOrder (cs.prog real x)

private theorem branchCons {f : Form} (d : FormData f) {fs : List Form}
    (eq : fullInstance.data f = some d)
    (hOrd : ∀ cs ∈ d.cases, ∀ (real : Type) [SailReal real] x, BranchOrder (cs.prog real x))
    (rest : CheckedBranch fs) : CheckedBranch (f :: fs) := by
  intro g hg w hw
  rcases List.mem_cons.mp hg with rfl | tail
  · unfold fullInventory IsaWitness.Forms.Api.Instance.inventory at hw
    split at hw
    · rename_i d' hd
      cases Option.some.inj (hd.symm.trans eq)
      cases hw
      exact hOrd
    contradiction
  exact rest g tail w hw

open BranchOrder

theorem checkedBranch : CheckedBranch formsBranch := by
  refine
    branchCons B.data rfl ?_ <|
    branchCons BL.data rfl ?_ <|
    branchCons BLR.data rfl ?_ <|
    branchCons BR.data rfl ?_ <|
    branchCons RET.data rfl ?_ <|
    branchCons BCond.data rfl ?_ <|
    branchCons CBNZ.data rfl ?_ <|
    branchCons CBZ.data rfl ?_ <|
    branchCons TBNZ.data rfl ?_ <|
    branchCons TBZ.data rfl ?_ <|
    branchCons BCCond.data rfl ?_ <|
    branchCons GCSB.data rfl ?_ <|
    branchCons BTI.data rfl ?_ <|
    branchCons DRPS.data rfl ?_ <|
    branchCons ERET.data rfl ?_ <|
    branchCons ERETA.data rfl ?_ <|
    branchCons BLRA.data rfl ?_ <|
    branchCons BRA.data rfl ?_ <|
    branchCons RETA.data rfl ?_ <|
    fun _ h => nomatch h
  · refine IsaWitness.Release.Export.Faults.BranchOrder.cases B.exec B.form.seeIndex [] ?_
    exact fun _ => peek fun _ => tail (IsaWitness.Release.Export.Faults.BranchTail.target _ _ _)
  · refine IsaWitness.Release.Export.Faults.BranchOrder.cases BL.exec BL.form.seeIndex [] ?_
    exact fun _ => direct _
  · refine IsaWitness.Release.Export.Faults.BranchOrder.cases BLR.exec BLR.form.seeIndex [4005] ?_
    exact fun _ => bump (peek indirect)
  · refine IsaWitness.Release.Export.Faults.BranchOrder.cases BR.exec BR.form.seeIndex [4007] ?_
    exact fun _ => bump (peek fun _ => tail (IsaWitness.Release.Export.Faults.BranchTail.jump _ _))
  · refine IsaWitness.Release.Export.Faults.BranchOrder.cases RET.exec RET.form.seeIndex [4009] ?_
    exact fun _ => bump (peek fun _ => ret _ _)
  · refine IsaWitness.Release.Export.Faults.BranchOrder.cases BCond.exec BCond.form.seeIndex [] ?_
    exact fun _ => conditional _ _
  · refine IsaWitness.Release.Export.Faults.BranchOrder.cases CBNZ.exec CBNZ.form.seeIndex [] ?_
    exact fun _ => compare _ _ _ _
  · refine IsaWitness.Release.Export.Faults.BranchOrder.cases CBZ.exec CBZ.form.seeIndex [] ?_
    exact fun _ => compare _ _ _ _
  · refine IsaWitness.Release.Export.Faults.BranchOrder.cases TBNZ.exec TBNZ.form.seeIndex [] ?_
    exact fun _ => bitTest _ _ _ _ _
  · refine IsaWitness.Release.Export.Faults.BranchOrder.cases TBZ.exec TBZ.form.seeIndex [] ?_
    exact fun _ => bitTest _ _ _ _ _
  · refine IsaWitness.Release.Export.Faults.BranchOrder.eodCases BCCond.body BCCond.form.seeIndex [] ?_
    exact fun b _ => test (eod b (conditional _ _)) (eod b fail)
  · refine IsaWitness.Release.Export.Faults.BranchOrder.eodCases GCSB.body GCSB.form.seeIndex [4017] ?_
    exact fun b _ => test (eod b (tail IsaWitness.Release.Export.Faults.BranchTail.done)) (eod b stop)
  · refine IsaWitness.Release.Export.Faults.BranchOrder.eodCases BTI.body BTI.form.seeIndex [4011] ?_
    exact fun b x => bti b x
  · refine IsaWitness.Release.Export.Faults.BranchOrder.eodCases DRPS.body DRPS.form.seeIndex [] ?_
    exact fun b _ => eod b fail
  · refine IsaWitness.Release.Export.Faults.BranchOrder.eodCases ERET.body ERET.form.seeIndex [] ?_
    exact fun b _ => eod b fail
  · refine IsaWitness.Release.Export.Faults.BranchOrder.eodCases ERETA.body ERETA.form.seeIndex [] ?_
    exact fun b _ => eod b fail
  · refine IsaWitness.Release.Export.Faults.BranchOrder.eodCases (BLRA.body (BLRA.executeProg PAuth.authCall))
      BLRA.form.seeIndex [4006] ?_
    exact fun b _ => test (eod b (auth _ _ _ _ _)) (eod b fail)
  · refine IsaWitness.Release.Export.Faults.BranchOrder.eodCases (BRA.body (BRA.executeProg PAuth.authCall))
      BRA.form.seeIndex [4008] ?_
    exact fun b _ => test (eod b (auth _ _ _ _ _)) (eod b fail)
  · refine IsaWitness.Release.Export.Faults.BranchOrder.eodCases (RETA.body (RETA.executeProg PAuth.authCall))
      RETA.form.seeIndex [4010] ?_
    exact fun b _ => test (eod b (auth _ _ _ _ _)) (eod b fail)
end IsaWitness.Release.Export.Faults
