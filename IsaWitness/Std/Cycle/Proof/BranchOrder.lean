/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.BranchFaultForm
public import IsaWitness.Std.Forms.Branch.Bundle
import all IsaWitness.Std.Kit.Branch.Address.Defs
import all IsaWitness.Std.Arch.Memory.Internal.GcsPop
import all IsaWitness.Std.Forms.Branch.BL
import all IsaWitness.Std.Forms.Branch.BL.Defs
import all IsaWitness.Std.Forms.Branch.B.Defs
import all IsaWitness.Std.Forms.Branch.IndirectCore.Defs
import all IsaWitness.Std.Forms.Branch.IndirectCall
import all IsaWitness.Std.Forms.Branch.AuthCore
import all IsaWitness.Std.Forms.Branch.ReturnCore
import all IsaWitness.Std.Forms.Branch.ConditionalCore.Defs
import all IsaWitness.Std.Forms.Branch.CompareCore.Defs
import all IsaWitness.Std.Forms.Branch.BitTestCore.Defs
import all IsaWitness.Std.Forms.Branch.BTI.Defs
import all IsaWitness.Std.Forms.Branch.GCSB.Defs
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.Transport
import all IsaWitness.Std.Kit.UserView.Liftable.Defs
import all IsaWitness.Std.Model.UserView.LocAlg
open Sail ArmFull IsaWitness.Std IsaWitness.Std.Forms.Branch
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
namespace BranchTail

theorem target (addr : BitVec 64) (kind : BranchType) (cond : Bool) :
    BranchTail (branchProg addr kind cond) := by
  unfold branchProg
  refine write (skip (peek fun a => ?_))
  have hw : BranchTail (writeTarget a) := write done
  apply test
  · apply profile
    apply test
    · apply profile
      exact hw
    · exact hw
  · apply test
    · apply profile
      exact hw
    · exact hw

theorem directLink (imm : BitVec 26) : BranchTail (BL.linkAndBranch imm) :=
  peek fun _ => write (peek fun _ => target _ _ _)

theorem indirectLink (addr : BitVec 64) : BranchTail (Indirect.linkTarget addr) :=
  peek fun _ => write (write (target _ _ _))

theorem jump (rn : BitVec 5) (addr : BitVec 64) : BranchTail (Indirect.takeTarget rn addr) :=
  peek fun _ => write (target _ _ _)

theorem ret (addr : BitVec 64) : BranchTail (Return.tail addr) :=
  write (target _ _ _)

end BranchTail
namespace BranchOrder

theorem link {k : Prog} (h : BranchTail k) : BranchOrder (BL.pushRecord k) :=
  peek fun _ => call (fun _ h => h) fun _ => tail h

theorem direct (imm : BitVec 26) : BranchOrder (BL.program imm) :=
  skip (test (link (BranchTail.directLink imm)) (tail (BranchTail.directLink imm)))

theorem indirect (addr : BitVec 64) : BranchOrder (Indirect.pushThenLink addr) :=
  skip (test (link (BranchTail.indirectLink addr)) (tail (BranchTail.indirectLink addr)))

theorem ret (addr : BitVec 64) (kind : GCSInstruction) : BranchOrder (Return.targetCheck addr kind) :=
  skip (test (call (fun _ h => h) fun a => tail (BranchTail.bump (BranchTail.write (BranchTail.ret a))))
    (tail (BranchTail.ret addr)))

theorem auth (kind : PAuth.Kind) (rn rm : BitVec 5) (sp key : Bool) :
    BranchOrder (PAuth.program PAuth.authCall kind rn rm sp key) := by
  unfold PAuth.program PAuth.authenticate
  refine bump (peek fun _ => peek fun _ => call (fun _ h => h) fun a => ?_)
  cases kind
  · exact tail (BranchTail.jump _ _)
  · exact indirect _
  · exact ret _ _

theorem notTaken : BranchOrder Cond.notTaken :=
  test (choice trivial fun _ => call (fun _ h => h) fun _ => tail BranchTail.done)
    (tail BranchTail.done)

theorem conditional (cond : BitVec 4) (imm : BitVec 19) : BranchOrder (Cond.program cond imm) :=
  bump (test (peek fun _ => tail (BranchTail.target _ _ _)) notTaken)

theorem compare (z : Bool) (sf : BitVec 1) (rt : BitVec 5) (imm : BitVec 19) :
    BranchOrder (Compare.program z sf rt imm) :=
  test (peek fun _ => tail (BranchTail.target _ _ _)) notTaken

theorem bitTest (v b : BitVec 1) (n rt : BitVec 5) (imm : BitVec 14) :
    BranchOrder (BitTest.program v b n rt imm) :=
  test (peek fun _ => tail (BranchTail.target _ _ _)) notTaken

theorem bti (b : Bool) (x : BTI.Fields) : BranchOrder (BTI.body b x) :=
  by
    refine quietWrite ?_ (eod b (tail (BranchTail.write BranchTail.done)))
    rw [List.forall_mem_append]
    constructor
    · unfold Exception.Iesb.entryReadLocs
      decide +kernel
    · unfold UserView.userLocs
      decide +kernel

end BranchOrder

open BranchOrder

private theorem censusB : BranchFaultForm B.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.cases B.exec B.form.seeIndex [] ?_⟩
  exact fun _ => peek fun _ => tail (BranchTail.target _ _ _)

private theorem censusBL : BranchFaultForm BL.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.cases BL.exec BL.form.seeIndex [] ?_⟩
  exact fun _ => direct _

private theorem censusBLR : BranchFaultForm BLR.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.cases BLR.exec BLR.form.seeIndex [4005] ?_⟩
  exact fun _ => bump (peek indirect)

private theorem censusBR : BranchFaultForm BR.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.cases BR.exec BR.form.seeIndex [4007] ?_⟩
  exact fun _ => bump (peek fun _ => tail (BranchTail.jump _ _))

private theorem censusRET : BranchFaultForm RET.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.cases RET.exec RET.form.seeIndex [4009] ?_⟩
  exact fun _ => bump (peek fun _ => ret _ _)

private theorem censusBCond : BranchFaultForm BCond.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.cases BCond.exec BCond.form.seeIndex [] ?_⟩
  exact fun _ => conditional _ _

private theorem censusCBNZ : BranchFaultForm CBNZ.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.cases CBNZ.exec CBNZ.form.seeIndex [] ?_⟩
  exact fun _ => compare _ _ _ _

private theorem censusCBZ : BranchFaultForm CBZ.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.cases CBZ.exec CBZ.form.seeIndex [] ?_⟩
  exact fun _ => compare _ _ _ _

private theorem censusTBNZ : BranchFaultForm TBNZ.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.cases TBNZ.exec TBNZ.form.seeIndex [] ?_⟩
  exact fun _ => bitTest _ _ _ _ _

private theorem censusTBZ : BranchFaultForm TBZ.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.cases TBZ.exec TBZ.form.seeIndex [] ?_⟩
  exact fun _ => bitTest _ _ _ _ _

private theorem censusBCCond : BranchFaultForm BCCond.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.eodCases BCCond.body BCCond.form.seeIndex [] ?_⟩
  exact fun b _ => test (eod b (conditional _ _)) (eod b fail)

private theorem censusGCSB : BranchFaultForm GCSB.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.eodCases GCSB.body GCSB.form.seeIndex [4017] ?_⟩
  exact fun b _ => test (eod b (tail BranchTail.done)) (eod b stop)

private theorem censusBTI : BranchFaultForm BTI.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.eodCases BTI.body BTI.form.seeIndex [4011] ?_⟩
  exact fun b x => bti b x

private theorem censusDRPS : BranchFaultForm DRPS.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.eodCases DRPS.body DRPS.form.seeIndex [] ?_⟩
  exact fun b _ => eod b fail

private theorem censusERET : BranchFaultForm ERET.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.eodCases ERET.body ERET.form.seeIndex [] ?_⟩
  exact fun b _ => eod b fail

private theorem censusERETA : BranchFaultForm ERETA.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.eodCases ERETA.body ERETA.form.seeIndex [] ?_⟩
  exact fun b _ => eod b fail

private theorem censusBLRA : BranchFaultForm BLRA.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.eodCases (BLRA.body (BLRA.executeProg PAuth.authCall)) BLRA.form.seeIndex [4006] ?_⟩
  exact fun b _ => test (eod b (auth _ _ _ _ _)) (eod b fail)

private theorem censusBRA : BranchFaultForm BRA.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.eodCases (BRA.body (BRA.executeProg PAuth.authCall)) BRA.form.seeIndex [4008] ?_⟩
  exact fun b _ => test (eod b (auth _ _ _ _ _)) (eod b fail)

private theorem censusRETA : BranchFaultForm RETA.witness := by
  refine ⟨by decide +kernel, by decide +kernel,
    BranchOrder.eodCases (RETA.body (RETA.executeProg PAuth.authCall)) RETA.form.seeIndex [4010] ?_⟩
  exact fun b _ => test (eod b (auth _ _ _ _ _)) (eod b fail)

@[expose] noncomputable def formsBranch : List Form :=
  [B.form,
   BL.form,
   BLR.form,
   BR.form,
   RET.form,
   BCond.form,
   CBNZ.form,
   CBZ.form,
   TBNZ.form,
   TBZ.form,
   BCCond.form,
   GCSB.form,
   BTI.form,
   DRPS.form,
   ERET.form,
   ERETA.form,
   BLRA.form,
   BRA.form,
   RETA.form]

theorem checkedBranch : CheckedBranch formsBranch := by
  refine CheckedBranch.cons B.witness rfl censusB ?_
  refine CheckedBranch.cons BL.witness rfl censusBL ?_
  refine CheckedBranch.cons BLR.witness rfl censusBLR ?_
  refine CheckedBranch.cons BR.witness rfl censusBR ?_
  refine CheckedBranch.cons RET.witness rfl censusRET ?_
  refine CheckedBranch.cons BCond.witness rfl censusBCond ?_
  refine CheckedBranch.cons CBNZ.witness rfl censusCBNZ ?_
  refine CheckedBranch.cons CBZ.witness rfl censusCBZ ?_
  refine CheckedBranch.cons TBNZ.witness rfl censusTBNZ ?_
  refine CheckedBranch.cons TBZ.witness rfl censusTBZ ?_
  refine CheckedBranch.cons BCCond.witness rfl censusBCCond ?_
  refine CheckedBranch.cons GCSB.witness rfl censusGCSB ?_
  refine CheckedBranch.cons BTI.witness rfl censusBTI ?_
  refine CheckedBranch.cons DRPS.witness rfl censusDRPS ?_
  refine CheckedBranch.cons ERET.witness rfl censusERET ?_
  refine CheckedBranch.cons ERETA.witness rfl censusERETA ?_
  refine CheckedBranch.cons BLRA.witness rfl censusBLRA ?_
  refine CheckedBranch.cons BRA.witness rfl censusBRA ?_
  refine CheckedBranch.cons RETA.witness rfl censusRETA ?_
  exact CheckedBranch.nil

end
end IsaWitness.Std.Cycle.Proof
