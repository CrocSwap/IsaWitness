/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Std.Cycle.Kit.Receipt.Defs.Transport
import all IsaWitness.Std.Kit.UserView.Liftable.Defs
import all IsaWitness.Std.Arch.Exception.Internal.EntryIesb
public import IsaWitness.Std.Cycle.Proof.SystemCensus
public import IsaWitness.Std.Cycle.Proof.BranchFaultForm
import all IsaWitness.Std.Forms.System.Bundle
import all IsaWitness.Std.Forms.System.Brk
import all IsaWitness.Std.Forms.System.Brk.Defs
import all IsaWitness.Std.Forms.System.Hlt
import all IsaWitness.Std.Forms.System.Hlt.Defs
import all IsaWitness.Std.Forms.System.Core.Defs
import all IsaWitness.Std.Forms.System.HaltControl.Defs
import all IsaWitness.Std.Forms.System.PacAddHint
import all IsaWitness.Std.Forms.System.PaciaHint
import all IsaWitness.Std.Forms.System.PacibHint
import all IsaWitness.Std.Forms.IntegerPac.RegisterPac
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Base.Schema.Defs
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.UserView
open IsaWitness.Std.Forms.System
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section

private theorem compatQuiet :
    ∀ r ∈ Exception.Iesb.entryReadLocs ++ userLocs, ∀ l ∈ [Loc.field .BTypeCompatible],
      LocAlg.overlap r l = false := by
  unfold Exception.Iesb.entryReadLocs userLocs
  decide +kernel

private theorem markOrder (b : Bool) {p : Prog} (h : BranchOrder p) :
    BranchOrder (markCompatible b p) := by
  cases b
  · exact h
  · exact BranchOrder.quietWrite compatQuiet h

private theorem prepareOrder {p : Prog} (h : BranchOrder p) :
    BranchOrder (PacAddHint.prepareSP p) :=
  BranchOrder.bump (BranchOrder.test
    (BranchOrder.skip (BranchOrder.peek fun _ => BranchOrder.quietWrite compatQuiet h))
    (BranchOrder.peek fun _ => BranchOrder.quietWrite compatQuiet h))

private theorem pacOrder (op : BitVec 64 → BitVec 64 → PacOp) (b : Bool) (m : Option PacHint.Mode) :
    BranchOrder (PacAddHint.program op b m) := by
  cases m with
  | none =>
    intro W x ks _ _ _ _ G _ t _ _ u
    simp only [PacAddHint.program, Option.elim]
    rw [Prog.run_raise]
    refine ⟨fun _ he => ?_, fun he => ?_⟩
    · cases he; exact fun _ _ => rfl
    · cases he
  | some mode =>
    have tail : BranchOrder (EodCases.eodW b (PacAddHint.executeProg op mode)) :=
      BranchOrder.eod b (BranchOrder.test
        (BranchOrder.peek fun _ => BranchOrder.peek fun _ =>
          BranchOrder.call (fun _ h => h) fun _ => BranchOrder.tail (BranchTail.write BranchTail.done))
        (BranchOrder.tail BranchTail.done))
    simp only [PacAddHint.program, Option.elim]
    split
    · exact prepareOrder tail
    · exact tail

private theorem brk : BranchFaultForm Brk.witness := by
  refine ⟨by decide +kernel, by decide +kernel, BranchOrder.eodCases Brk.body Brk.form.seeIndex [] ?_⟩
  exact fun b _ => markOrder b (BranchOrder.call (fun _ h => h) fun _ => BranchOrder.tail BranchTail.done)

private theorem hlt : BranchFaultForm Hlt.witness := by
  refine ⟨by decide +kernel, by decide +kernel, BranchOrder.eodCases Hlt.body Hlt.form.seeIndex [] ?_⟩
  exact fun b _ => BranchOrder.skip (BranchOrder.test
    (markOrder b (BranchOrder.call (fun _ h => h) fun _ => BranchOrder.tail BranchTail.done))
    (BranchOrder.eod b BranchOrder.fail))

private theorem orderPaciaHint : BranchFaultForm PaciaHint.witness := by
  refine ⟨by decide +kernel, by decide +kernel, BranchOrder.eodCases PaciaHint.program PaciaHint.form.seeIndex [] ?_⟩
  exact fun b _ => pacOrder _ b _

private theorem orderPacibHint : BranchFaultForm PacibHint.witness := by
  refine ⟨by decide +kernel, by decide +kernel, BranchOrder.eodCases PacibHint.program PacibHint.form.seeIndex [] ?_⟩
  exact fun b _ => pacOrder _ b _

theorem checkedBTypeWrite : CheckedBranch systemBTypeWrite := by
  refine CheckedBranch.cons Brk.witness rfl brk ?_
  refine CheckedBranch.cons Hlt.witness rfl hlt ?_
  refine CheckedBranch.cons PaciaHint.witness rfl orderPaciaHint ?_
  exact CheckedBranch.cons PacibHint.witness rfl orderPacibHint CheckedBranch.nil

end
end IsaWitness.Std.Cycle.Proof
