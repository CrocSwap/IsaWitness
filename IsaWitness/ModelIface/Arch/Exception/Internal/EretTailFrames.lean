/-
SPDX-License-Identifier: Apache-2.0
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryBrbeEffects
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryBranchReads
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryRestore
public import IsaWitness.ModelIface.Arch.Exception.Internal.Catch
public import IsaWitness.ModelIface.Arch.Exception.Internal.Trace
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.Exception.Iesb

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1300000

omit hMF in
private abbrev brbeProj (s : State) := brbeFp.restore default s.regs

private theorem brbeDisj : brbeFp.Pairwise Disj := by unfold Disj; decide
private theorem recordAllowed_frame (el : BitVec 2) :
    Preserves brbeProj (BranchRecordAllowed el) :=
  fun s => congrArg (brbeFp.restore default) (branchRecordAllowed_regs el s)

private theorem brbe_writeFcr (v : BitVec 64) :
    Preserves brbeProj (writeReg Register.BRBFCR_EL1 v) :=
  write_b64_frame brbeDisj _ _ (by decide)

private theorem brbe_writeValid (v : Bool) :
    Preserves brbeProj (writeReg Register.__last_branch_valid v) := by
  intro s
  exact restore_copy_mem brbeDisj (show Loc.bBool .__last_branch_valid ∈ brbeFp by decide)
    default { s.regs with bank_Bool := fun _ => v } s.regs

private theorem brbeLift {α : Type} (act : SailM α) (h : Preserves brbeProj act) :
    Preserves brbeProj (liftM act : SailME Unit α) := except_lift_preserves _ _ h

source_projection_frame brbeMispredict_regs :
  BRBEMispredictAllowed () using (fun s : State => s.regs)

attribute [local irreducible] brbeFp Footprint.restore

public theorem brbeReturn_frame (pc : BitVec 64) (el : BitVec 2) :
    Preserves (fun s : State => brbeFp.restore default s.regs) (BRBEExceptionReturn pc el) := by
  unfold BRBEExceptionReturn
  refine IsaWitness.Std.Kit.Core.SourceLoopFrames.early_return_run_preserves _ _ ?_
  simp only [Bind.bind]
  repeat' first
    | with_reducible refine except_bind_preserves _ _ _ ?_ ?_
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | solve
      | with_reducible apply brbeLift
        first
          | with_reducible exact recordAllowed_frame _
          | with_reducible exact branchCycle_frame
          | with_reducible exact branchBuffer_frame _ _ _ _ _ _ _ _ _ _
          | with_reducible exact pmuBrbEvent_frame
          | with_reducible exact brbe_writeFcr _
          | with_reducible exact brbe_writeValid _
          | exact fun s => congrArg (brbeFp.restore default) (brbeMispredict_regs s)
    | intro value
  all_goals rfl

public theorem catch_return_keeps {s t : State} (quiet : CatchQuiet s)
    (run : CheckExceptionCatch false s = .ok () t) : rmt t = rmt s := by
  rw [catch_split] at run
  obtain ⟨p, u, hu, next⟩ := bind_ok run
  have frame := catchPre_rmt s
  rw [hu] at frame
  have regs : u.regs = s.regs := congrArg Prod.fst frame
  have quietU : CatchQuiet u := by unfold CatchQuiet; rw [regs]; exact quiet
  obtain ⟨v, hv, frameV⟩ := catchRest_quiet false p.1 p.2 u quietU
  change catchRest false p.1 p.2 u = .ok () t at next
  rw [hv] at next
  cases next
  exact frameV.trans frame

end IsaWitness.Std.Exception.Iesb

