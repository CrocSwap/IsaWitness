/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryBrbeEffects
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryBranchReads
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryRestore
import IsaWitness.ModelIface.Arch.Exception.Internal.PcFrames
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

/-! Branch recording effects during architectural exception entry. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 300000

omit hMF in
private abbrev brbeProj (s : State) := brbeFp.restore default s.regs

private theorem brbeDisj : brbeFp.Pairwise Disj := by unfold Disj; decide

private theorem recordAllowed_frame (el : BitVec 2) :
    Preserves (fun s : State => brbeFp.restore default s.regs) (BranchRecordAllowed el) :=
  fun s => congrArg (brbeFp.restore default) (branchRecordAllowed_regs el s)

private theorem branchAddr_brbe (va : BitVec 64) (el : BitVec 2) :
    Preserves (fun s : State => brbeFp.restore default s.regs) (AArch64_BranchAddr va el) :=
  fun s => congrArg (brbeFp.restore default) (congrArg Prod.fst (branchAddr_rmte va el s))

private theorem brbe_writeFcr (v : BitVec 64) :
    Preserves (fun s : State => brbeFp.restore default s.regs) (writeReg Register.BRBFCR_EL1 v) :=
  write_b64_frame brbeDisj _ _ (by decide)

private theorem brbe_writeValid (v : Bool) :
    Preserves (fun s : State => brbeFp.restore default s.regs) (writeReg
        Register.__last_branch_valid v) := by
  intro s
  exact restore_copy_mem brbeDisj (show Loc.bBool .__last_branch_valid ∈ brbeFp by decide)
    default { s.regs with bank_Bool := fun _ => v } s.regs

private theorem brbeLift {α : Type} (act : SailM α) (h : Preserves brbeProj act) :
    Preserves brbeProj (liftM act : SailME Unit α) := except_lift_preserves _ _ h

-- Keep the register fold opaque while reducing state-neutral source branches.
attribute [local irreducible] brbeFp Footprint.restore
set_option maxHeartbeats 650000 in
public theorem brbeEntry_frame (rec : ExceptionRecord) (ret address : BitVec 64)
    (el : BitVec 2) (trapped : Bool) :
    Preserves (fun s : State => brbeFp.restore default s.regs) (BRBEException rec ret address el
        trapped) := by
  unfold BRBEException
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
          | with_reducible exact branchAddr_brbe _ _
          | with_reducible exact pmuBrbEvent_frame
          | with_reducible exact brbe_writeFcr _
          | with_reducible exact brbe_writeValid _
    | intro value
  all_goals try rfl
  all_goals
    generalize rec.exceptype = kind
    cases kind <;> try rfl
    dsimp only
    let syn := BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb rec.syndrome 23 20)
    by_cases h0 : (syn == 0#4) = true
    · simp only [show (BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb rec.syndrome 23 20) == 0#4)
        = true
        from h0, ite_true]
      rfl
    · by_cases h1 : (syn == 1#4) = true
      · simp only [show ¬(BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb rec.syndrome 23 20) ==
          0#4) = true
          from h0, show (BitVec.castWidth (m := 4) (Sail.BitVec.extractLsb rec.syndrome 23 20) ==
              1#4) = true
          from h1, ite_true]
        rfl
      · by_cases h2 : (syn == 2#4) = true <;>
          simp only [syn] at h0 h1 h2 <;>
          simp only [h0, h1, h2, ite_true] <;> rfl

end IsaWitness.Std.Exception.Iesb
