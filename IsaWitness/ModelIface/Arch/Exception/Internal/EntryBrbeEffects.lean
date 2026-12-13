/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryFps
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryRestore
public import IsaWitness.ModelIface.Core.Tools.Helpers.Kit.Core.SourceLoopFrames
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
set_option maxHeartbeats 180000

private theorem brbeDisj : brbeFp.Pairwise Disj := by unfold Disj; decide

private theorem brbe_writeRecords (k : Bank_Vector_BitVec_64_64) (v : Vector (BitVec 64) 64)
    (hk : Loc.bVector_BitVec_64_64 k ∈ brbeFp) :
    Preserves (fun s : State => brbeFp.restore default s.regs)
      (writeReg (Regs.ref_Vector_BitVec_64_64 k) v : SailM Unit) := by
  intro s
  exact restore_copy_mem brbeDisj hk default
    { s.regs with bank_Vector_BitVec_64_64 := fun _ => v } s.regs

private theorem assert_frame (b : Bool) (msg : String) :
    Preserves (fun s : State => brbeFp.restore default s.regs) (ArmFull.assert b msg) := by
        cases b <;> intro s <;> rfl

private theorem impdef_frame :
    Preserves (fun s : State => brbeFp.restore default s.regs) (__IMPDEF_integer
        "Number of BRB records") := fun _ => rfl

private theorem number_frame : Preserves (fun s : State => brbeFp.restore default s.regs)
    (GetBRBENumRecords ()) := by
  simp only [GetBRBENumRecords, Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact assert_frame _ _
    | with_reducible exact impdef_frame
    | with_reducible exact pure_preserves _ _
    | solve | intro b; with_reducible rfl
    | intro b
  all_goals rfl

public theorem branchBuffer_frame (ccu : BitVec 1) (cc : BitVec 14) (lastfailed transactional :
    BitVec 1)
    (kind : BitVec 6) (el : BitVec 2) (mispredict : BitVec 1) (valid : BitVec 2) (source target :
        BitVec 64) :
    Preserves (fun s : State => brbeFp.restore default s.regs) (UpdateBranchRecordBuffer ccu cc
        lastfailed transactional kind el mispredict valid source target) := by
  simp only [UpdateBranchRecordBuffer, Bind.bind, ForIn.forIn, ForIn'.forIn', IntRange.forIn']
  repeat' first
    | with_reducible exact number_frame
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible refine (IsaWitness.Std.Kit.Core.SourceLoopFrames.int_range_loop_preserves _ _ _
        ?_ _ _ _)
    | solve | with_reducible apply brbe_writeRecords; decide
    | with_reducible exact pure_preserves _ _
    | with_reducible exact assert_frame _ _
    | solve | intro b; with_reducible rfl
    | intro b
  all_goals rfl

private theorem branchRaw_frame : Preserves (fun s : State => brbeFp.restore default s.regs)
    (BranchRawCycleCount ()) := by
  intro s
  change brbeFp.restore default (Register.__last_cycle_count.set (Register.__cycle_count.get s.regs)
      s.regs) =
    brbeFp.restore default s.regs
  exact restore_copy_mem brbeDisj
    (show Loc.bInt .__last_cycle_count ∈ brbeFp by decide) default
    { s.regs with bank_Int := fun _ => Register.__cycle_count.get s.regs } s.regs

private theorem branchCycleWhile_frame (start : BitVec 6 × Int) :
    Preserves (fun s : State => brbeFp.restore default s.regs)
      (sailWhileFuelM (fuel := 1048576) (fun (_, cc) => pure (cc ≥b (2 ^i 9))) start
        (fun (exponent, cc) => pure (BitVec.addInt exponent 1, fdiv_int cc 2)) : SailM (BitVec 6 ×
            Int)) :=
  IsaWitness.Std.Kit.Core.SourceLoopFrames.while_preserves _ _ _ _ _ (fun _ _ => rfl) (fun _ _ =>
      rfl)

public theorem branchCycle_frame : Preserves (fun s : State => brbeFp.restore default s.regs)
    (BranchEncCycleCount ()) := by
  simp only [BranchEncCycleCount, BRBCycleCountingEnabled, FirstBranchAfterProhibited, Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact branchRaw_frame
    | with_reducible exact branchCycleWhile_frame _
    | solve | intro s; with_reducible rfl
    | split
    | intro value
  all_goals first | rw [IsaWitness.Std.Regime.haveEL_run]; rfl | rfl

private theorem pmuAccumulator_frame (v : Vector Int 31) :
    Preserves (fun s : State => brbeFp.restore default s.regs) (writeReg
        Register.PMUEventAccumulator v) := by
  intro s
  exact restore_copy_mem brbeDisj (show Loc.field .PMUEventAccumulator ∈ brbeFp by decide)
    default { s.regs with PMUEventAccumulator := v } s.regs

private theorem pmuCounter_frame (event : BitVec 16) (increment index : Int) :
    Preserves (fun s : State => brbeFp.restore default s.regs) (PMUEvent__2 event increment index)
        := by
  simp only [PMUEvent__2, UsingAArch32, Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact assert_frame _ _
    | with_reducible exact pmuAccumulator_frame _
    | intro value
  all_goals first | rw [IsaWitness.Std.Regime.haveAArch64_run]; rfl | rfl

private theorem speBrbEvent_eq : SPEEvent PMU_EVENT_BRB_FILTRATE = pure () := rfl

public theorem pmuBrbEvent_frame :
    Preserves (fun s : State => brbeFp.restore default s.regs) (PMUEvent PMU_EVENT_BRB_FILTRATE) :=
        by
  unfold PMUEvent PMUEvent__1
  simp only [speBrbEvent_eq,
    show (PMU_EVENT_BRB_FILTRATE == PMU_EVENT_INST_RETIRED) = false from rfl, Bool.and_false]
  simp only [bind_assoc, ite_bind_eq, pure_bind, Bool.false_eq_true, ite_false]
  simp only [Bind.bind, ForIn.forIn, ForIn'.forIn', IntRange.forIn']
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible refine (IsaWitness.Std.Kit.Core.SourceLoopFrames.int_range_loop_preserves _ _ _
        ?_ _ _ _)
    | with_reducible exact pmuCounter_frame _ _ _
    | intro value
  all_goals first | rw [IsaWitness.Std.Regime.haveAArch64_run]; rfl | rfl

end IsaWitness.Std.Exception.Iesb
