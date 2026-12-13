/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryPostPstate
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryProfileReads
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryBranchReads
import IsaWitness.ModelIface.Arch.Exception.Internal.EntryRestore
import IsaWitness.ModelIface.Arch.Exception.Internal.PcFrames
import IsaWitness.ModelIface.Arch.Exception.Internal.A64Tail
import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames
@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF
noncomputable section

/-! The exception vector branch and its SPE effects, composed with the post-entry PSTATE frames. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Core.ObservationFrame
open IsaWitness.Std.UserView.LocAlg

namespace IsaWitness.Std.Exception.Iesb
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 300000

omit hMF in
private abbrev postProj (s : State) := postFootprint.restore default s.regs

private theorem postDisj : postFootprint.Pairwise Disj := by unfold Disj; decide

private theorem speAddrWrite (v : Vector (BitVec 64) 32) :
    Preserves postProj (writeReg Register.SPESampleAddress v) := by
  intro s
  exact restore_copy_mem postDisj
      (show Loc.bVector_BitVec_64_32 .SPESampleAddress ∈ postFootprint by decide)
    default { s.regs with bank_Vector_BitVec_64_32 := fun _ => v } s.regs

private theorem speAddrValidWrite (v : Vector Bool 32) :
    Preserves postProj (writeReg Register.SPESampleAddressValid v) := by
  intro s
  exact restore_copy_mem postDisj
      (show Loc.bVector_Bool_32 .SPESampleAddressValid ∈ postFootprint by decide)
    default { s.regs with bank_Vector_Bool_32 := fun _ => v } s.regs

private theorem speB64Write (k : Bank_BitVec_64) (v : BitVec 64) (hk : Loc.bBitVec_64 k ∈
    postFootprint) :
    Preserves postProj (writeReg (Regs.ref_BitVec_64 k) v) :=
  write_b64_frame postDisj k v hk

private theorem speValidWrite (v : Bool) :
    Preserves postProj (writeReg Register.SPESamplePreviousBranchAddressValid v) := by
  intro s
  exact restore_copy_mem postDisj
      (show Loc.bBool .SPESamplePreviousBranchAddressValid ∈ postFootprint by decide)
    default { s.regs with bank_Bool := fun _ => v } s.regs

private theorem speClassWrite (v : BitVec 2) :
    Preserves postProj (writeReg Register.SPESampleClass v) := by
  intro s
  exact restore_copy_mem postDisj (show Loc.bBitVec_2 .SPESampleClass ∈ postFootprint by decide)
    default { s.regs with bank_BitVec_2 := fun _ => v } s.regs

private theorem speSubclassWrite (v : BitVec 8) :
    Preserves postProj (writeReg Register.SPESampleSubclass v) := by
  intro s
  exact restore_copy_mem postDisj (show Loc.bBitVec_8 .SPESampleSubclass ∈ postFootprint by decide)
    default { s.regs with bank_BitVec_8 := fun _ => v } s.regs

private theorem speOpTypeWrite (v : OpType) :
    Preserves postProj (writeReg Register.SPESampleOpType v) := by
  intro s
  exact restore_copy_mem postDisj (show Loc.field .SPESampleOpType ∈ postFootprint by decide)
    default { s.regs with SPESampleOpType := v } s.regs

private theorem profilingEnabled_post : Preserves postProj (StatisticalProfilingEnabled ()) :=
  fun s => congrArg (postFootprint.restore default) (profilingEnabled_regs s)

private theorem security_post : Preserves postProj (CurrentSecurityState ()) :=
  fun s => congrArg (postFootprint.restore default) (currentSecurity_regs s)

private theorem assert_post (b : Bool) (message : String) : Preserves postProj (ArmFull.assert b
    message) := by
  cases b <;> intro s <;> rfl

set_option maxHeartbeats 1100000 in
private theorem speException_post (target : BitVec 64) :
    Preserves postProj (SPEBranch target .BranchType_EXCEPTION false true) := by
  simp only [SPEBranch, SPEBranch__1, Bind.bind, ite_true]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact profilingEnabled_post
    | with_reducible exact security_post
    | with_reducible exact assert_post _ _
    | with_reducible exact speAddrWrite _
    | with_reducible exact speAddrValidWrite _
    | with_reducible exact speValidWrite _
    | with_reducible exact speClassWrite _
    | with_reducible exact speSubclassWrite _
    | with_reducible exact speOpTypeWrite _
    | solve | with_reducible apply speB64Write; decide
    | solve | intro s; with_reducible rfl
    | split
    | intro value
  all_goals rfl

private theorem hintBranch_post (hint : BranchType) :
    Preserves postProj (Hint_Branch hint) := by
  intro s
  exact restore_copy_mem postDisj (show Loc.field .Branchtypetaken ∈ postFootprint by decide)
    default { s.regs with Branchtypetaken := hint } s.regs

private theorem pcWrite_post (pc : BitVec 64) : Preserves postProj (writeReg Register._PC pc) := by
  intro s
  exact restore_copy_mem postDisj (show Loc.field ._PC ∈ postFootprint by decide)
    default { s.regs with _PC := pc } s.regs

private theorem branchTaken_post (taken : Bool) : Preserves postProj (writeReg
    Register.__BranchTaken taken) := by
  intro s
  exact restore_copy_mem postDisj (show Loc.field .«__BranchTaken» ∈ postFootprint by decide)
    default { s.regs with __BranchTaken := taken } s.regs

private theorem branchAddr_post (va : BitVec 64) (el : BitVec 2) :
    Preserves postProj (AArch64_BranchAddr va el) :=
  fun s => congrArg (postFootprint.restore default) (congrArg Prod.fst (branchAddr_rmte va el s))

private theorem usingA32_post : Preserves postProj (UsingAArch32 ()) :=
  fun s => by rw [usingAArch32_stateOf]

private theorem exceptionBranch_post (target : BitVec 64) :
    Preserves postProj (BranchTo target .BranchType_EXCEPTION false) := by
  have l32 : (BitVec.length target == 32) = false := rfl
  have l64 : (BitVec.length target == 64) = true := rfl
  have hb : (BranchType.BranchType_EXCEPTION == BranchType.BranchType_DIR ||
      (BranchType.BranchType_EXCEPTION == BranchType.BranchType_INDIR ||
        (BranchType.BranchType_EXCEPTION == BranchType.BranchType_DIRCALL ||
          (BranchType.BranchType_EXCEPTION == BranchType.BranchType_INDCALL ||
            BranchType.BranchType_EXCEPTION == BranchType.BranchType_RET)))) = false := by decide
  simp only [BranchTo, Sail.BitVec.length, l32, l64, hb, Bool.and_false, Bool.false_eq_true,
      ite_false, ite_true,
    bind_assoc, pure_bind]
  simp only [Bind.bind]
  repeat' first
    | with_reducible refine bind_preserves _ _ _ ?_ ?_
    | with_reducible refine ite_preserves _ _ _ _ ?_ ?_
    | with_reducible exact hintBranch_post _
    | with_reducible exact branchAddr_post _ _
    | with_reducible exact usingA32_post
    | with_reducible exact assert_post _ _
    | with_reducible exact pcWrite_post _
    | with_reducible exact branchTaken_post _
    | with_reducible exact speException_post _
    | intro value
  all_goals rfl

private theorem vecTail_post (vo : Int) : Preserves postProj (vecTail vo) := by
  unfold vecTail
  exact bind_preserves postProj _ _
    (fun s => congrArg (postFootprint.restore default) (vbarCurrent_regs s)) fun _ =>
        exceptionBranch_post _

public theorem post5_post (el : BitVec 2) (r : ExceptionRecord) (ret : BitVec 64) (off vo : Int)
    (spsr : BitVec 64) :
    Preserves (fun s : State => postFootprint.restore default s.regs)
      (post5 el r ret off false false vo spsr) := by
  rw [post5_split, p5R_split]
  exact bind_preserves postProj _ _ p5A_post fun _ =>
    bind_preserves postProj _ _
      (fun s => congrArg (postFootprint.restore default) (congrArg Prod.fst (nmi_rmte el s))) fun
          b =>
    bind_preserves postProj _ _ (p5N_post b) fun _ =>
    bind_preserves postProj _ _ p5M_post fun _ =>
    bind_preserves postProj _ _
      (fun s => congrArg (postFootprint.restore default) (congrArg Prod.fst (pan_rmte s))) fun b =>
    bind_preserves postProj _ _ (p5P_post b) fun _ =>
    bind_preserves postProj _ _ pstateTail_post fun _ => vecTail_post vo

end IsaWitness.Std.Exception.Iesb
