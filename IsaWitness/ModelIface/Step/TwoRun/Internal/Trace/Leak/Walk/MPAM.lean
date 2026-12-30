/-
Copyright (c) 2026 IsaWitness contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Pair
public import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Oracle
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.Leak.Walk.Devices
public import IsaWitness.ModelIface.Step.Shims

/-! Paired MPAM and access descriptor queries. -/


variable [IsaWitness.ModelIface.Step.StepFacts]
section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure

@[expose] public section

#scoped_call_slice ArmFull.Functions.GenMPAMatEL
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 12 by walk_query_step
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure

@[expose] public section

#scoped_call_slice ArmFull.Functions.GenMPAMatEL
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 12 by walk_query_step
end
end

section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure

@[expose] public section

#scoped_call_slice ArmFull.Functions.GenMPAMatEL
  using Checked as C6WalkQueryLeaf reusing [C6WalkOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 6 by walk_query_step

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
theorem C6WalkQueryLeaf.genMpamGpr (el : BitVec 2) :
    Checked (_root_.ArmFull.Functions.GenMPAMatEL .AccessType_GPR el) := by
  unfold _root_.ArmFull.Functions.GenMPAMatEL
  refine checkedRunE (checkedBindE ?_ (fun _ => ?_))
  · exact checkedBindE (checkedLiftE (pairedOccLabel 768))
      (fun label => checkedLiftE (checkedUnknownVector label 2))
  · refine checkedBindE (checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.SecurityStateAtEL el)) ?_
    intro security
    dsimp only
    walk_query_step
    · change CheckedE (do
        let p ← liftM (ArmFull.readReg Register.PSTATE)
        liftM (_root_.ArmFull.Functions.ELFromM32 p.M) : SailME MPAMinfo (Bool × BitVec 2))
      refine checkedPstateBindE (fun _ => rfl) fun p => ?_
      exact checkedLiftE (C6WalkQueryLeaf.ArmFull.Functions.ELFromM32 p.M)
    · exact checkedExceptCont _ _ (fun _ => checkedPureE _)
    · exact checkedPureE _
    · refine checkedExceptCont _ _ ?_
      intro pair
      walk_query_step

end
end

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Leak
set_option autoImplicit false
set_option maxHeartbeats 500000

theorem checkedGprDescriptorFromNew (op : MemOp) (nt privileged checkTag : Bool)
    (newDescriptor : Checked (NewAccDesc .AccessType_GPR)) :
    Checked (CreateAccDescGPR op nt privileged checkTag) := by
  unfold CreateAccDescGPR
  refine checkedBind newDescriptor fun desc => ?_
  have readEl :
      Checked (if !privileged then (pure EL0 : SailM (BitVec 2)) else
        do let p ← ArmFull.readReg Register.PSTATE; pure p.EL) := by
    split
    · exact pairedPure _
    · exact checkedPstateEl
  refine checkedBind readEl fun el => ?_
  dsimp only
  refine checkedBind (checkedBind (checkedFeature .FEAT_TME) fun haveTme => ?_) fun _ => pairedPure
      _
  split
  · exact checkedBind (checkedRegRead Register.TSTATE
                       (fun h => (congrArg Register.TSTATE.get h).symm))
      (fun _ => pairedPure _)
  · exact pairedPure _

theorem checkedNewDescriptorFromQueries (kind : AccessType)
    (security : ∀ el, Checked (SecurityStateAtEL el))
    (mpam : Checked (GenMPAMcurEL kind)) : Checked (NewAccDesc kind) := by
  unfold NewAccDesc
  refine checkedBind (checkedBind (pairedOccLabel _) fun label =>
    C6WalkOracleLeaf.ArmFull.Functions.undefined_AccessDescriptor label ()) fun desc => ?_
  have readTwice : Checked (do
      let p ← ArmFull.readReg Register.PSTATE
      let q ← ArmFull.readReg Register.PSTATE
      pure (p.EL, q.EL) : SailM (BitVec 2 × BitVec 2)) :=
    pairedPublicStep (result := fun r => (r.PSTATE.EL, r.PSTATE.EL)) (step := id) (fun _ => rfl)
      (fun h => ⟨(congrArg (fun r : Regs => (r.PSTATE.EL, r.PSTATE.EL)) h).symm, h⟩)
  let finish (el₁ el₂ : BitVec 2) : SailM AccessDescriptor := do
    let sec ← SecurityStateAtEL el₂
    let info ← GenMPAMcurEL kind
    pure { desc with
      acctype := kind, el := el₁, ss := sec,
      acqsc := false, acqpc := false, relsc := false, limitedordered := false,
      exclusive := false, rcw := false, rcws := false, atomicop := false,
      nontemporal := false, read := false, write := false, pan := false, nonfault := false,
      firstfault := false, first := false, contiguous := false, streamingsve := false,
      ls64 := false, mops := false, a32lsmd := false, tagchecked := false,
      tagaccess := false, transactional := false, mpam := info, noret := false }
  change Checked (do
    let p ← ArmFull.readReg Register.PSTATE
    let q ← ArmFull.readReg Register.PSTATE
    finish p.EL q.EL)
  have groupedEl : (do
      let p ← ArmFull.readReg Register.PSTATE
      let q ← ArmFull.readReg Register.PSTATE
      finish p.EL q.EL) =
        ((do let p ← ArmFull.readReg Register.PSTATE; let q ← ArmFull.readReg Register.PSTATE
             pure (p.EL, q.EL) : SailM (BitVec 2 × BitVec 2)) >>= fun pair => finish pair.1 pair.2)
             := by
    simp only [bind_assoc, pure_bind]
  rw [groupedEl]
  refine checkedBind readTwice fun pair => ?_
  exact checkedBind (security pair.2) fun _ => checkedBind mpam fun _ => pairedPure _
end

@[expose] public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem checkedCurrentMPAM (kind : AccessType)
    (gen : ∀ el, Checked (GenMPAMatEL kind el)) : Checked (GenMPAMcurEL kind) := by
  have exactRead : GenMPAMcurEL kind =
      ((do let p ← ArmFull.readReg Register.PSTATE; pure p.EL : SailM (BitVec 2)) >>= GenMPAMatEL
       kind) :=
        by
    simp only [GenMPAMcurEL, bind_assoc, pure_bind]
  rw [exactRead]
  exact checkedBind checkedPstateEl gen

theorem checkedGicDescriptorFromQueries
    (security : ∀ el, Checked (SecurityStateAtEL el))
    (gen : ∀ el, Checked (GenMPAMatEL .AccessType_GPR el)) :
    Checked (CreateAccDescGPR .MemOp_LOAD false true false) :=
  checkedGprDescriptorFromNew _ _ _ _
    (checkedNewDescriptorFromQueries _ security (checkedCurrentMPAM _ gen))
end
