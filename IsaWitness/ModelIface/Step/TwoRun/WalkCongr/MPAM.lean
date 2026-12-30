/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.WalkCongr.Oracle
import IsaWitness.ModelIface.Step.Projection.Internal.ScopedCallGraph
public import IsaWitness.ModelIface.Step.Shims

/-!
# Walk Congruence (b) W2 — MPAM & Access Descriptor Queries

Replays `Leak/Walk/MPAM.lean` under `WalkCongr` (`GenMPAMatEL`, `CreateAccDescGPR`, `NewAccDesc`,
`GenMPAMcurEL`, `congrGicDescriptorFromQueries`).
-/

variable [IsaWitness.ModelIface.Step.StepFacts]
noncomputable section
@[expose] public section

open IsaWitness.ModelIface.Step.TwoRun.WalkCongr
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure
set_option linter.unusedSectionVars false

#scoped_call_slice ArmFull.Functions.GenMPAMatEL
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.GenMPAMatEL
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 12 by walk_congr_step

#scoped_call_slice ArmFull.Functions.GenMPAMatEL
  using WalkCongr as WalkCongrLeaf reusing [WalkCongrOracleLeaf]
  inlining [ArmFull.Functions.ImpDefBool, ArmFull.Functions.__IMPDEF_boolean,
    ArmFull.Functions.ImpDefInt, ArmFull.Functions.__IMPDEF_integer,
    ArmFull.Functions.ImpDefBits, ArmFull.Functions.__IMPDEF_bits]
  take 6 by walk_congr_step

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 16000 in
theorem WalkCongrLeaf.genMpamGpr (el : BitVec 2) :
    WalkCongr (_root_.ArmFull.Functions.GenMPAMatEL .AccessType_GPR el) := by
  unfold _root_.ArmFull.Functions.GenMPAMatEL
  refine congrRunE (congrBindE ?_ (fun _ => ?_))
  · exact congrBindE (congrLiftE (congrOccLabel 768))
      (fun label => congrLiftE (congrUnknownVector label 2))
  · refine congrBindE (congrLiftE (WalkCongrLeaf.ArmFull.Functions.SecurityStateAtEL el)) ?_
    intro security
    dsimp only
    walk_congr_step
    · change WalkCongrE (do
        let p ← liftM (ArmFull.readReg Register.PSTATE)
        liftM (_root_.ArmFull.Functions.ELFromM32 p.M) : SailME MPAMinfo (Bool × BitVec 2))
      refine congrPstateBindE (fun _ => rfl) fun p => ?_
      exact congrLiftE (WalkCongrLeaf.ArmFull.Functions.ELFromM32 p.M)
    · exact congrExceptCont _ _ (fun _ => congrPureE _)
    · exact congrPureE _
    · refine congrExceptCont _ _ ?_
      intro pair
      walk_congr_step

set_option maxHeartbeats 500000 in
theorem congrGprDescriptorFromNew (op : MemOp) (nt privileged checkTag : Bool)
    (newDescriptor : WalkCongr (NewAccDesc .AccessType_GPR)) :
    WalkCongr (CreateAccDescGPR op nt privileged checkTag) := by
  unfold CreateAccDescGPR
  refine congrBind newDescriptor fun desc => ?_
  have readEl :
      WalkCongr (if !privileged then (pure EL0 : SailM (BitVec 2)) else
        do let p ← ArmFull.readReg Register.PSTATE; pure p.EL) := by
    split
    · exact congrPure _
    · exact congrPstateEl
  refine congrBind readEl fun el => ?_
  dsimp only
  refine congrBind (congrBind (congrFeature .FEAT_TME) fun haveTme => ?_) fun _ => congrPure _
  split
  · exact congrBind (congrRegRead Register.TSTATE (fun h => h.tstate)) (fun _ => congrPure _)
  · exact congrPure _

theorem congrNewDescriptorFromQueries (kind : AccessType)
    (security : ∀ el, WalkCongr (SecurityStateAtEL el))
    (mpam : WalkCongr (GenMPAMcurEL kind)) : WalkCongr (NewAccDesc kind) := by
  unfold NewAccDesc
  refine congrBind (congrBind (congrOccLabel _) fun label =>
    WalkCongrOracleLeaf.ArmFull.Functions.undefined_AccessDescriptor label ()) fun desc => ?_
  have readTwice : WalkCongr (do
      let p ← ArmFull.readReg Register.PSTATE
      let q ← ArmFull.readReg Register.PSTATE
      pure (p.EL, q.EL) : SailM (BitVec 2 × BitVec 2)) :=
    congrRegStep (result := fun r => (r.PSTATE.EL, r.PSTATE.EL)) (step := id) (fun _ => rfl)
      (fun h => ⟨by simpa [publicPstate] using congrArg (fun p => (p.EL, p.EL)) h.pstate, h⟩)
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
  change WalkCongr (do
    let p ← ArmFull.readReg Register.PSTATE
    let q ← ArmFull.readReg Register.PSTATE
    finish p.EL q.EL)
  have groupedEl : (do
      let p ← ArmFull.readReg Register.PSTATE
      let q ← ArmFull.readReg Register.PSTATE
      finish p.EL q.EL) =
        ((do let p ← ArmFull.readReg Register.PSTATE; let q ← ArmFull.readReg Register.PSTATE
             pure (p.EL, q.EL) : SailM (BitVec 2 × BitVec 2)) >>=
          fun pair => finish pair.1 pair.2) := by
    simp only [bind_assoc, pure_bind]
  rw [groupedEl]
  refine congrBind readTwice fun pair => ?_
  exact congrBind (security pair.2) fun _ => congrBind mpam fun _ => congrPure _

theorem congrCurrentMPAM (kind : AccessType)
    (gen : ∀ el, WalkCongr (GenMPAMatEL kind el)) : WalkCongr (GenMPAMcurEL kind) := by
  have exactRead : GenMPAMcurEL kind =
      ((do let p ← ArmFull.readReg Register.PSTATE; pure p.EL : SailM (BitVec 2)) >>=
        GenMPAMatEL kind) := by
    simp only [GenMPAMcurEL, bind_assoc, pure_bind]
  rw [exactRead]
  exact congrBind congrPstateEl gen

theorem congrGicDescriptorFromQueries
    (security : ∀ el, WalkCongr (SecurityStateAtEL el))
    (gen : ∀ el, WalkCongr (GenMPAMatEL .AccessType_GPR el)) :
    WalkCongr (CreateAccDescGPR .MemOp_LOAD false true false) :=
  congrGprDescriptorFromNew _ _ _ _
    (congrNewDescriptorFromQueries _ security (congrCurrentMPAM _ gen))


