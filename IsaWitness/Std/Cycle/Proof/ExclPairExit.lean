/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.ExclReads64
public import IsaWitness.Std.Cycle.Proof.AlignErrorCalls
import all IsaWitness.Std.Kit.LoadStore.Align.Defs
import all IsaWitness.Std.Kit.Memory.Defs.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Defs.ExclStoreCU
import all IsaWitness.Std.Kit.LoadStore.BigEndian.Defs
import all IsaWitness.Std.Cycle.Proof.S3PartTakenFinalScoped
import all IsaWitness.Std.Model.SimdAccess.Defs
public import IsaWitness.Std.Cycle.Proof.ExclPairSuccess
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgsClose
import all IsaWitness.Std.Cycle.Proof.S3GapReadArgs
import all IsaWitness.Std.Cycle.Proof.S3CensusDefectScope
import all IsaWitness.Std.Cycle.Proof.S3CensusExclPair
import all IsaWitness.Std.Cycle.Proof.AccessOrdering
import all IsaWitness.Std.Cycle.Proof.EntryCycle387
import all IsaWitness.Std.Cycle.Proof.S3MemPremises
import all IsaWitness.Std.Cycle.Proof.S3TakenQ
import all IsaWitness.Std.Cycle.Proof.S3WithWriteV2
import all IsaWitness.Std.Cycle.Proof.S3ScopedV2
import all IsaWitness.Std.Cycle.Kit.Step.Defs.RunOK2
import all IsaWitness.Std.Cycle.Kit.RunOutcome.Internal.ProgRun
import all IsaWitness.Std.Base.Schema.Defs
import all IsaWitness.Std.Kit.LoadStore.Single
import all IsaWitness.Std.Kit.LoadStore.Single.Defs
import all IsaWitness.Std.Kit.Memory.Defs.ExclPairLoad

import all IsaWitness.Std.Cycle.Proof.S7Inventory
import all IsaWitness.Std.Forms.Table
import all IsaWitness.Std.Cycle.Proof.S3CensusFp
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.Cycle.Proof.S3CensusInventoryV2
import all IsaWitness.Std.Cycle.Proof.S3CensusSlowV2Proved
import all IsaWitness.Std.Cycle.Proof.S3PartTakenScoped
import all IsaWitness.Std.Cycle.OutcomeDefs
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Kit.EodCases.Defs
import all IsaWitness.Std.Base.Inventory.Defs
import all IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.LDXP
import all IsaWitness.Std.Forms.LoadStore.Exclusive.Bundle.LDAXP
open IsaWitness.Std.Forms.LoadStore.Exclusive
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle IsaWitness.Std.LdstKit
open IsaWitness.Std.Forms.AddSubShift
namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
public section
variable {W : Footprint} {x : State}

open IsaWitness.Std.LdstKit.ExclPairLoad IsaWitness.Std.LdstKit.ExclStoreCU
namespace AccessExit

private theorem stopAtEL0 : AccessExit W x (.raise fun _ => .Error_ExceptionTaken ()) := by
  intro G _ t _ hi u
  have hw := (execInv_iff.1 (execInvW_iff.1 hi.1).1).1
  rw [Prog.run_raise]
  refine ⟨fun _ eq => ?_, fun eq => ?_⟩
  · cases eq; exact fun _ _ => rfl
  · cases eq; exact fun ne => (ne hw.1.1.user.el0).elim

private theorem checkedBase (rn : BitVec 5) {k : BitVec 64 → Prog}
    (h : ∀ addr, AccessExit W x (k addr)) : AccessExit W x (baseProg rn k) := by
  unfold baseProg
  split
  · unfold spCheckProg
    apply closed.bump
    apply skipSites
    apply closed.test
    · exact callNext (fun _ _ hi => spAlignmentFault_projection hi)
        (fun _ => peekAt fun _ => h _)
    · exact peekAt fun _ => h _
  · exact peekAt fun _ => h _

theorem exclPairLoad (ctx : GapCtx W x) (hd : W.Pairwise Exception.Disj)
    (hw : ∀ i, Loc.gpr i ∈ W) (reads : ErrorCalls W [.read] x @PartTakenTerm)
    (sets : ErrorCalls W [.setExclusive] x @PartTakenTerm)
    (ar : Bool) (sz : Nat) (unk : Bool) (rn rt rt2 : BitVec 5) :
    AccessExit W x (exclLoadPairProg ar sz unk rn rt rt2) := by
  have spe := ProfileOrder.speReturns (ExclPairLoad.exclArBit ar) 1#1 0#1 true
  unfold exclLoadPairProg Mem.accExLDSTProg Mem.accDescProg
  apply closed.bump
  apply closed.bump
  apply choice
  · intro _ _; exact ⟨_, rfl⟩
  intro D
  apply skipSites
  apply peekAt
  intro r
  let a := Mem.accExLDST0 .MemOp_LOAD ar (rn.toNat != 31) D r
  apply checkedBase
  intro addr
  refine callNext (fun t q hi => (sets _ t (by exact List.mem_singleton_self _) hi q).1 (fun h => h))
    fun _ => ?_
  split
  · split
    · refine choice (by trivial) fun v => of_fpStop (FpStop.of_returns (setX_returns rt v spe))
    · intro G hG t hg
      exact (show False from (hG.1 t hg).1.1.1).elim
  · split
    · refine callNext (fun t q hi => (reads _ t (by exact List.mem_singleton_self _) hi q).1 (fun h => h))
        fun data => ?_
      unfold BigEnd.bigEndProg
      apply closed.bump
      apply skipSites
      apply peekAt
      intro regs
      split <;> exact of_fpStop (FpStop.of_returns (setX_returns rt _ (setX_returns rt2 _ spe)))
    · dsimp only
      split
      · refine callWith (fun _ _ hi => alignmentAbort_projection hi addr a rfl rfl) ?_
        intro s _ _ v t eq
        exact (S3CensusExclPair.alignmentAbort_ne_ok addr a s t v eq).elim
      · rename_i aligned
        exact exclReads64 ctx hd hw reads rt rt2 addr a rfl rfl (by simpa using aligned) spe

theorem exclPairDecode (ctx : GapCtx W x) (hd : W.Pairwise Exception.Disj)
    (hw : ∀ i, Loc.gpr i ∈ W) (reads : ErrorCalls W [.read] x @PartTakenTerm)
    (sets : ErrorCalls W [.setExclusive] x @PartTakenTerm)
    (b ar : Bool) (sz : Nat) (rn rt rt2 : BitVec 5) :
    AccessExit W x (exclLoadPairCUProg b ar sz rn rt rt2) := by
  have good (u : Bool) := eodW b (exclPairLoad ctx hd hw reads sets ar sz u rn rt rt2)
  unfold exclLoadPairCUProg cuStep
  split
  · refine choice (by change (0 : Int) ≤ 2; decide) fun rank => ?_
    split
    · exact eodW b stopAtEL0
    · exact eodW b AccessExit.undefined
    · apply good
  · exact good false

end AccessExit

@[expose] noncomputable def formsExclPair : List Form := [LDXP.form, LDAXP.form]

private theorem pairInventory {f : Form} {w : FormWitness f} (mem : f ∈ formsExclPair)
    (canon : fullInventory f = some w) :
    (CallKind.read ∈ w.effects.calls ∧ CallKind.setExclusive ∈ w.effects.calls) ∧
    (∀ i, Loc.gpr i ∈ w.effects.writes) ∧
    ∀ (W : Footprint) (x : State), GapCtx W x → W.Pairwise Exception.Disj →
      (∀ i, Loc.gpr i ∈ W) → Loc.bInt .SEE ∈ W →
      ErrorCalls W [.read] x @PartTakenTerm → ErrorCalls W [.setExclusive] x @PartTakenTerm →
      ∀ cs ∈ w.spec.cases, ∀ (R : Type) [SailReal R] v, AccessExit W x (cs.prog R v) := by
  simp only [formsExclPair, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · change some LDXP.witness = some w at canon
    obtain rfl := Option.some.inj canon
    refine ⟨by decide +kernel, ?_, ?_⟩
    · intro i
      change Loc.gpr i ∈ userLocs ++ [Loc.bInt .SEE]
      simp [userLocs, List.mem_finRange]
    · intro W x ctx hd hw hs reads sets cs hc R _ v
      refine AccessExit.eodCases (D := LDXP.prog) (v := v) hd hs ?_ cs hc
      intro b
      exact AccessExit.exclPairDecode ctx hd hw reads sets b _ _ _ _ _
  · change some LDAXP.witness = some w at canon
    obtain rfl := Option.some.inj canon
    refine ⟨by decide +kernel, ?_, ?_⟩
    · intro i
      change Loc.gpr i ∈ userLocs ++ [Loc.bInt .SEE]
      simp [userLocs, List.mem_finRange]
    · intro W x ctx hd hw hs reads sets cs hc R _ v
      refine AccessExit.eodCases (D := LDAXP.prog) (v := v) hd hs ?_ cs hc
      intro b
      exact AccessExit.exclPairDecode ctx hd hw reads sets b _ _ _ _ _

theorem exclPairExit {inv : InventoryWitnesses} {s : State} {c : Translate.Cfg} {acc : AccessDescriptor}
    {real : Type} [SailReal real] [SailReal.Laws real] (H : S3Hyp inv s c acc)
    {sF sX r : State} {drawn : __InstrEnc × BitVec 32} {word : BitVec 32}
    {d : DecodedForm inv} {cs : Case d.witness.spec.Fields}
    (reach : ReachExec s sF sX drawn word) (form : ExecForm real inv word sX r d cs)
    (args : (cs.prog real d.fields).CallArgs @LandScopeQ357S (fun _ => True))
    (mem : d.form ∈ formsExclPair) : FormExitFP (cs.prog real d.fields) sX r := by
  have canon := H.invCanon _ _ d.inInv
  obtain ⟨⟨read, set⟩, hwrites, body⟩ := pairInventory mem canon
  have cen := S3PartTakenCensusV2.inventory_census2_v2 S3CensusSlowV2.censusSlowV2_proved _ _ canon
  have structural := cen.2.2.2.1 real cs form.1 d.fields
  have scope : (cs.prog real d.fields).CallArgs @ErrorCallQ (fun _ => True) :=
    Prog.CallArgs.and args structural
  let W := censusWritesFp d.witness
  have hw (i : Fin 31) : Loc.gpr i ∈ W := by
    apply mem_censusWritesFp_of (hwrites i)
    unfold censusLocs
    rw [s3DataLocs_eq]
    simp [List.mem_finRange]
  have reads : ErrorCalls W [.read] sX @PartTakenTerm :=
    censusErrorCalls d H reach @PartTakenTerm (by simpa using read) (by decide +kernel)
  have sets : ErrorCalls W [.setExclusive] sX @PartTakenTerm :=
    censusErrorCalls d H reach @PartTakenTerm (by simpa using set) (by decide +kernel)
  obtain ⟨ctx,hi⟩ := formGapCtx H reach form
  exact body W sX ctx cen.1.2.2.2.1 hw List.mem_insert_self reads sets cs form.1 real d.fields
    _ scope r trivial hi

end
end IsaWitness.Std.Cycle.Proof
