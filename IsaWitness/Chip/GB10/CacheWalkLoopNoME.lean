/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.CacheWalkKind
public import IsaWitness.Chip.GB10.CacheWalkLeafNoME
public import IsaWitness.Std.Arch.Translate.Internal.L2.S1Top
import all IsaWitness.Std.Arch.Translate.Internal.L2.S1Top
import all IsaWitness.Std.Arch.Translate.Internal.L2.Loop

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Translate.Loop.StageLoopBodies

namespace IsaWitness.Chip.GB10.CacheMaintenance
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2800000
set_option Elab.async false

/-- The first actual stage-one loop iteration either returns the architectural
fault or finishes with the original registers. A backed descriptor update
swaps the expected value, so that branch also finishes without a retry. -/
theorem backedCacheLoop {s s0 t : State} {va : BitVec 64} {c : Cfg} {wp0 w : S1TTWParams}
    (H : L4Hyp s s0 va c wp0 w) (acc : AccessDescriptor) (aligned : Bool)
    (el : acc.el = EL0) (ns : acc.ss = .SS_NonSecure)
    (kind : acc.acctype = .AccessType_DC ∨ acc.acctype = .AccessType_IC ∨ acc.acctype = .AccessType_DCZero)
    (range : ∃ a, c.vaOutOfRange a va = false) (epd : c.epd = false) (ha : w.ha = 1#1)
    (same : t.regs = s0.regs)
    (backing : ∀ a ∈ (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).1, DescPresent t a)
    (da : AccessDescriptor) (dip : AddressDescriptor) (desc : BitVec 128)
    (f : FaultRecord) (md nd : BitVec 128) (b1 b2 : Bool) (ws : TTWState)
    (initial : f.statuscode = .Fault_None) :
    RunsE (ArmFull.sailUntilFuelM 1048576 s1_loop0_condition (da, dip, desc, f, md, nd, b1, b2, ws)
      (s1_loop0_body c.regime va aligned acc w (w.txsz.toNat : Int) (w.txsz.toNat : Int))) t
      (fun result endState => endState.regs = t.regs ∧
        ∃ lvl d, LeafState (envOf H) lvl d result.2.2.2.2.2.2.2.2)
      (fun _ endState => endState.regs = t.regs) := by
  have noFetch : (acc.acctype == .AccessType_IFETCH) = false := by
    rcases kind with h | h | h <;> rw [h] <;> rfl
  have d128 : (w.d128 == 1#1) = false := by rw [H.zero.1]; decide
  refine RunsE.untilStep 1048575 ?_
  simp only [s1_loop0_body, Int.lt_irrefl, gt_iff_lt, decide_false, Bool.false_eq_true, ite_false, d128]
  have walk := backedCacheWalk c w c.regime acc va s0 t (envOf H) permRel
    (fun p tp d p' h hp => permRel_step p p' tp d h hp)
    (mkS1Env H maRel _ (opRel c) (opOk H) acc ns range) same ns ha epd (startLevel_le c)
    f initial backing
  refine RunsE.bind (RunsE.bind (RunsE.mono (RunsE.lift walk)
    (fun r t1 hr => RunsE.pure ?_) (fun _ _ h => h)))
  obtain ⟨evs, frame, _, out⟩ := hr
  revert out
  cases path : (c.walkFrom (memOf t) va 4 c.startLevel c.tableBase0 {}).2 with
  | error kL =>
    obtain ⟨k, level⟩ := kL
    intro out
    simp only [WalkOut] at out
    dsimp only
    have faulted : (r.1.statuscode != Fault.Fault_None) = true := by
      rw [out]; cases k <;> rfl
    simp only [faulted, ite_true]
    exact RunsE.bind (RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun _ _ g =>
      RunsE.throw (g.1.trans frame.1)))
  | ok leaf =>
    obtain ⟨lvl, a, d, tp⟩ := leaf
    intro out
    simp only [WalkOut] at out
    obtain ⟨status, addr, slot, checkedLeaf, _, _, _⟩ := out
    obtain ⟨wf, ad, state, physical⟩ := r
    simp only at status addr slot checkedLeaf
    subst physical
    dsimp only
    have normal : (({f with level := (lvl : Int)} : FaultRecord).statuscode != Fault.Fault_None) = false := by
      show (f.statuscode != Fault.Fault_None) = false
      rw [initial]
      rfl
    rw [status]
    simp only [normal, noFetch, Bool.false_eq_true, ite_false]
    have hs1 := frame.1.trans same
    refine RunsE.bind (RunsE.bind (RunsE.lift ((cacheAlignment_runs acc aligned w.ntlsmd state.memattrs t1 noFetch).mono
      fun misaligned u g => ?_)))
    let current := if misaligned then {f with statuscode := .Fault_Alignment, level := (lvl : Int)}
      else {f with level := (lvl : Int)}
    change RunsE ((if (current.statuscode == .Fault_None) = true then _ else _) >>= _) u _ _
    refine RunsE.bind (RunsE.mono (P := fun _ after => Frame t1 after)
      (RunsE.ite (fun _ => RunsE.lift ((cachePermissions_runs H acc current state el ns kind (g.1.trans hs1)).mono
        (fun _ _ g2 => g.trans g2))) (fun _ => RunsE.pure g))
      (fun checked t2 g2 => ?_) (fun _ _ h => h))
    have hs2 := g2.1.trans hs1
    simp only [ha, beq_self_eq_true, ite_true]
    refine RunsE.bind (RunsE.lift (Runs.regsRuns (afAllowed_ok checked s0) hs2 fun af t3 g3 _ => ?_))
    have hs3 := g3.1.trans hs2
    refine RunsE.bind (RunsE.bind (RunsE.lift (Runs.regsRuns (dbAllowed_ok checked s0) hs3 fun db t4 g4 _ => ?_)))
    have hs4 := g4.1.trans hs3
    refine RunsE.pure ?_
    generalize slotEq : Sail.BitVec.updateSubrange (Sail.BitVec.updateSubrange desc 63 0 d) 127 64 Zeros = D
    -- The status of the DB update is irrelevant to termination once the CAS is backed.
    simp only [pure_bind, Bool.and_true]
    generalize rwDirty : (db && (w.hd == 1#1) &&
      (w.pie == 1#1 || BitVec.setWidth 1 (BitVec.join1 [BitVec.access D 51]) == 1#1) &&
      acc.write && !(acc.acctype == AccessType.AccessType_AT ||
        (acc.acctype == AccessType.AccessType_IC || acc.acctype == AccessType.AccessType_DC))) = dirty
    have update : ∀ x y : Bool, (if y = true then Sail.BitVec.update (if x = true then Sail.BitVec.update D 10 (Bit 1#1)
        else D) 7 (Bit 0#1) else if x = true then Sail.BitVec.update D 10 (Bit 1#1) else D) =
        applyDescriptorFlags D x y := by
      intro x y; cases x <;> cases y <;> rfl
    simp only [update]
    by_cases unchanged : applyDescriptorFlags D af dirty = D
    · simp only [unchanged, bne_self_eq_false, Bool.false_eq_true, ite_false, pure_bind]
      refine RunsE.pure (RunsE.pure ?_)
      unfold s1_loop0_condition
      refine RunsE.pure ?_
      simp only [beq_self_eq_true, Bool.true_or, ite_true]
      exact ⟨hs4.trans same.symm, lvl, d, checkedLeaf⟩
    · have changed : (applyDescriptorFlags D af dirty != D) = true := by simp [unchanged]
      simp only [changed, ite_true]
      refine RunsE.bind (RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ 1619) fun _ t5 g5 =>
        RunsE.liftFrame (FrameOk.undefAD _) fun _ t6 g6 => ?_)))
      have hs6 := g6.1.trans (g5.1.trans hs4)
      refine RunsE.bind (RunsE.lift (Runs.regsFrameOk (accTTE_ok H acc) hs6 fun tte t7 g7 => ?_))
      have hs7 := g7.1.trans hs6
      refine RunsE.bind (RunsE.mono (P := fun b u => Frame t7 u ∧ b = false)
        (RunsE.ite (fun hr => RunsE.lift (Runs.regsRuns ((envOf H).el2 (by simpa using hr)) hs7
          fun b u gu hb => ⟨gu, hb⟩)) (fun _ => RunsE.pure ⟨Frame.refl t7, rfl⟩))
        (fun b t8 hb => ?_) (fun _ _ h => h))
      obtain ⟨g8, rfl⟩ := hb
      simp only [Bool.false_eq_true, ite_false, pure_bind]
      have hF8 := frame.trans (g2.trans (g3.trans (g4.trans (g5.trans (g6.trans (g7.trans g8)))))).ev
      have hs8 := hF8.1.trans same
      have hmo : memOf t8 = memOf t := by unfold memOf; rw [hF8.2.1]
      obtain ⟨read, value⟩ := walkFrom_leaf_read c (memOf t) va 4 c.startLevel c.tableBase0 {} lvl a d tp path
      have present : DescPresent t8 ad.paddress.address.toNat := by
        have hp := backing a read
        unfold DescPresent at hp ⊢
        rw [hF8.2.1, addr]
        exact hp
      have low : D = d.setWidth 128 := by rw [← slotEq, slot_def]
      have expected : readDesc (memOf t8) (w.ee == 1#1) ad.paddress.address.toNat =
          Sail.BitVec.extractLsb D 63 0 := by
        rw [hmo, addr, ← H.fields.2.2.1, ← value, low, extract_low]
      rw [show applyDescriptorFlags D af dirty = (updVal d af dirty).setWidth 128 by rw [low, apply_setWidth]]
      refine RunsE.bind (RunsE.bind (RunsE.lift (Runs.mono (memSwap_ok w.ee _ _ tte ad _ checked t8
        (fun u hu => (envOf H).rme u (hu.trans hs8)) present expected) fun r t9 hr9 => ?_)))
      obtain ⟨rfl, rd, wr, _, _, regs, _⟩ := hr9
      refine RunsE.pure (RunsE.pure (RunsE.pure (RunsE.pure ?_)))
      unfold s1_loop0_condition
      refine RunsE.pure ?_
      simp only [extract_low, slot_def, beq_self_eq_true, Bool.or_true, ite_true]
      exact ⟨regs.trans hF8.1, lvl, d, checkedLeaf⟩

end IsaWitness.Chip.GB10.CacheMaintenance
end
