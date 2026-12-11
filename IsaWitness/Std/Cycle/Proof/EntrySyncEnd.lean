/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S3Parts
import IsaWitness.Std.Cycle.Proof.S3SyncEnd
import IsaWitness.Std.Cycle.Proof.S3Interrupt
public import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
public import IsaWitness.Std.Cycle.Proof.S5EndOfInstr
import all IsaWitness.Std.Cycle.Proof.S3Parts
import all IsaWitness.Std.Cycle.Proof.S5EndOfInstr
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import IsaWitness.Std.Arch.Exception.Internal.EntryIesbSuffix
import IsaWitness.Std.Arch.Exception.Internal.EntryCuts
import IsaWitness.Std.Arch.Exception.Internal.Post5Split
import IsaWitness.Std.Arch.Exception.Internal.Post5Tail
import IsaWitness.Std.Model.UserView.LocAlg
import IsaWitness.Std.UserView.Cycle.Internal.CycleEntryEpilogue
import IsaWitness.Std.Arch.Exception.Internal.RdFrames
import IsaWitness.Std.Arch.Exception.Internal.EsrTrace
import IsaWitness.Std.Kit.Memory.Internal.MpamEL0

/-!
# Shared post-entry end (`entry_syncEnd`)

After an observed EL0 → EL1/EL2 entry, the cycle epilogue `userEnd` succeeds, its result is the
`EndOfInstructionPost` of the entry's end state (`__BranchTaken` is set by the entry's final `BranchTo`, so the PC
stays at the vector), FAR is kept and the EDSCR status is the entry state's.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.SimdAccess IsaWitness.Std.Mem
open IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Exception

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-! ## `__BranchTaken` after entry -/

private def EndsTaken {α : Type} (x : SailM α) : Prop :=
  ∀ s v t, x s = .ok v t → Register.__BranchTaken.get t.regs = true

private theorem endsTaken_bind {α β : Type} {m : SailM α} {k : α → SailM β} (h : ∀ v, EndsTaken (k v)) :
    EndsTaken (m >>= k) := by
  intro s v t hrun
  simp only [bind, EStateM.bind] at hrun
  split at hrun
  · exact h _ _ _ _ hrun
  · cases hrun

private theorem endsTaken_write : EndsTaken (writeReg Register.__BranchTaken true) := by
  intro s v t h
  cases h
  rfl

private theorem branchTo_taken {n : Nat} (target : BitVec n) (bt : BranchType) (c : Bool) :
    EndsTaken (BranchTo target bt c) := by
  unfold BranchTo
  refine endsTaken_bind fun _ => ?_
  dsimp only
  split <;> exact endsTaken_bind fun _ => endsTaken_write

private theorem vecTail_taken (vo : Int) : EndsTaken (Exception.vecTail vo) := by
  unfold Exception.vecTail
  exact endsTaken_bind fun _ => branchTo_taken _ _ _

private theorem post5_taken (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (vo : Int)
    (spsr : BitVec 64) : EndsTaken (Exception.post5 el rec ret off false false vo spsr) := by
  rw [Exception.post5_split, Exception.p5R_split]
  repeat' (first | exact vecTail_taken _ | apply endsTaken_bind; intro _)

/-- After an observed entry: `__BranchTaken` is set and EDSCR is the entry state's. -/
private theorem entry_cut_facts (el : BitVec 2) (hel : el ≠ 0#2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (e tE : State) (ctx : Exception.Iesb.EntryCtx el e) (quiet : Exception.CatchQuiet e)
    (hrun : AArch64_TakeException el rec ret off e = .error (.User (.Error_ExceptionTaken ())) tE) :
    Register.__BranchTaken.get tE.regs = true ∧ Register._EDSCR.get tE.regs = Register._EDSCR.get e.regs := by
  obtain ⟨s2, u, w, hr, hm, hs, same⟩ :=
    Exception.Iesb.takeException_segment el rec ret off e tE ctx quiet _ hrun
  have path : Exception.EntrySeg2 el rec ret off e _ w := ⟨s2, u, hr, hm, hs⟩
  obtain ⟨s2', u', vo, u3, spsr, u3', rec', u4, u5, u6, h2r, hmz, hvo, hsp, -, h4, h5, h6, hw6, -, -⟩ :=
    Exception.takeException_cuts_of_segment el rec ret off e ctx quiet _ w path
  have hregs : tE.regs = w.regs := congrArg Prod.fst same
  refine ⟨?_, ?_⟩
  · rw [hregs, hw6]
    exact post5_taken el rec' ret off vo spsr u5 () u6 h6
  · exact takeException_preserves_edscr el hel rec ret off e tE ctx quiet hrun

/-! ## Control registers kept by entry -/

private def keptControls (r : Regs) := (r.FeatureImpl, Register.SCR_EL3.get r, Register.MDSCR_EL1.get r,
  Register.SPESampleInFlight.get r, Register.ShouldAdvanceIT.get r)

private def changesKept (loc : Loc) : Bool :=
  decide (loc = .field .FeatureImpl ∨ loc = .bBitVec_64 .SCR_EL3 ∨ loc = .bBitVec_64 .MDSCR_EL1 ∨
    loc = .bBool .SPESampleInFlight ∨ loc = .field .ShouldAdvanceIT)

private theorem copy_kept (loc : Loc) (s t : Regs) (kept : changesKept loc = false) :
    keptControls (loc.copy s t) = keptControls t := by
  cases loc with
  | field name =>
    cases name <;> first | rfl | exact absurd kept (by decide)
  | bBitVec_64 k =>
    have scr : k ≠ .SCR_EL3 := fun eq => by subst eq; exact absurd kept (by decide)
    have md : k ≠ .MDSCR_EL1 := fun eq => by subst eq; exact absurd kept (by decide)
    simp [keptControls, Loc.copy, Register.SCR_EL3, Register.MDSCR_EL1, Regs.ref_BitVec_64,
      RegMap.set, scr, md, Ne.symm scr, Ne.symm md]
  | bBool k =>
    have idle : k ≠ .SPESampleInFlight := fun eq => by subst eq; exact absurd kept (by decide)
    simp [keptControls, Loc.copy, Register.SPESampleInFlight, Regs.ref_Bool,
      RegMap.set, idle, Ne.symm idle]
  | _ => rfl

private theorem restore_kept (fp : Footprint) (s t : Regs) (disjoint : ∀ loc ∈ fp, changesKept loc = false) :
    keptControls (fp.restore s t) = keptControls t := by
  induction fp generalizing t with
  | nil => rfl
  | cons loc rest ih =>
    rw [Exception.restore_cons, ih _ (fun k hk => disjoint k (List.mem_cons_of_mem _ hk)),
      copy_kept _ _ _ (disjoint _ List.mem_cons_self)]

private theorem entry_keptControls {el : BitVec 2} (target : el = 1#2 ∨ el = 2#2) (r t : Regs) :
    keptControls ((Exception.entryFootprint el
      (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++ Exception.Iesb.entrySub.spe)).restore r t) =
      keptControls t := by
  apply restore_kept
  intro loc member
  have all : ((Exception.entryFootprint el
      (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++ Exception.Iesb.entrySub.spe)).all
      fun l => !changesKept l) = true := by
    rcases target with rfl | rfl <;> decide
  have valid := List.all_eq_true.mp all loc member
  cases h : changesKept loc <;> simp_all

/-! ## From the fetch-time state -/

private def keptS (r : Regs) := (keptControls r, Register._EDSCR.get r)

private def changesKeptS (loc : Loc) : Bool := changesKept loc || decide (loc = .bBitVec_32 ._EDSCR)

private theorem copy_keptS (loc : Loc) (s t : Regs) (kept : changesKeptS loc = false) :
    keptS (loc.copy s t) = keptS t := by
  have k1 : changesKept loc = false := by
    unfold changesKeptS at kept; cases h : changesKept loc <;> simp_all
  have h2 : Register._EDSCR.get (loc.copy s t) = Register._EDSCR.get t := by
    cases loc with
    | bBitVec_32 k =>
      have ed : k ≠ ._EDSCR := fun eq => by subst eq; exact absurd kept (by decide)
      simp [Loc.copy, Register._EDSCR, Regs.ref_BitVec_32, RegMap.set, ed, Ne.symm ed]
    | field name => cases name <;> rfl
    | _ => rfl
  unfold keptS
  rw [copy_kept loc s t k1, h2]

private theorem restore_keptS (fp : Footprint) (s t : Regs) (disjoint : ∀ loc ∈ fp, changesKeptS loc = false) :
    keptS (fp.restore s t) = keptS t := by
  induction fp generalizing t with
  | nil => rfl
  | cons loc rest ih =>
    rw [Exception.restore_cons, ih _ (fun k hk => disjoint k (List.mem_cons_of_mem _ hk)),
      copy_keptS _ _ _ (disjoint _ List.mem_cons_self)]

/-! ## The epilogue with `__BranchTaken` set -/

private theorem userEnd_eq : (UserView.userEnd : SailM Unit) = endOfInstruction := rfl

public section

/-- **Shared post-entry end.** After an observed EL0 → EL1/EL2 entry from `e` (ending at `tE`), the cycle
epilogue ends normally at `t` with `SyncEnd tE t` and the EDSCR status of `e`. -/
theorem entry_syncEnd (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (e tE : State)
    (ctx : Exception.Iesb.EntryCtx el e) (quiet : Exception.CatchQuiet e)
    (hrun : AArch64_TakeException el rec ret off e = .error (.User (.Error_ExceptionTaken ())) tE)
    (idle : Register.SPESampleInFlight.get e.regs = false)
    (noStep : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get e.regs) = 0#1)
    (noRme : featureAt e.regs .FEAT_RME = false) (has3 : haveEL e.regs EL3 = true)
    (ns : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get e.regs) = 1#1)
    (h32 : noAArch32Above e.regs) (h64 : featureAt e.regs .FEAT_AA64EL0 = true)
    (el2 : el = 2#2 → el2At e.regs = true)
    (hnoIT : Register.ShouldAdvanceIT.get e.regs = false)
    (hedscr : (Register._EDSCR.get e.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) :
    ∃ t, SyncEnd tE t ∧ EdscrOk t := by
  have hR := ((Exception.Iesb.takeException_observed el rec ret off e ctx quiet).2 _ tE hrun).2
  obtain ⟨q, d, _, _, _, hps, _, _, hfp, _, _⟩ := hR
  have saved := entry_keptControls hel e.regs tE.regs
  rw [hfp] at saved
  simp only [keptControls, Prod.mk.injEq] at saved
  obtain ⟨hFI, hSCR, hMD, hSPE, hIT⟩ := saved
  have feat (f : Feature) : featureAt tE.regs f = featureAt e.regs f := by unfold featureAt; rw [hFI]
  have hEL : tE.regs.PSTATE.EL = el := by
    rw [hps]; simp only [Exception.entryPState, apply_ite ProcState.EL, ite_self]
  have at2 : el2At tE.regs = el2At e.regs := by
    simp only [el2At, hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed, feat, hSCR]
  obtain ⟨hBT, hED⟩ := entry_cut_facts el (by rcases hel with rfl | rfl <;> decide) rec ret off e tE ctx quiet hrun
  have hEp : UserView.CycleEpilogueReady tE := (UserView.cycleEpilogueReady_iff tE).2 ⟨hSPE.symm.trans idle, fun _ =>
    (UserView.cycleEndRouting_iff tE).2 ⟨(feat _).trans noRme, by simpa only [haveEL, feat] using has3,
      by rw [← hSCR]; exact ns, ⟨(feat _).trans h32.1, (feat _).trans h32.2.1, (feat _).trans h32.2.2⟩,
      (feat _).trans h64, fun h2 => by rw [at2]; exact el2 (hEL.symm.trans h2), by rw [← hMD]; exact noStep⟩⟩
  obtain ⟨t, hend, hed⟩ := syncEnd_of_epilogueReady tE hEp (hIT.symm.trans hnoIT) (.inr hBT)
  refine ⟨t, hend, ?_⟩
  unfold EdscrOk
  rw [hed, hED]
  exact hedscr

/-- `entry_syncEnd` with its premises at the fetch-time state `s`, whose registers the entry state `e` keeps off
the fetch prelude's writes; the EL2 premise as the routing's `EL2Enabled`. -/
theorem entry_syncEnd_from (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s e tE : State)
    (ctx : Exception.Iesb.EntryCtx el e) (quiet : Exception.CatchQuiet e)
    (hrun : AArch64_TakeException el rec ret off e = .error (.User (.Error_ExceptionTaken ())) tE)
    (hregs : fetchEntryFp.restore s.regs e.regs = s.regs)
    (idle : Register.SPESampleInFlight.get s.regs = false)
    (noStep : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get s.regs) = 0#1)
    (sec : featureAt s.regs .FEAT_RME = false ∧ haveEL s.regs EL3 = true ∧
      _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (el2 : el = 2#2 → (Regime.el2Enabled e).1 = true)
    (hnoIT : Register.ShouldAdvanceIT.get s.regs = false)
    (hedscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) :
    ∃ t, SyncEnd tE t ∧ EdscrOk t := by
  have hk : keptS e.regs = keptS s.regs := by
    have all : (fetchEntryFp.all fun l => !changesKeptS l) = true := by decide
    have h := restore_keptS fetchEntryFp s.regs e.regs (fun loc member => by
      have valid := List.all_eq_true.mp all loc member
      cases h : changesKeptS loc <;> simp_all)
    rw [hregs] at h
    exact h.symm
  simp only [keptS, keptControls, Prod.mk.injEq] at hk
  obtain ⟨⟨hFI, hSCR, hMD, hSPE, hIT⟩, hED⟩ := hk
  have feat (f : Feature) : featureAt e.regs f = featureAt s.regs f := by unfold featureAt; rw [hFI]
  have h32e : noAArch32Above e.regs := ⟨(feat _).trans h32.1, (feat _).trans h32.2.1, (feat _).trans h32.2.2⟩
  have h64e : featureAt e.regs .FEAT_AA64EL0 = true := (feat _).trans h64
  refine entry_syncEnd el hel rec ret off e tE ctx quiet hrun (hSPE.trans idle) (by rw [hMD]; exact noStep)
    ((feat _).trans sec.1) (by simpa only [haveEL, feat] using sec.2.1) (by rw [hSCR]; exact sec.2.2) h32e h64e
    ?_ (hIT.trans hnoIT) (by rw [hED]; exact hedscr)
  intro at2
  have query := Regime.el2Enabled_run e
  rw [el2 at2] at query
  have canonical := IsaWitness.Std.Mem.el2_run e.regs h32e h64e e rfl
  exact (EStateM.Result.ok.inj (canonical.symm.trans query)).1

end


end IsaWitness.Std.Cycle.Proof
