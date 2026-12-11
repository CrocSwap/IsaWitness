/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
public import IsaWitness.Std.Base.Readiness
import all IsaWitness.Std.Cycle.Kit.Step.Internal.Weaken
import all IsaWitness.Std.Cycle.Proof.S3UserSysReg
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Cycle.Kit.Frame.Internal.ExecFrame
import all IsaWitness.Std.Cycle.Proof.S3Exact
import all IsaWitness.Std.UserView.Decode.SysReg.Internal.MsrNoMeTactic
import IsaWitness.Std.Arch.Exception.Internal.RestoreAlg
import IsaWitness.Std.Arch.Exception.Internal.RestoreCompose
import IsaWitness.Std.Cycle.Proof.S3ExcCallsRunOK
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.ExecInvSat
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm

/-!
# S3: `EffectiveMDSELR_EL1_BANK` (terminal form, `SysGen.okT`)

`EffectiveMDSELR_EL1_BANK` reads the breakpoint and watchpoint counts. Each read runs `C27cEnsureDebugConfig`,
which draws and writes a count still unchosen (`-1`) and asserts every count is in range. The writes touch only
`NUM_BREAKPOINTS`, `NUM_WATCHPOINTS` and `__num_ctx_breakpoints`, which no part of the weak mode reads, so the
call keeps the weak mode (`Pt`). The range assertions hold under the census atom `DebugResourcesWellFormed`; it is
a premise on `sX`, carried to every strong state because those counts and `FeatureImpl` lie outside `W`.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 20000

public section

/-- The debug-count locations `C27cEnsureDebugConfig` may write. -/
def dbgCountLocs : List Loc := [.bInt .NUM_BREAKPOINTS, .bInt .NUM_WATCHPOINTS, .bInt .__num_ctx_breakpoints]

/-- The locations `DebugResourcesWellFormed` reads. -/
def dbgCfgLocs : List Loc := dbgCountLocs ++ [.field .FeatureImpl]

private theorem dbg_pw : dbgCountLocs.Pairwise (fun l l' => LocAlg.overlap l l' = false) := by decide

/-! ## Frame predicate: ok runs change only the debug counts; no user exception -/

private def FR {α : Type} (m : SailM α) : Prop := ∀ s,
  match m s with
  | .ok _ t => t.mem = s.mem ∧ t.tags = s.tags ∧ Footprint.restore dbgCountLocs s.regs t.regs = s.regs
  | .error (.User _) _ => False
  | .error _ _ => True

private theorem fr_bind {α β : Type} {a : SailM α} {k : α → SailM β} (ha : FR a) (hk : ∀ v, FR (k v)) :
    FR (a >>= k) := by
  intro s
  have h1 := ha s
  rcases ea : a s with ⟨v, t⟩ | ⟨e, t⟩ <;> rw [ea] at h1
  · have h2 := hk v t
    have eq : (a >>= k) s = k v t := by
      show EStateM.bind a k s = k v t
      simp only [EStateM.bind, ea]
    rw [eq]
    rcases eb : k v t with ⟨w, u⟩ | ⟨e', u⟩ <;> rw [eb] at h2
    · obtain ⟨m1, t1, r1⟩ := h1
      obtain ⟨m2, t2, r2⟩ := h2
      refine ⟨m2.trans m1, t2.trans t1, ?_⟩
      rw [← Exception.restore_restore dbgCountLocs dbg_pw s.regs t.regs u.regs, r2, r1]
    · cases e' <;> exact h2
  · have eq : (a >>= k) s = .error e t := by
      show EStateM.bind a k s = _
      simp only [EStateM.bind, ea]
    rw [eq]
    cases e <;> exact h1

private theorem fr_of_same {α : Type} {m : SailM α}
    (h : ∀ s, ∃ v t, m s = .ok v t ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags) : FR m := by
  intro s
  obtain ⟨v, t, e, hr, hm, ht⟩ := h s
  rw [e]
  exact ⟨hm, ht, by rw [hr]; exact Exception.restore_self _ _⟩

private theorem fr_pure {α : Type} (a : α) : FR (pure a : SailM α) := fr_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩
private theorem fr_readReg {α : Type} (r : RegisterRef Regs α) : FR (readReg r : SailM α) :=
  fr_of_same fun _ => ⟨_, _, rfl, rfl, rfl, rfl⟩
private theorem fr_occLabel (n : Nat) : FR (PreSail.occLabel n : SailM ChoiceLabel) := fr_of_same (occLabel_same n)
private theorem fr_chooseAt (q : Sail.Primitive) (l : ChoiceLabel) : FR (PreSail.chooseAt q l : SailM q.reflect) :=
  fr_of_same (chooseAt_same q l)

private theorem fr_assert (b : Bool) (msg : String) : FR (ArmFull.assert b msg) := by
  cases b
  · intro s; trivial
  · exact fr_pure ()

private theorem fr_ite {α : Type} (c : Prop) [Decidable c] {p q : SailM α} (hp : FR p) (hq : FR q) :
    FR (if c then p else q) := by
  split
  · exact hp
  · exact hq

private theorem fr_range (l : ChoiceLabel) (lo hi : Int) : FR (ArmFull.undefined_range_at l lo hi : SailM Int) := by
  unfold ArmFull.undefined_range_at PreSail.undefined_range_at
  split
  · exact fr_bind (fr_chooseAt _ _) fun _ => fr_pure _
  · intro s; trivial

private theorem restore_setInt (k : Bank_Int) (hk : Loc.bInt k ∈ dbgCountLocs) (v : Int) (r : Regs) :
    Footprint.restore dbgCountLocs r ({ r with bank_Int := RegMap.set r.bank_Int k v }) = r := by
  cases r
  simp only [dbgCountLocs, Footprint.restore, List.foldl_cons, List.foldl_nil, Loc.copy]
  congr 1
  funext j
  simp only [dbgCountLocs, List.mem_cons, Loc.bInt.injEq, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl <;>
    by_cases h1 : j = .__num_ctx_breakpoints <;> by_cases h2 : j = .NUM_WATCHPOINTS <;>
    by_cases h3 : j = .NUM_BREAKPOINTS <;> simp_all [RegMap.set]

private theorem fr_write (reg : RegisterRef Regs Int) (k : Bank_Int) (hk : Loc.bInt k ∈ dbgCountLocs)
    (hset : ∀ v r, reg.set v r = { r with bank_Int := RegMap.set r.bank_Int k v }) (v : Int) :
    FR (writeReg reg v : SailM PUnit) := by
  intro s
  have e : (writeReg reg v : SailM PUnit) s = .ok PUnit.unit {s with regs := reg.set v s.regs} := rfl
  rw [e]
  refine ⟨rfl, rfl, ?_⟩
  show Footprint.restore dbgCountLocs s.regs (reg.set v s.regs) = s.regs
  rw [hset]
  exact restore_setInt k hk v s.regs

local macro "fr_step" : tactic => `(tactic| first
  | with_reducible exact fr_pure _ | with_reducible exact fr_readReg _ | with_reducible exact fr_occLabel _
  | with_reducible exact fr_chooseAt _ _ | with_reducible exact fr_assert _ _
  | with_reducible exact fr_range _ _ _
  | with_reducible exact fr_write Register.NUM_BREAKPOINTS .NUM_BREAKPOINTS (by decide) (fun _ _ => rfl) _
  | with_reducible exact fr_write Register.NUM_WATCHPOINTS .NUM_WATCHPOINTS (by decide) (fun _ _ => rfl) _
  | with_reducible exact fr_write Register.__num_ctx_breakpoints .__num_ctx_breakpoints (by decide) (fun _ _ => rfl) _
  | rw [map_eq_pure_bind]
  | with_reducible refine fr_bind ?_ fun _ => ?_
  | with_reducible refine fr_ite _ ?_ ?_)

set_option maxHeartbeats 1600000 in
private theorem fr_c27c : FR (C27cEnsureDebugConfig ()) := by
  unfold C27cEnsureDebugConfig Havev8p9Debug HaveAArch32EL IsFeatureImplemented
  iterate 120 (all_goals (try fr_step))

/-! ## `C27cEnsureDebugConfig` succeeds, changes only the counts, and keeps the census atom -/

private theorem c27c_ok (s : IsaWitness.Std.State) (h0 : s.regs.PSTATE.EL = 0#2) (h1 : s.regs.PSTATE.nRW = 0#1)
    (hd : DebugResourcesWellFormed s.regs) :
    ∃ t, C27cEnsureDebugConfig () s = .ok () t ∧ t.mem = s.mem ∧ t.tags = s.tags ∧
      Footprint.restore dbgCountLocs s.regs t.regs = s.regs ∧ t.regs.PSTATE = s.regs.PSTATE ∧
      DebugResourcesWellFormed t.regs := by
  have k := UserView.Decode.ksd_c27cEnsureDebugConfig s h0 h1 hd
  have f := fr_c27c s
  rcases e : C27cEnsureDebugConfig () s with ⟨⟨⟩, t⟩ | ⟨err, t⟩ <;> rw [e] at k f
  · exact ⟨t, rfl, f.1, f.2.1, f.2.2, k.1, k.2⟩
  · cases err <;> simp_all

/-! ## The weak mode survives a change of the counts -/

private theorem execW_of_dbgRestore {sX s t : IsaWitness.Std.State} (h : ExecW sX s)
    (hr : Footprint.restore dbgCountLocs s.regs t.regs = s.regs) (hm : t.mem = s.mem) (ht : t.tags = s.tags) :
    ExecW sX t := by
  let g : Regs → Regs := fun r => Footprint.restore dbgCountLocs t.regs r
  have fr : Footprint.Frames dbgCountLocs g := fun r => by
    show Footprint.restore dbgCountLocs r (Footprint.restore dbgCountLocs t.regs r) = r
    rw [Exception.restore_restore dbgCountLocs dbg_pw, Exception.restore_self]
  have hg : g s.regs = t.regs := by
    show Footprint.restore dbgCountLocs t.regs s.regs = t.regs
    rw [← hr, Exception.restore_restore dbgCountLocs dbg_pw, Exception.restore_self]
  have hready : ∀ k ∈ readyLocs, ∀ l ∈ dbgCountLocs, LocAlg.overlap k l = false := by decide +kernel
  have hframe : ∀ k ∈ execFrameLocs, ∀ l ∈ dbgCountLocs, LocAlg.overlap k l = false := by decide +kernel
  have hkmc : ∀ k ∈ kmcLocs, ∀ l ∈ dbgCountLocs, LocAlg.overlap k l = false := by decide +kernel
  have htr : ∀ k ∈ ArchFacts.translationControlLocs, ∀ l ∈ dbgCountLocs, LocAlg.overlap k l = false := by
    decide +kernel
  have hit : ∀ l ∈ dbgCountLocs, LocAlg.overlap (.field .ShouldAdvanceIT) l = false := by decide +kernel
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have dis : ∀ {ls : List Loc}, (∀ k ∈ ls, ∀ l ∈ dbgCountLocs, LocAlg.overlap k l = false) →
      Agree ls s.regs (g s.regs) := fun hd => agree_of_disjoint fr hd s.regs
  have hnew : ExecW sX {s with regs := g s.regs} := by
    refine ⟨cycleExecReady_frames_disjoint dbgCountLocs g fr s hready h1,
      execFrame_frames_disjoint dbgCountLocs g fr hframe s.regs h2, kmc_of_agree (dis hkmc) h3, ?_, ?_,
      Cycle.takenInv_congr (e := s) rfl rfl h6⟩
    · have a := dis (ls := [.field .ShouldAdvanceIT]) (by simpa using hit)
      have := congrArg (fun q : Regs => q.ShouldAdvanceIT) (a _ (List.mem_singleton_self _))
      simp only [Loc.copy] at this
      rw [show Register.ShouldAdvanceIT.get (g s.regs) = Register.ShouldAdvanceIT.get s.regs from this.symm]
      exact h4
    · intro va
      rw [← h5 va]
      exact ArchFacts.cfgAtControlLocal s _ va (dis htr)
  exact execW_same (s := {s with regs := g s.regs}) (by rw [← hg]) hm ht hnew

/-! ## Transport of the census atom from `sX` -/

private theorem agreeAt_of_restore {W : Footprint} {a b : Regs} {l : Loc}
    (hd : ∀ l' ∈ W, LocAlg.overlap l l' = false) (h : Footprint.restore W a b = a) : LocAlg.AgreeAt l b a := by
  unfold LocAlg.AgreeAt
  calc l.copy b a = l.copy b (Footprint.restore W a b) := by rw [h]
    _ = Footprint.restore W a (l.copy b b) := LocAlg.copy_restore_comm hd _ _ _
    _ = a := by rw [LocAlg.copy_self, h]

private theorem dbgWF_transport {W : Footprint} {a b : Regs}
    (hW : ∀ k ∈ dbgCfgLocs, ∀ l ∈ W, LocAlg.overlap k l = false) (h : Footprint.restore W a b = a)
    (hd : DebugResourcesWellFormed a) : DebugResourcesWellFormed b := by
  have e1 := agreeAt_of_restore (l := .bInt .NUM_BREAKPOINTS) (hW _ (by decide)) h
  have e2 := agreeAt_of_restore (l := .bInt .NUM_WATCHPOINTS) (hW _ (by decide)) h
  have e3 := agreeAt_of_restore (l := .bInt .__num_ctx_breakpoints) (hW _ (by decide)) h
  have e4 := agreeAt_of_restore (l := .field .FeatureImpl) (hW _ (by decide)) h
  unfold LocAlg.AgreeAt at e1 e2 e3 e4
  have w4 : b.FeatureImpl = a.FeatureImpl := by
    have := congrArg (fun q : Regs => q.FeatureImpl) e4
    simp only [Loc.copy] at this
    first | exact this | exact this.symm
  have w1 : Register.NUM_BREAKPOINTS.get b = Register.NUM_BREAKPOINTS.get a := by
    have := congrArg (fun q : Regs => q.bank_Int .NUM_BREAKPOINTS) e1
    simp only [Loc.copy, RegMap.set, ↓reduceIte] at this
    exact this
  have w2 : Register.NUM_WATCHPOINTS.get b = Register.NUM_WATCHPOINTS.get a := by
    have := congrArg (fun q : Regs => q.bank_Int .NUM_WATCHPOINTS) e2
    simp only [Loc.copy, RegMap.set, ↓reduceIte] at this
    exact this
  have w3 : Register.__num_ctx_breakpoints.get b = Register.__num_ctx_breakpoints.get a := by
    have := congrArg (fun q : Regs => q.bank_Int .__num_ctx_breakpoints) e3
    simp only [Loc.copy, RegMap.set, ↓reduceIte] at this
    exact this
  have hl : debugCountLimit b = debugCountLimit a := by
    unfold debugCountLimit
    rw [featureAt_congr w4 .FEAT_Debugv8p9, featureAt_congr w4 .FEAT_AA32EL1]
  unfold DebugResourcesWellFormed at hd ⊢
  simp only [hl, w1, w2, w3]
  exact hd

/-! ## The call -/

private theorem pw_range {W : Footprint} {sX : IsaWitness.Std.State} (l : ChoiceLabel) (lo hi : Int) (h : lo ≤ hi) :
    Pw W sX (ArmFull.undefined_range_at l lo hi : SailM Int) := by
  unfold ArmFull.undefined_range_at PreSail.undefined_range_at
  simp only [h, ↓reduceIte]
  exact pw_bind (pw_chooseAt _ _) fun _ => pw_pure _

private theorem pw_haveEL' {W : Footprint} {sX : IsaWitness.Std.State} (el : BitVec 2) : Pw W sX (HaveEL el) :=
  pw_of_same fun s => ⟨_, _, Regime.haveEL_run el s, rfl, rfl, rfl⟩

local macro "pw_step" : tactic => `(tactic| first
  | with_reducible exact pw_pure _ | with_reducible exact pw_readReg _ | with_reducible exact pw_occLabel _
  | with_reducible exact pw_chooseAt _ _ | with_reducible exact pw_el2Enabled _ _ | with_reducible exact pw_haveEL' _
  | exact pw_range _ _ _ (by omega)
  | exact pw_range _ _ _ (Int.ediv_nonneg (Int.natCast_nonneg _) (by decide))
  | rw [map_eq_pure_bind]
  | with_reducible refine pw_bind ?_ fun _ => ?_
  | with_reducible refine pw_ite _ ?_ ?_
  | exact pw_pure _)

/-- `EffectiveMDSELR_EL1_BANK` ends in the weak mode, given the debug-count census atom at `sX` and a footprint
that leaves the counts and `FeatureImpl` alone. -/
theorem effectiveMDSELR_pt {W : Footprint} {sX : IsaWitness.Std.State} (hD : DebugResourcesWellFormed sX.regs)
    (hW : ∀ k ∈ dbgCfgLocs, ∀ l ∈ W, LocAlg.overlap k l = false) : Pt W sX (EffectiveMDSELR_EL1_BANK ()) := by
  intro s hs
  have hE : ExecW sX s := hs.1.1
  have hU := ((cycleExecReady_iff s).1 hE.1).1.user
  have hd : DebugResourcesWellFormed s.regs := dbgWF_transport hW hs.2 hD
  unfold EffectiveMDSELR_EL1_BANK
  rw [UserView.Decode.numBreakpoints_eq, UserView.Decode.numWatchpoints_eq]
  unfold getNumBreakpoints getNumWatchpoints
  simp only [bind_assoc]
  obtain ⟨t, e1, m1, t1, r1, p1, d1⟩ := c27c_ok s hU.el0 hU.aarch64 hd
  rw [Regime.bind_okS e1, Regime.bind_okS (show (readReg Register.NUM_BREAKPOINTS : SailM Int) t =
    .ok (Register.NUM_BREAKPOINTS.get t.regs) t from rfl)]
  have hEt : ExecW sX t := execW_of_dbgRestore hE r1 m1 t1
  obtain ⟨u, e2, m2, t2, r2, -, -⟩ := c27c_ok t (by rw [p1]; exact hU.el0) (by rw [p1]; exact hU.aarch64) d1
  rw [Regime.bind_okS e2, Regime.bind_okS (show (readReg Register.NUM_WATCHPOINTS : SailM Int) u =
    .ok (Register.NUM_WATCHPOINTS.get u.regs) u from rfl)]
  have hEu : ExecW sX u := execW_of_dbgRestore hEt r2 m2 t2
  refine (runOK2_self _).2 ((?_ : Pw W sX _) u hEu)
  iterate 60 (all_goals (try pw_step))

/-- Call-site form for the system-register generator (`SysGen.okT.<model constant>`): leading `WriteFpOK W` and
`nRW = 0` hypotheses, the model argument, then the census atom at `sX` and the footprint condition. -/
theorem SysGen.okT.ArmFull.Functions.EffectiveMDSELR_EL1_BANK {W : Footprint} {sX : IsaWitness.Std.State}
    (_hFp : WriteFpOK W) (_ha64 : sX.regs.PSTATE.nRW = 0#1) (u : Unit) (hD : DebugResourcesWellFormed sX.regs)
    (hW : ∀ k ∈ dbgCfgLocs, ∀ l ∈ W, LocAlg.overlap k l = false) : Pt W sX (EffectiveMDSELR_EL1_BANK u) :=
  effectiveMDSELR_pt hD hW

/-- Satisfiability witness for the full hypothesis set of `SysGen.okT.ArmFull.Functions.EffectiveMDSELR_EL1_BANK`
(the pilot state, `W = [SEE]`), with the call's run from that state. -/
theorem s3_effectiveMDSELR_sat :
    ∃ (W : Footprint) (sX : IsaWitness.Std.State),
      WriteFpOK W ∧ sX.regs.PSTATE.nRW = 0#1 ∧ DebugResourcesWellFormed sX.regs ∧
      (∀ k ∈ dbgCfgLocs, ∀ l ∈ W, LocAlg.overlap k l = false) ∧ ExecInvW W sX sX ∧
      RunOK2 (ExecW sX) (ExecW sX) (ExcTakenDone W sX) (EffectiveMDSELR_EL1_BANK () sX) := by
  have nonSecure : NonSecureCycle (witState witMemMapped).regs :=
    ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
  have hExec : ExecInv (witState witMemMapped) (witState witMemMapped) :=
    execInv_start _ ((cycleExecReady_iff _).2 ⟨witState_stepReady witMemMapped, nonSecure⟩)
      ⟨witRegs_syncCfg, thisInstrA64_iff.2 rfl⟩ witRegs_kernelCfg rfl
  have ha64 : (witState witMemMapped).regs.PSTATE.nRW = 0#1 := hExec.1.1.1.user.aarch64
  have hW : WriteFpOK [.bInt .SEE] := writeFpOK_of_strict fun el hel => by
    unfold Exception.Disj
    change (Exception.entryFootprint el (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
      (Exception.Iesb.entrySub.spe ++ [.bInt .SEE]))).Pairwise _ ∧ _
    rcases hel with rfl | rfl <;> exact ⟨by decide, by decide⟩
  have hStart : ExecInvW [.bInt .SEE] (witState witMemMapped) (witState witMemMapped) :=
    ⟨hExec, Exception.restore_self [.bInt .SEE] _⟩
  have hD : DebugResourcesWellFormed (witState witMemMapped).regs := witRegs_census.debugResources
  have hdis : ∀ k ∈ dbgCfgLocs, ∀ l ∈ ([.bInt .SEE] : Footprint), LocAlg.overlap k l = false := by decide +kernel
  exact ⟨_, _, hW, ha64, hD, hdis, hStart, effectiveMDSELR_pt hD hdis _ hStart⟩

#print axioms effectiveMDSELR_pt
#print axioms SysGen.okT.ArmFull.Functions.EffectiveMDSELR_EL1_BANK
#print axioms s3_effectiveMDSELR_sat

end

end IsaWitness.Std.Cycle.Proof
