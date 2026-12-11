/- SPDX-License-Identifier: Apache-2.0 -/
module
meta import Lean.Elab.Tactic
public import ArmFull
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacCompute
public import IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Pair
import all ArmFull
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacCompute
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Pair
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Devices
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.Oracle
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.LeafAttributes
import all IsaWitness.Std.UserView.Leak.Internal.Leak.Walk.TranslateLeaves
import all IsaWitness.Std.UserView.Decode.Handoff.Internal.TakeException
import all IsaWitness.Std.Arch.Translate.Internal.Draws
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacFrames.F01
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacFrames.F02
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacFrames.F03
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacFrames.F04
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacFrames.F05
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacFrames.F06
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacFrames.F07
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacFrames.F08
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacFrames.F09
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CyclePacFrames.F10
/-! Paired obliviousness for `Strip`, `Auth`, `AuthIA`, `AuthIB`, `AddPAC`, `AddPACIA`, `AddPACIB`
when the pointer operand agrees across both runs. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Kit.Closure IsaWitness.Std.Leak IsaWitness.Std.Kit.Core.SuccessFrame
open IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

public section

theorem C6WalkQueryLeaf.ArmFull.Functions.AArch64_PACEffectiveTxSZ (r : ArmFull.Regime) (wp : S1TTWParams) :
    Checked (_root_.ArmFull.Functions.AArch64_PACEffectiveTxSZ r wp) := by
  unfold _root_.ArmFull.Functions.AArch64_PACEffectiveTxSZ; walk_query_step

theorem C6WalkQueryLeaf.ArmFull.Functions.S1TranslationRegime (el : BitVec 2) :
    Checked (_root_.ArmFull.Functions.S1TranslationRegime el) := by
  unfold _root_.ArmFull.Functions.S1TranslationRegime; walk_query_step

theorem C6WalkQueryLeaf.ArmFull.Functions.S1TranslationRegime__1 (_ : Unit) :
    Checked (_root_.ArmFull.Functions.S1TranslationRegime__1 ()) := by
  unfold _root_.ArmFull.Functions.S1TranslationRegime__1; walk_query_step

theorem C6WalkQueryLeaf.ArmFull.Functions.CalculateBottomPACBit (top : BitVec 1) :
    Checked (_root_.ArmFull.Functions.CalculateBottomPACBit top) := by
  unfold _root_.ArmFull.Functions.CalculateBottomPACBit; walk_query_step

theorem C6WalkQueryLeaf.ArmFull.Functions.EffectiveTBI (addr : BitVec 64) (is_instr : Bool) (el : BitVec 2) :
    Checked (_root_.ArmFull.Functions.EffectiveTBI addr is_instr el) := by
  unfold _root_.ArmFull.Functions.EffectiveTBI; walk_query_step

theorem C6WalkQueryLeaf.ArmFull.Functions.EffectiveMTX (addr : BitVec 64) (is_instr : Bool) (el : BitVec 2) :
    Checked (_root_.ArmFull.Functions.EffectiveMTX addr is_instr el) := by
  unfold _root_.ArmFull.Functions.EffectiveMTX; walk_query_step

theorem C6WalkQueryLeaf.ArmFull.Functions.Strip (addr : BitVec 64) (data : Bool) :
    Checked (_root_.ArmFull.Functions.Strip addr data) := by
  unfold _root_.ArmFull.Functions.Strip; walk_query_step

theorem C6WalkQueryLeaf.ArmFull.Functions.PtrHasUpperAndLowerAddRanges (_ : Unit) :
    Checked (_root_.ArmFull.Functions.PtrHasUpperAndLowerAddRanges ()) := by
  unfold _root_.ArmFull.Functions.PtrHasUpperAndLowerAddRanges; walk_query_step

theorem C6WalkQueryLeaf.ArmFull.Functions.EL3SDDUndefPriority (_ : Unit) :
    Checked (_root_.ArmFull.Functions.EL3SDDUndefPriority ()) := by
  unfold _root_.ArmFull.Functions.EL3SDDUndefPriority; walk_query_step

theorem C6WalkQueryLeaf.ArmFull.Functions.EL3SDDUndef (_ : Unit) :
    Checked (_root_.ArmFull.Functions.EL3SDDUndef ()) := by
  unfold _root_.ArmFull.Functions.EL3SDDUndef; walk_query_step

namespace IsaWitness.Std.Leak

private theorem syncPair_of_checked_frame {α : Type} {m : SailM α}
    (hc : Checked m)
    (hf : ∀ s a t, m s = .ok a t →
      (t.mem, t.events, t.cycleCount, t.sailOutput) =
      (s.mem, s.events, s.cycleCount, s.sailOutput)) :
    SyncPair m := by
  intro D s1 s2 t1 t2 a b low left right
  have af := hf s1 a t1 left
  have bf := hf s2 b t2 right
  have am : t1.mem = s1.mem := by simpa using congrArg Prod.fst af
  have bm : t2.mem = s2.mem := by simpa using congrArg Prod.fst bf
  have ae : t1.events = s1.events := by simpa using congrArg (fun p => p.2.1) af
  have be : t2.events = s2.events := by simpa using congrArg (fun p => p.2.1) bf
  have acyc : t1.cycleCount = s1.cycleCount := by simpa using congrArg (fun p => p.2.2.1) af
  have bcyc : t2.cycleCount = s2.cycleCount := by simpa using congrArg (fun p => p.2.2.1) bf
  have aout : t1.sailOutput = s1.sailOutput := by simpa using congrArg (fun p => p.2.2.2) af
  have bout : t2.sailOutput = s2.sailOutput := by simpa using congrArg (fun p => p.2.2.2) bf
  have aa : AppendsEvents s1 t1 [] := by simp [AppendsEvents, ae]
  have ba : AppendsEvents s2 t2 [] := by simp [AppendsEvents, be]
  have input : WalkPair s1 s2 :=
    ⟨low.regs, congrArg (·.choiceState) low.rest, congrArg (·.choiceOcc) low.rest⟩
  obtain ⟨veq, _, after⟩ := hc.2 input left right aa ba (by simp [ReadsAgree])
  refine ⟨veq, ae, be, ⟨after.pair.regs, by simpa only [am, bm] using low.mem, ?_⟩⟩
  have hcs : s1.cycleCount = s2.cycleCount := by simpa using congrArg SequentialState.cycleCount low.rest
  have hos : s1.sailOutput = s2.sailOutput := by simpa using congrArg SequentialState.sailOutput low.rest
  have hor := after.pair.oracle
  have hocc := after.pair.occurrences
  cases t1; cases t2
  simp only [SequentialState.mk.injEq, true_and, and_true] at hor hocc acyc bcyc aout bout ⊢
  exact ⟨hor, hocc, acyc.trans (hcs.trans bcyc.symm), aout.trans (hos.trans bout.symm)⟩

theorem strip_syncPair (addr : BitVec 64) (data : Bool) : SyncPair (Strip addr data) :=
  syncPair_of_checked_frame (C6WalkQueryLeaf.ArmFull.Functions.Strip addr data) (pacFrame_strip addr data)

theorem tbi_syncPair (addr : BitVec 64) (is_instr : Bool) (el : BitVec 2) : SyncPair (EffectiveTBI addr is_instr el) :=
  syncPair_of_checked_frame (C6WalkQueryLeaf.ArmFull.Functions.EffectiveTBI addr is_instr el) (pacFrame_tbi addr is_instr el)

theorem mtx_syncPair (addr : BitVec 64) (is_instr : Bool) (el : BitVec 2) : SyncPair (EffectiveMTX addr is_instr el) :=
  syncPair_of_checked_frame (C6WalkQueryLeaf.ArmFull.Functions.EffectiveMTX addr is_instr el) (pacFrame_mtx addr is_instr el)

theorem bottom_syncPair (top : BitVec 1) : SyncPair (CalculateBottomPACBit top) :=
  syncPair_of_checked_frame (C6WalkQueryLeaf.ArmFull.Functions.CalculateBottomPACBit top) (pacFrame_bottom top)

theorem ptrRanges_syncPair : SyncPair (PtrHasUpperAndLowerAddRanges ()) :=
  syncPair_of_checked_frame (C6WalkQueryLeaf.ArmFull.Functions.PtrHasUpperAndLowerAddRanges ()) (pacFrame_ptrRanges ())

theorem s1reg1_syncPair : SyncPair (S1TranslationRegime__1 ()) :=
  syncPair_of_checked_frame (C6WalkQueryLeaf.ArmFull.Functions.S1TranslationRegime__1 ()) (pacFrame_s1reg1 ())

theorem el2en_syncPair : SyncPair (EL2Enabled ()) :=
  syncPair_of_checked_frame (C6WalkQueryLeaf.ArmFull.Functions.EL2Enabled ()) (pacFrame_el2en ())

theorem el3prio_syncPair : SyncPair (EL3SDDUndefPriority ()) :=
  syncPair_of_checked_frame (C6WalkQueryLeaf.ArmFull.Functions.EL3SDDUndefPriority ()) (pacFrame_el3prio ())

theorem el3undef_syncPair : SyncPair (EL3SDDUndef ()) :=
  syncPair_of_checked_frame (C6WalkQueryLeaf.ArmFull.Functions.EL3SDDUndef ()) (pacFrame_el3undef ())

private theorem sync_haveEL (el : BitVec 2) : SyncPair (HaveEL el) :=
  syncPair_of_checked_frame (C6WalkQueryLeaf.ArmFull.Functions.HaveEL el) (pacFrame_haveEL el)

private theorem sync_haveEnhancedPAC : SyncPair (HaveEnhancedPAC ()) := by
  unfold HaveEnhancedPAC; exact sync_feature .FEAT_EPAC

private theorem sync_haveEnhancedPAC2 : SyncPair (HaveEnhancedPAC2 ()) := by
  unfold HaveEnhancedPAC2; exact sync_feature .FEAT_PAuth2

private theorem sync_haveFPACCombined : SyncPair (HaveFPACCombined ()) := by
  unfold HaveFPACCombined; exact sync_feature .FEAT_FPACCOMBINE

private theorem sync_haveFPAC : SyncPair (HaveFPAC ()) := by
  unfold HaveFPAC; exact sync_feature .FEAT_FPAC

private theorem sync_constPACField : SyncPair (ConstPACField ()) := by
  unfold ConstPACField; exact sync_feature .FEAT_CONSTPACFIELD

private theorem sync_draw_bits (site width : Nat) :
    SyncPair (do let l ← PreSail.occLabel site; undefined_bitvector_at l width) := by
  intro D s1 s2 t1 t2 a b hlow h1 h2
  have hregs := hlow.regs
  have hmem := hlow.mem
  have hhr := hlow.rest
  cases s1; cases s2; cases hhr
  cases h1; cases h2
  exact ⟨rfl, rfl, rfl, hregs, hmem, rfl⟩

private theorem sync_draw_bool (site : Nat) :
    SyncPair (do let l ← PreSail.occLabel site; undefined_bool_at l ()) := by
  intro D s1 s2 t1 t2 a b hlow h1 h2
  have hregs := hlow.regs
  have hmem := hlow.mem
  have hhr := hlow.rest
  cases s1; cases s2; cases hhr
  cases h1; cases h2
  exact ⟨rfl, rfl, rfl, hregs, hmem, rfl⟩

open IsaWitness.Std.UserView.Decode in
theorem pacFail_noOk (syndrome : BitVec 2) : NoOk (AArch64_PACFailException syndrome) := by
  unfold AArch64_PACFailException
  repeat' first
  | ev_beta
  | ev_jp
  | (ev_head Bind.bind; refine noOk_bind_right (fun _ => ?_))
  | (ev_head ite; refine noOk_ite (fun _ => ?_) (fun _ => ?_))
  | (ev_head AArch64_TakeException; exact takeException_noOk _ _ _ _)

open IsaWitness.Std.UserView.Decode in
theorem trapPac_noOk (el : BitVec 2) : NoOk (TrapPACUse el) := by
  unfold TrapPACUse
  repeat' first
  | ev_beta
  | ev_jp
  | (ev_head Bind.bind; refine noOk_bind_right (fun _ => ?_))
  | (ev_head ite; refine noOk_ite (fun _ => ?_) (fun _ => ?_))
  | (ev_head AArch64_TakeException; exact takeException_noOk _ _ _ _)

private theorem sailThrow_noOk {α : Type} (e : exception) :
    ∀ s (a : α) t, (sailThrow e : SailM α) s ≠ .ok a t := by
  intro s a t h
  cases h

private theorem sync_tcr1 : SyncPair (readReg Register.TCR_EL1) :=
  sync_readReg Register.TCR_EL1 (fun h => (congrArg Register.TCR_EL1.get h).symm)
private theorem sync_tcr2 : SyncPair (readReg Register.TCR_EL2) :=
  sync_readReg Register.TCR_EL2 (fun h => (congrArg Register.TCR_EL2.get h).symm)
private theorem sync_sctlr1 : SyncPair (readReg Register.SCTLR_EL1) :=
  sync_readReg Register.SCTLR_EL1 (fun h => (congrArg Register.SCTLR_EL1.get h).symm)
private theorem sync_sctlr2 : SyncPair (readReg Register.SCTLR_EL2) :=
  sync_readReg Register.SCTLR_EL2 (fun h => (congrArg Register.SCTLR_EL2.get h).symm)
private theorem sync_sctlr3 : SyncPair (readReg Register.SCTLR_EL3) :=
  sync_readReg Register.SCTLR_EL3 (fun h => (congrArg Register.SCTLR_EL3.get h).symm)
private theorem sync_hcr2 : SyncPair (readReg Register.HCR_EL2) :=
  sync_readReg Register.HCR_EL2 (fun h => (congrArg Register.HCR_EL2.get h).symm)
private theorem sync_scr3 : SyncPair (readReg Register.SCR_EL3) :=
  sync_readReg Register.SCR_EL3 (fun h => (congrArg Register.SCR_EL3.get h).symm)
private theorem sync_apiaHi : SyncPair (readReg Register.APIAKeyHi_EL1) :=
  sync_readReg Register.APIAKeyHi_EL1 (fun h => (congrArg Register.APIAKeyHi_EL1.get h).symm)
private theorem sync_apiaLo : SyncPair (readReg Register.APIAKeyLo_EL1) :=
  sync_readReg Register.APIAKeyLo_EL1 (fun h => (congrArg Register.APIAKeyLo_EL1.get h).symm)
private theorem sync_apibHi : SyncPair (readReg Register.APIBKeyHi_EL1) :=
  sync_readReg Register.APIBKeyHi_EL1 (fun h => (congrArg Register.APIBKeyHi_EL1.get h).symm)
private theorem sync_apibLo : SyncPair (readReg Register.APIBKeyLo_EL1) :=
  sync_readReg Register.APIBKeyLo_EL1 (fun h => (congrArg Register.APIBKeyLo_EL1.get h).symm)

private theorem oblivious_readPstateEL {α β : Type} {f1 : ProcState → SailM α} {f2 : ProcState → SailM β}
    (h : ∀ p1 p2, p1.EL = p2.EL → ObliviousPair (f1 p1) (f2 p2)) :
    ObliviousPair (readReg Register.PSTATE >>= f1) (readReg Register.PSTATE >>= f2) := by
  intro D s1 s2 t1 t2 a b low h1 h2
  simp only [Bind.bind, EStateM.bind, PreSail.readReg_apply] at h1 h2
  exact h s1.regs.PSTATE s2.regs.PSTATE (congrArg (fun r => r.PSTATE.EL) low.regs).symm low h1 h2

private theorem oblivious_bind_noOk_left {α β γ δ : Type} {m1 : SailM α} {m2 : SailM β}
    {f1 : α → SailM γ} {f2 : β → SailM δ}
    (h : ∀ s a t, m1 s ≠ .ok a t) : ObliviousPair (m1 >>= f1) (m2 >>= f2) := by
  intro _ s1 _ t1 _ _ _ _ h1 _
  simp only [Bind.bind, EStateM.bind] at h1
  cases r1 : m1 s1 with
  | error e u => rw [r1] at h1; cases h1
  | ok a u => exact (h s1 a u r1).elim

local syntax "sync_step" : tactic
local macro_rules
  | `(tactic| sync_step) =>
    `(tactic| first
      | ((try dsimp +zetaHave only); with_reducible exact sync_pure _)
      | ((try dsimp +zetaHave only); with_reducible exact sync_assert _ _)
      | with_reducible exact sync_feature _
      | with_reducible exact sync_haveEL _
      | with_reducible exact sync_haveEnhancedPAC2
      | with_reducible exact sync_haveFPACCombined
      | with_reducible exact sync_haveFPAC
      | with_reducible exact sync_constPACField
      | with_reducible exact s1reg1_syncPair
      | with_reducible exact el2en_syncPair
      | with_reducible exact el3prio_syncPair
      | with_reducible exact el3undef_syncPair
      | with_reducible exact ptrRanges_syncPair
      | with_reducible exact sync_tcr1
      | with_reducible exact sync_tcr2
      | with_reducible exact sync_sctlr1
      | with_reducible exact sync_sctlr2
      | with_reducible exact sync_sctlr3
      | with_reducible exact sync_hcr2
      | with_reducible exact sync_scr3
      | with_reducible exact sync_apiaHi
      | with_reducible exact sync_apiaLo
      | with_reducible exact sync_apibHi
      | with_reducible exact sync_apibLo
      | with_reducible exact tbi_syncPair _ _ _
      | with_reducible exact mtx_syncPair _ _ _
      | with_reducible exact bottom_syncPair _
      | ((try dsimp +zetaHave only); refine sync_bind ?_ (fun _ => ?_) <;> sync_step)
      | ((try dsimp +zetaHave only); split <;> sync_step))

private theorem auth_tail_oblivious (c1 c2 : Bool) (syndrome : BitVec 2) (r1 r2 : BitVec 64) :
    ObliviousPair
      ((if c1 then AArch64_PACFailException syndrome else pure ()) >>= fun _ => pure r1)
      ((if c2 then AArch64_PACFailException syndrome else pure ()) >>= fun _ => pure r2) := by
  refine oblivious_bind (oblivious_ite_left_noOk c1 c2 (pacFail_noOk syndrome) (pacFail_noOk syndrome) (oblivious_pure () ()))
    fun _ _ => oblivious_pure r1 r2

theorem auth_oblivious (ptr m1 m2 : BitVec 64) (key : BitVec 128) (data : Bool)
    (keyNum : BitVec 1) (comb : Bool) :
    ObliviousPair (Auth ptr m1 key data keyNum comb) (Auth ptr m2 key data keyNum comb) := by
  unfold Auth
  refine oblivious_bind (oblivious_draw_bits 1293 64) fun _ _ => ?_
  refine oblivious_bind (oblivious_draw_bits 1294 64) fun _ _ => ?_
  refine oblivious_bind (oblivious_draw_bits 1295 2) fun _ _ => ?_
  refine oblivious_readPstateEL fun p1 p2 hel => ?_
  rw [hel]
  refine sync_bind_oblivious (tbi_syncPair ptr (!data) p2.EL) fun tbi => ?_
  refine oblivious_readPstateEL fun q1 q2 hel' => ?_
  rw [hel']
  refine sync_bind_oblivious (mtx_syncPair ptr (!data) q2.EL) fun mtx => ?_
  refine sync_bind_oblivious (bottom_syncPair _) fun bottom => ?_
  split
  · exact oblivious_pure ptr ptr
  · refine sync_bind_oblivious (by sync_step) fun orig => ?_
    refine oblivious_bind (computePAC_oblivious orig orig m1 m2 _ _ false) fun pac1 pac2 => ?_
    split
    · refine sync_bind_oblivious sync_haveEnhancedPAC2 fun enh => ?_
      split
      · refine sync_bind_oblivious (sync_assert _ _) fun _ => oblivious_pure _ _
      · refine sync_bind_oblivious (sync_assert _ _) fun _ => ?_
        refine sync_bind_oblivious (by sync_step) fun fpac => ?_
        split
        · exact auth_tail_oblivious _ _ _ _ _
        · exact oblivious_bind (oblivious_pure () ()) fun _ _ => oblivious_pure _ _
    · split
      · refine sync_bind_oblivious sync_haveEnhancedPAC2 fun enh => ?_
        refine sync_bind_oblivious (sync_assert _ _) fun _ => ?_
        refine sync_bind_oblivious (sync_assert _ _) fun _ => ?_
        refine sync_bind_oblivious (by sync_step) fun fpac => ?_
        split
        · exact auth_tail_oblivious _ _ _ _ _
        · exact oblivious_bind (oblivious_pure () ()) fun _ _ => oblivious_pure _ _
      · refine sync_bind_oblivious sync_haveEnhancedPAC2 fun enh => ?_
        split
        · refine sync_bind_oblivious (sync_assert _ _) fun _ => oblivious_pure _ _
        · refine sync_bind_oblivious (sync_assert _ _) fun _ => ?_
          refine sync_bind_oblivious (by sync_step) fun fpac => ?_
          split
          · exact auth_tail_oblivious _ _ _ _ _
          · exact oblivious_bind (oblivious_pure () ()) fun _ _ => oblivious_pure _ _

theorem authIA_oblivious (ptr m1 m2 : BitVec 64) (comb : Bool) :
    ObliviousPair (AuthIA ptr m1 comb) (AuthIA ptr m2 comb) := by
  unfold AuthIA
  refine sync_bind_oblivious (sync_draw_bool 1323) fun _ => ?_
  refine sync_bind_oblivious (sync_draw_bool 1324) fun _ => ?_
  refine sync_bind_oblivious (sync_draw_bits 1325 1) fun _ => ?_
  refine sync_bind_oblivious sync_apiaHi fun hi => ?_
  refine sync_bind_oblivious sync_apiaLo fun lo => ?_
  refine oblivious_readPstateEL fun p1 p2 hel => ?_
  rw [hel]
  refine sync_bind_oblivious (by sync_step) fun ctrl => ?_
  obtain ⟨en, t2, t3⟩ := ctrl
  dsimp only
  split
  · exact oblivious_pure ptr ptr
  · refine sync_bind_oblivious (by sync_step) fun prio => ?_
    split
    · exact oblivious_of_noOk (sailThrow_noOk _)
    · split
      · exact oblivious_bind_noOk_left (trapPac_noOk _)
      · split
        · refine sync_bind_oblivious el3undef_syncPair fun blk => ?_
          split
          · exact oblivious_of_noOk (sailThrow_noOk _)
          · exact oblivious_bind_noOk_left (trapPac_noOk _)
        · exact auth_oblivious ptr m1 m2 _ false 0#1 comb

theorem authIB_oblivious (ptr m1 m2 : BitVec 64) (comb : Bool) :
    ObliviousPair (AuthIB ptr m1 comb) (AuthIB ptr m2 comb) := by
  unfold AuthIB
  refine sync_bind_oblivious (sync_draw_bool 1328) fun _ => ?_
  refine sync_bind_oblivious (sync_draw_bool 1329) fun _ => ?_
  refine sync_bind_oblivious (sync_draw_bits 1330 1) fun _ => ?_
  refine sync_bind_oblivious sync_apibHi fun hi => ?_
  refine sync_bind_oblivious sync_apibLo fun lo => ?_
  refine oblivious_readPstateEL fun p1 p2 hel => ?_
  rw [hel]
  refine sync_bind_oblivious (by sync_step) fun ctrl => ?_
  obtain ⟨en, t2, t3⟩ := ctrl
  dsimp only
  split
  · exact oblivious_pure ptr ptr
  · refine sync_bind_oblivious (by sync_step) fun prio => ?_
    split
    · exact oblivious_of_noOk (sailThrow_noOk _)
    · split
      · exact oblivious_bind_noOk_left (trapPac_noOk _)
      · split
        · refine sync_bind_oblivious el3undef_syncPair fun blk => ?_
          split
          · exact oblivious_of_noOk (sailThrow_noOk _)
          · exact oblivious_bind_noOk_left (trapPac_noOk _)
        · exact auth_oblivious ptr m1 m2 _ false 1#1 comb

theorem addPAC_oblivious (ptr m1 m2 : BitVec 64) (key : BitVec 128) (data : Bool) :
    ObliviousPair (AddPAC ptr m1 key data) (AddPAC ptr m2 key data) := by
  unfold AddPAC
  refine oblivious_bind (oblivious_draw_bits 1296 64) fun _ _ => ?_
  refine oblivious_bind (oblivious_draw_bits 1297 64) fun _ _ => ?_
  refine oblivious_bind (oblivious_draw_bits 1298 1) fun _ _ => ?_
  refine oblivious_readPstateEL fun p1 p2 hel => ?_
  rw [hel]
  refine sync_bind_oblivious (tbi_syncPair ptr (!data) p2.EL) fun tbi => ?_
  refine oblivious_readPstateEL fun q1 q2 hel' => ?_
  rw [hel']
  refine sync_bind_oblivious (mtx_syncPair ptr (!data) q2.EL) fun mtx => ?_
  refine sync_bind_oblivious ptrRanges_syncPair fun hasRanges => ?_
  refine sync_bind_oblivious (by sync_step) fun selbit => ?_
  refine sync_bind_oblivious (by sync_step) fun useConst => ?_
  dsimp only
  refine sync_bind_oblivious (bottom_syncPair _) fun bottom => ?_
  split
  · exact oblivious_pure ptr ptr
  · try dsimp only
    refine sync_bind_oblivious (by sync_step) fun ext => ?_
    refine oblivious_bind (computePAC_oblivious ext ext m1 m2 _ _ false) fun pac1 pac2 => ?_
    refine sync_bind_oblivious (sync_assert _ _) fun _ => ?_
    refine oblivious_bind (by
      refine @Bool.casesOn (fun b => ObliviousPair (if b = true then _ else _) (if b = true then _ else _)) _ ?_ ?_
      · exact oblivious_pure _ _
      · refine sync_bind_oblivious sync_haveEnhancedPAC fun _ => ?_
        split
        · exact oblivious_pure _ _
        · exact sync_bind_oblivious sync_haveEnhancedPAC2 fun _ => oblivious_pure _ _) fun _ _ => ?_
    refine sync_bind_oblivious sync_haveEnhancedPAC2 fun enh => ?_
    split
    · split
      · refine sync_bind_oblivious (sync_assert _ _) fun _ => oblivious_pure _ _
      · refine sync_bind_oblivious (sync_assert _ _) fun _ => ?_
        refine sync_bind_oblivious (sync_assert _ _) fun _ => oblivious_pure _ _
    · split
      · refine sync_bind_oblivious (sync_assert _ _) fun _ => oblivious_pure _ _
      · split
        · refine sync_bind_oblivious (sync_assert _ _) fun _ => oblivious_pure _ _
        · refine sync_bind_oblivious (sync_assert _ _) fun _ => oblivious_pure _ _

theorem addPACIA_oblivious (ptr m1 m2 : BitVec 64) :
    ObliviousPair (AddPACIA ptr m1) (AddPACIA ptr m2) := by
  unfold AddPACIA
  refine sync_bind_oblivious (sync_draw_bool 1299) fun _ => ?_
  refine sync_bind_oblivious (sync_draw_bool 1300) fun _ => ?_
  refine sync_bind_oblivious (sync_draw_bits 1301 1) fun _ => ?_
  refine sync_bind_oblivious sync_apiaHi fun hi => ?_
  refine sync_bind_oblivious sync_apiaLo fun lo => ?_
  refine oblivious_readPstateEL fun p1 p2 hel => ?_
  rw [hel]
  refine sync_bind_oblivious (by sync_step) fun ctrl => ?_
  obtain ⟨en, t2, t3⟩ := ctrl
  dsimp only
  split
  · exact oblivious_pure ptr ptr
  · refine sync_bind_oblivious (by sync_step) fun prio => ?_
    split
    · exact oblivious_of_noOk (sailThrow_noOk _)
    · split
      · exact oblivious_bind_noOk_left (trapPac_noOk _)
      · split
        · refine sync_bind_oblivious el3undef_syncPair fun blk => ?_
          split
          · exact oblivious_of_noOk (sailThrow_noOk _)
          · exact oblivious_bind_noOk_left (trapPac_noOk _)
        · exact addPAC_oblivious ptr m1 m2 _ false

theorem addPACIB_oblivious (ptr m1 m2 : BitVec 64) :
    ObliviousPair (AddPACIB ptr m1) (AddPACIB ptr m2) := by
  unfold AddPACIB
  refine sync_bind_oblivious (sync_draw_bool 1304) fun _ => ?_
  refine sync_bind_oblivious (sync_draw_bool 1305) fun _ => ?_
  refine sync_bind_oblivious (sync_draw_bits 1306 1) fun _ => ?_
  refine sync_bind_oblivious sync_apibHi fun hi => ?_
  refine sync_bind_oblivious sync_apibLo fun lo => ?_
  refine oblivious_readPstateEL fun p1 p2 hel => ?_
  rw [hel]
  refine sync_bind_oblivious (by sync_step) fun ctrl => ?_
  obtain ⟨en, t2, t3⟩ := ctrl
  dsimp only
  split
  · exact oblivious_pure ptr ptr
  · refine sync_bind_oblivious (by sync_step) fun prio => ?_
    split
    · exact oblivious_of_noOk (sailThrow_noOk _)
    · split
      · exact oblivious_bind_noOk_left (trapPac_noOk _)
      · split
        · refine sync_bind_oblivious el3undef_syncPair fun blk => ?_
          split
          · exact oblivious_of_noOk (sailThrow_noOk _)
          · exact oblivious_bind_noOk_left (trapPac_noOk _)
        · exact addPAC_oblivious ptr m1 m2 _ false

end IsaWitness.Std.Leak
end
