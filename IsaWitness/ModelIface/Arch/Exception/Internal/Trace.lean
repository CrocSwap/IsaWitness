/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.Trace
import IsaWitness.ModelIface.Arch.Exception.Defs.Trace
public import IsaWitness.ModelIface.Arch.Exception.Internal.Seg4Split
public import IsaWitness.ModelIface.Arch.Exception.Internal.Head5
public import IsaWitness.ModelIface.Arch.Exception.Internal.Only
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 step 3 (trace values): an observed exception from `seg2` ends in a state whose ELR, SPSR, EL,
nRW and SP at the
target level are the entry's. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
set_option maxRecDepth 100000
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 2000000

source_projection_frame voBlock_osec : fun (el : BitVec 2) (off : Int) => voBlock el off using osec
source_projection_frame spsrBlock_osec : fun (el : BitVec 2) (rec : ExceptionRecord) =>
    spsrBlock el rec using osec
source_projection_frame seg4pre_osec : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (vo : Int) =>
  seg4pre el rec ret vo using osec
source_projection_frame head5_osec : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int)
  (spsr : BitVec 64) => head5 el rec ret off false false vo spsr using osec
source_projection_frame post5_osec : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int)
  (spsr : BitVec 64) => post5 el rec ret off false false vo spsr using osec

source_projection_frame mz_pstate : fun (el : BitVec 2) => MaybeZeroSVEUppers el using pst

exception_tail_success_frame post5_pV : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec
    64) (off : Int)
    (vo : Int) (spsr : BitVec 64) => post5 el rec ret off false false vo spsr using pV

theorem bind_user {α β : Type} {x : SailM α} {f : α → SailM β} {s t : State} {e : exception}
    (h : (x >>= f) s = .error (.User e) t) (hx : ∀ e' u, x s ≠ .error (.User e') u) :
    ∃ v u, x s = .ok v u ∧ f v u = .error (.User e) t := by
  rcases bind_error h with h1 | h1
  · exact absurd h1 (hx _ _)
  · exact h1

theorem bank_of_pV (el : BitVec 2) (a b : State) (h : pV a = pV b) :
    a.regs.PSTATE.EL = b.regs.PSTATE.EL ∧ a.regs.PSTATE.nRW = b.regs.PSTATE.nRW ∧ a.regs.PSTATE.SP =
        b.regs.PSTATE.SP ∧
      a.regs.bank_BitVec_64 (elrOf el) = b.regs.bank_BitVec_64 (elrOf el) ∧
      a.regs.bank_BitVec_64 (spsrOf el) = b.regs.bank_BitVec_64 (spsrOf el) := by
  simp only [pV, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, e1, e2, e3, p1, p2, p3⟩ := h
  refine ⟨h1, h2, h3, ?_, ?_⟩
  · unfold elrOf; split <;> assumption
  · unfold spsrOf; split <;> assumption

/-- **E1 step 3 (trace).** An observed architectural exception of `seg2`, from a state with no
exception catch
configured, ends with `ELR_ELx = ret`, `SPSR_ELx` = the value `spsrBlock` computed, and PSTATE.{EL,
nRW, SP} =
(el, 0, 1). -/
theorem seg2_trace (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (u t :
    State)
    (e : exception) (hq : (osec u).extractLsb' 0 32 = 0#32)
    (h : seg2 el rec ret off false false u = .error (.User e) t) :
    ∃ (vo : Int) (spsr : BitVec 64) (u3 u3' : State), voBlock el off u = .ok vo u3 ∧
      spsrBlock el rec u3 = .ok spsr u3' ∧
      t.regs.bank_BitVec_64 (elrOf el) = ret ∧ t.regs.bank_BitVec_64 (spsrOf el) = spsr ∧
      t.regs.PSTATE.EL = el ∧ t.regs.PSTATE.nRW = 0#1 ∧ t.regs.PSTATE.SP = 1#1 := by
  rw [seg2_vo] at h
  obtain ⟨vo, u3, hvo, h⟩ := bind_user h (voBlock_noUser el off u)
  rw [seg3_spsr] at h
  obtain ⟨spsr, u3', hsp, h⟩ := bind_user h (spsrBlock_noUser el rec u3)
  simp only [bind, EStateM.bind, pure, EStateM.pure, HaveNV2Ext, isFeatureImplemented_run] at h
  obtain ⟨rec', h⟩ : ∃ rec' : ExceptionRecord,
      seg4 el rec' ret off false false vo spsr u3' = .error (.User e) t := ⟨_, h⟩
  rw [seg4_split] at h
  obtain ⟨_, u4, hpre, h⟩ := bind_user h (seg4pre_noUser el rec' ret vo u3')
  rw [seg5_split] at h
  obtain ⟨_, u5, hh5, h⟩ := bind_user h (head5_noUser el rec' ret off vo spsr u4)
  obtain ⟨_, u6, hp5, h⟩ := bind_user h (post5_noUser el rec' ret off vo spsr u5)
  have ho6 : osec u6 = osec u := by
    have a1 := voBlock_osec el off u; rw [hvo] at a1
    have a2 := spsrBlock_osec el rec u3; rw [hsp] at a2
    have a3 := seg4pre_osec el rec' ret vo u3'; rw [hpre] at a3
    have a4 := head5_osec el rec' ret off vo spsr u4; rw [hh5] at a4
    have a5 := post5_osec el rec' ret off vo spsr u5; rw [hp5] at a5
    exact a5.trans (a4.trans (a3.trans (a2.trans a1)))
  have hq6 : (u6.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32 := by
    have : u6.regs.bank_BitVec_64 .OSECCR_EL1 = osec u := ho6
    rw [this]; exact hq
  obtain ⟨hcn, hck⟩ := catch_quiet u6 hq6
  simp only [catchEoi] at h
  rcases bind_error h with hk | ⟨_, u7, hc7, heoi⟩
  · exact absurd hk (hcn e t)
  · have ht : t = u7 := by
      simp [EndOfInstruction, PreSail.sailThrow, sailThrow, throw, throwThe, MonadExceptOf.throw,
        EStateM.throw] at heoi
      exact heoi.2.symm
    subst ht
    have hr7 : t.regs = u6.regs := congrArg Prod.fst (hck t hc7)
    obtain ⟨u0, hne, hP, hE, hS⟩ := head5_vals el rec' ret off false vo spsr u4 u5 hh5
    obtain ⟨b1, b2, b3, b4, b5⟩ := bank_of_pV el u6 u5 (post5_pV el rec' ret off vo spsr u5 () u6
        hp5)
    refine ⟨vo, spsr, u3, u3', hvo, hsp, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hr7, b4, hE]
    · rw [hr7, b5, hS]
    · rw [hr7, b1, hP]
    · rw [hr7, b2, hP]
    · rw [hr7, b3, hP]

/-- From the ordinary-entry context, an observed exception of entry is one of `seg2`, run after
`MaybeZeroSVEUppers`
from a state with the pre-state's registers. -/
theorem takeException_seg2 (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s
    : State)
    (hc : EntryCtx el s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    ∃ s2 u : State, s2.regs = s.regs ∧ MaybeZeroSVEUppers el s2 = .ok () u ∧
      seg2 el rec ret off false false u = .error (.User e) t := by
  have hEL : haveELB s.regs el = true := by
    have := hc.haveEL; unfold Query at this; rw [haveEL_run] at this; injection this
  obtain ⟨s1, h32, h1r, h1m, h1t, -⟩ := hc.targetA64
  have hH : haltedB s.regs = false := by
    have := hc.notHalted; unfold Query at this; rw [halted_run] at this; injection this
  have hI : featureAt s.regs .FEAT_IESB = false ∨
      ∃ v, QueryD (SCTLR_read el) s v ∧ _get_SCTLRType_IESB v = 0#1 ∧ featureAt s.regs
          .FEAT_DoubleFault = false := by
    rcases hc.noIesb with h0 | ⟨v, hv, hb, hd⟩
    · exact Or.inl (query_feat _ _ _ h0)
    · exact Or.inr ⟨v, hv, hb, query_feat _ _ _ hd⟩
  have hT : featureAt s.regs .FEAT_TME = false ∨ s.regs.TSTATE.depth = 0 := by
    rcases hc.noTx with h0 | h0
    · exact Or.inl (query_feat _ _ _ h0)
    · exact Or.inr h0
  obtain ⟨s2, h2r, -, -, heq⟩ := take_prefix_gen el rec ret off s s1 hEL h32 h1r h1m h1t hc.notBelow
      hH hI hT
  rw [heq] at h
  have hn2 : s2.regs.PSTATE.nRW = 0#1 := by rw [h2r]; exact hc.fromA64
  rcases usingAArch32_nrw0 s2 hn2 with hU | ⟨m, hU⟩
  · obtain ⟨u, hmz, hs2⟩ := takeTail_step el rec ret off s2 t e h hU (fun e' u =>
      mz_noUser el s2 e' u)
    exact ⟨s2, u, h2r, hmz, hs2⟩
  · rw [takeTail_unfold] at h
    simp only [bind, EStateM.bind, hU] at h
    cases h

/-- **E1 step 3 (trace, entry).** Under the ordinary-entry context and `CatchQuiet`, an observed
exception of entry
ends with `ELR_ELx = ret`, `SPSR_ELx` = the `spsrBlock` value, PSTATE.{EL, nRW, SP} = (el, 0, 1). -/
theorem takeException_trace (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s
    : State)
    (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    ∃ (vo : Int) (spsr : BitVec 64) (u u3 u3' : State), u.regs.PSTATE = s.regs.PSTATE ∧
      voBlock el off u = .ok vo u3 ∧ spsrBlock el rec u3 = .ok spsr u3' ∧
      t.regs.bank_BitVec_64 (elrOf el) = ret ∧ t.regs.bank_BitVec_64 (spsrOf el) = spsr ∧
      t.regs.PSTATE.EL = el ∧ t.regs.PSTATE.nRW = 0#1 ∧ t.regs.PSTATE.SP = 1#1 := by
  obtain ⟨s2, u, h2r, hmz, hs2⟩ := takeException_seg2 el rec ret off s hc e t h
  have hou : osec u = osec s := by
    have := mz_osec el s2; rw [hmz] at this; exact this.trans (by simp [osec, h2r])
  have hpu : u.regs.PSTATE = s.regs.PSTATE := by
    have := mz_pstate el s2; rw [hmz] at this; exact this.trans (by simp [pst, h2r])
  obtain ⟨vo, spsr, u3, u3', hvo, hsp, rest⟩ := seg2_trace el rec ret off u t e (by
      rw [hou]; exact hq) hs2
  exact ⟨vo, spsr, u, u3, u3', hpu, hvo, hsp, rest⟩

end IsaWitness.Std.Exception
