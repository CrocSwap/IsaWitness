/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.Exception.Internal.RdFrames.Lo32
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySegment
public import IsaWitness.ModelIface.Arch.Exception.Internal.PcFrames
public import IsaWitness.ModelIface.Arch.Exception.Internal.ReadsAssembly
public import IsaWitness.ModelIface.Arch.Exception.Internal.Trace

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 (PC): along an observed entry, for any `q` whose VBAR and lower-level width are the model's,
the
`AArch64_BranchAddr` query at `entryView` has a value, and it is the PC written. Discharges
`PcRead`. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

theorem queryD_unique {α : Type} (x : SailM α) (s : State) (a b : α) (ha : QueryD x s a) (hb :
    QueryD x s b) :
    a = b := by
  obtain ⟨t1, h1, -⟩ := ha
  obtain ⟨t2, h2, -⟩ := hb
  rw [h1] at h2
  injection h2

theorem takeException_pc_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off :
    Int) (s : State)
    (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : EntrySeg2 el rec ret off s e t) (q : EntryQ)
    (hv : QueryD (VBAR_read el) s q.vbar)
    (hl : s.regs.PSTATE.EL.toNat < el.toNat → QueryD (lowerUsing32 el) s q.lower32) :
    ∃ pc, QueryD (AArch64_BranchAddr (vectorAddr q el s.regs.PSTATE off) el) (entryView el s) pc ∧
      t.regs._PC = pc := by
  obtain ⟨s2, u, vo, u3, spsr, u3', rec', u4, u5, u6, h2r, hmz, hvo, hsp, -, hpre, hh5, hp5, ht, -,
      -⟩ :=
    takeException_cuts_of_segment el rec ret off s hc hq e t h
  have pstateU : u.regs.PSTATE = s.regs.PSTATE := by
    have := mz_pstate el s2; rw [hmz] at this; exact this.trans (by simp [pst, h2r])
  have c0 : cfg u = cfg s := by
    have := mz_cfg el s2; rw [hmz] at this; exact this.trans (by simp [cfg, h2r])
  -- VBAR banks and xR through the prefix
  have v0 : vbarB u = vbarB s := by
    have := mz_vbar el s2; rw [hmz] at this; exact this.trans (by simp [vbarB, h2r])
  have v1 : vbarB u3 = vbarB u := by have := voBlock_vbar el off u; rw [hvo] at this; exact this
  have v2 : vbarB u3' = vbarB u3 := by
      have := spsrBlock_vbar el rec u3; rw [hsp] at this; exact this
  have v3 : vbarB u4 = vbarB u3' := by
      have := seg4pre_vbar el rec' ret vo u3'; rw [hpre] at this; exact this
  have v4 : vbarB u5 = vbarB u4 := by
      have := head5_vbar el rec' ret off vo spsr u4; rw [hh5] at this; exact this
  have x0 : xR u = xR s := by
    have := mz_xR el s2; rw [hmz] at this; exact this.trans (by simp [xR, h2r])
  have x1 : xR u3 = xR u := by have := voBlock_xR el off u; rw [hvo] at this; exact this
  have x2 : xR u3' = xR u3 := by have := spsrBlock_xR el rec u3; rw [hsp] at this; exact this
  have x3 : xR u4 = xR u3' := by
      have := seg4pre_xR el rec' ret vo u3'; rw [hpre] at this; exact this
  have x4 : xR u5 = xR u4 := by
      have := head5_xR el rec' ret off vo spsr u4; rw [hh5] at this; exact this
  obtain ⟨uu, -, hp, -, -⟩ := head5_vals el rec' ret off false vo spsr u4 u5 hh5
  have b5 : baR u5 = baR (entryView el s) := by
    have hx : xR u5 = xR s := x4.trans (x3.trans (x2.trans (x1.trans x0)))
    simp only [xR, Prod.mk.injEq] at hx
    simp only [baR, entryView, hp, hx, and_self]
  -- the post5 pieces
  rw [post5_split] at hp5
  obtain ⟨_, ua, h1, hp5⟩ := bind_ok hp5
  obtain ⟨b, ub, h2, hp5⟩ := bind_ok hp5
  obtain ⟨_, uc, h3, hp5⟩ := bind_ok hp5
  obtain ⟨_, ud, h4, hp5⟩ := bind_ok hp5
  obtain ⟨c, ue, h5, hp5⟩ := bind_ok hp5
  obtain ⟨_, uf, h6, hp5⟩ := bind_ok hp5
  rw [p5R_split] at hp5
  obtain ⟨_, ug, h7, hp5⟩ := bind_ok hp5
  have va : vbarB ua = vbarB u5 := by have := p5A_vbar u5; rw [h1] at this; exact this
  have vb : vbarB ub = vbarB ua := by have := nmi_vbar el ua; rw [h2] at this; exact this
  have vc : vbarB uc = vbarB ub := by have := p5N_vbar b ub; rw [h3] at this; exact this
  have vd : vbarB ud = vbarB uc := by have := p5M_vbar false uc; rw [h4] at this; exact this
  have ve : vbarB ue = vbarB ud := by have := pan_vbar ud; rw [h5] at this; exact this
  have vf : vbarB uf = vbarB ue := by have := p5P_vbar c ue; rw [h6] at this; exact this
  have vg : vbarB ug = vbarB uf := by have := pstateTail_vbar uf; rw [h7] at this; exact this
  have ba : baR ua = baR u5 := by have := p5A_baR u5; rw [h1] at this; exact this
  have bb : baR ub = baR ua := by have := nmi_baR el ua; rw [h2] at this; exact this
  have bc : baR uc = baR ub := by have := p5N_baR b ub; rw [h3] at this; exact this
  have bd : baR ud = baR uc := by have := p5M_baR false uc; rw [h4] at this; exact this
  have be : baR ue = baR ud := by have := pan_baR ud; rw [h5] at this; exact this
  have bf : baR uf = baR ue := by have := p5P_baR c ue; rw [h6] at this; exact this
  have bg : baR ug = baR uf := by have := pstateTail_baR uf; rw [h7] at this; exact this
  have bG : baR ug = baR (entryView el s) :=
    bg.trans (bf.trans (be.trans (bd.trans (bc.trans (bb.trans (ba.trans b5))))))
  have vG : vbarB ug = vbarB s := vg.trans (vf.trans (ve.trans (vd.trans (vc.trans (vb.trans
      (va.trans (v4.trans
    (v3.trans (v2.trans (v1.trans v0))))))))))
  -- the vector tail
  obtain ⟨w, ua', u1, ub', v, uc', hw, hH, hr, hb, hpc⟩ := vecTail_pc vo ug u6 hp5
  have bA : baR ua' = baR (entryView el s) := by
    have := vbar1_baR ug; rw [hw] at this; exact this.trans bG
  have bH : baR ub' = baR (entryView el s) := by
    have := hint_baR .BranchType_EXCEPTION ua'; rw [hH] at this
    exact (show baR ub' = baR u1 by simp only [baR, hr]).trans (this.trans bA)
  have elG : ug.regs.PSTATE.EL = el := by
    have := congrArg (fun p => p.1) bG; simpa [baR, entryView] using this
  have elA : ua'.regs.PSTATE.EL = el := by
    have := congrArg (fun p => p.1) bA; simpa [baR, entryView] using this
  have wv : w = q.vbar := vbar_value el hc.el_ne0 s ug elG vG q.vbar hv w ua' hw
  have vov : vo = vectorOffset el s.regs.PSTATE q.lower32 off := by
    have hlo := voBlock_lo el off u vo u3 hvo
    rw [pstateU] at hlo
    by_cases hlt : s.regs.PSTATE.EL.toNat < el.toNat
    · obtain ⟨ua0, b0, ub0, hca, hrun, hvo'⟩ := hlo.1 hlt
      have hb0 : b0 = q.lower32 :=
        queryD_unique _ s _ _ (lo32_queryD el ua0 s (hca.trans c0) b0 ub0 hrun) (hl hlt)
      simp only [vectorOffset, hlt, ↓reduceIte, hvo', hb0]
    · simp only [vectorOffset, hlt, ↓reduceIte, hlo.2 hlt]
  rw [vecWord_eq, wv, vov, elA] at hb
  have hb' : AArch64_BranchAddr (vectorAddr q el s.regs.PSTATE off) el ub' = .ok v uc' := hb
  refine ⟨v, queryD_transfer _ (branchAddr_rmte _ el) ub' (entryView el s) v uc'
    (branchAddr_congr _ el hc.el_ne0 ub' _ bH) hb', ?_⟩
  rw [ht, hpc]

theorem takeException_pc (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int) (s :
    State)
    (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) (q : EntryQ)
    (hv : QueryD (VBAR_read el) s q.vbar)
    (hl : s.regs.PSTATE.EL.toNat < el.toNat → QueryD (lowerUsing32 el) s q.lower32) :
    ∃ pc, QueryD (AArch64_BranchAddr (vectorAddr q el s.regs.PSTATE off) el) (entryView el s) pc ∧
      t.regs._PC = pc :=
  takeException_pc_of_segment el rec ret off s (hc.iesb) hq e t
    (takeException_seg2 el rec ret off s hc e t h) q hv hl

/-- `PcRead` holds along every observed entry. -/
theorem takeException_pcRead_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State)
    (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : EntrySeg2 el rec ret off s e t) : PcRead el off s :=
  fun q hv hl =>
      (takeException_pc_of_segment el rec ret off s hc hq e t h q hv hl).imp fun _ hp => hp.1

theorem takeException_pcRead (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s : State)
    (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) : PcRead el off s :=
  takeException_pcRead_of_segment el rec ret off s (hc.iesb) hq e t
    (takeException_seg2 el rec ret off s hc e t h)

/-- Along every observed entry some `q` satisfies `EntryQ.Reads` (the PC read included). -/
theorem takeException_reads'_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State)
    (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : EntrySeg2 el rec ret off s e t) : ∃ q : EntryQ, q.Reads el rec off s :=
  takeException_reads_of_segment el rec ret off s hc hq e t h (takeException_pcRead_of_segment el
      rec ret off s hc hq e t h)

theorem takeException_reads' (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s : State)
    (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) : ∃ q : EntryQ, q.Reads el rec
        off s :=
  takeException_reads'_of_segment el rec ret off s (hc.iesb) hq e t
    (takeException_seg2 el rec ret off s hc e t h)
end IsaWitness.Std.Exception
end
