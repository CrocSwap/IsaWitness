/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Defs.PcTrace
import IsaWitness.ModelIface.Arch.Exception.Defs.PcTrace
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySegment
public import IsaWitness.ModelIface.Arch.Exception.Internal.BranchPc
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryCuts
public import IsaWitness.ModelIface.Arch.Exception.Internal.Post5Reads
public import IsaWitness.ModelIface.Core.Tools.ProjectionFrame
public import IsaWitness.ModelIface.Arch.Exception.Internal.Drive
public import IsaWitness.ModelIface.Core.Tools.ReadCongr

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! E1 (PC): the state `vecTail` runs from, along an observed entry: PSTATE.EL is the target, the
VBAR banks are the
pre-state's. -/
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
namespace IsaWitness.Std.Exception
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000

source_projection_frame mz_vbar : fun (el : BitVec 2) => MaybeZeroSVEUppers el using vbarB
source_projection_frame voBlock_vbar : fun (el : BitVec 2) (off : Int) => voBlock el off using vbarB
source_projection_frame spsrBlock_vbar : fun (el : BitVec 2) (rec : ExceptionRecord) =>
    spsrBlock el rec using vbarB
source_projection_frame seg4pre_vbar : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (vo : Int) =>
  seg4pre el rec ret vo using vbarB
source_projection_frame head5_vbar : fun (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int)
  (spsr : BitVec 64) => head5 el rec ret off false false vo spsr using vbarB
source_projection_frame p5A_vbar : p5A using vbarB
source_projection_frame nmi_vbar : fun (el : BitVec 2) => nmiCond el using vbarB
source_projection_frame p5N_vbar : fun (b : Bool) => p5N b using vbarB
source_projection_frame p5M_vbar : fun (f : Bool) => p5M f using vbarB
source_projection_frame pan_vbar : panCond using vbarB
source_projection_frame p5P_vbar : fun (b : Bool) => p5P b using vbarB
source_projection_frame pstateTail_vbar : pstateTail using vbarB
source_projection_frame p5P_el : fun (b : Bool) => p5P b using elB
source_projection_frame pstateTail_el : pstateTail using elB

drive_interface vb_native, vb_eq, vb_spec : fun (s : State) (el : BitVec 2) => VBAR_read el s
read_congr vb_congr : vb_spec

/-- Along an observed entry, `vecTail` runs from a state with PSTATE.EL = el and the pre-state's
  VBAR banks. -/
theorem takeException_vecTail_of_segment (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64)
    (off : Int) (s : State)
    (hc : Iesb.EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : EntrySeg2 el rec ret off s e t) :
    ∃ (vo : Int) (uv u6 : State), uv.regs.PSTATE.EL = el ∧ vbarB uv = vbarB s ∧ vecTail vo uv = .ok
        () u6 ∧
      t.regs._PC = u6.regs._PC ∧
      ∃ (u : State) (u3 : State), cfg u = cfg s ∧ voBlock el off u = .ok vo u3 := by
  obtain ⟨s2, u, vo, u3, spsr, u3', rec', u4, u5, u6, h2r, hmz, hvo, hsp, -, hpre, hh5, hp5, ht, -,
      -⟩ :=
    takeException_cuts_of_segment el rec ret off s hc hq e t h
  have v0 : vbarB u = vbarB s := by
    have := mz_vbar el s2; rw [hmz] at this; exact this.trans (by simp [vbarB, h2r])
  have c0 : cfg u = cfg s := by
    have := mz_cfg el s2; rw [hmz] at this; exact this.trans (by simp [cfg, h2r])
  have v1 : vbarB u3 = vbarB u := by have := voBlock_vbar el off u; rw [hvo] at this; exact this
  have v2 : vbarB u3' = vbarB u3 := by
      have := spsrBlock_vbar el rec u3; rw [hsp] at this; exact this
  have v3 : vbarB u4 = vbarB u3' := by
      have := seg4pre_vbar el rec' ret vo u3'; rw [hpre] at this; exact this
  have v4 : vbarB u5 = vbarB u4 := by
      have := head5_vbar el rec' ret off vo spsr u4; rw [hh5] at this; exact this
  obtain ⟨uu, -, hp, -, -⟩ := head5_vals el rec' ret off false vo spsr u4 u5 hh5
  have e5 : u5.regs.PSTATE.EL = el := by rw [hp]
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
  have ca : cfg ua = cfg u5 := by have := p5A_cfg u5; rw [h1] at this; exact this
  have cb : cfg ub = cfg ua := cfg_of_rmte _ _ (by
      have := nmi_rmte el ua; rw [h2] at this; exact this)
  have cc : cfg uc = cfg ub := by have := p5N_cfg b ub; rw [h3] at this; exact this
  have cd : cfg ud = cfg uc := by have := p5M_cfg false uc; rw [h4] at this; exact this
  have ce : cfg ue = cfg ud := cfg_of_rmte _ _ (by have := pan_rmte ud; rw [h5] at this; exact this)
  have ef : elB uf = elB ue := by have := p5P_el c ue; rw [h6] at this; exact this
  have eg : elB ug = elB uf := by have := pstateTail_el uf; rw [h7] at this; exact this
  have ee : ue.regs.PSTATE.EL = el :=
    (congrArg (fun p => p.1) (ce.trans (cd.trans (cc.trans (cb.trans ca))))).trans e5
  refine ⟨vo, ug, u6, ?_, ?_, hp5, by rw [ht], u, u3, c0, hvo⟩
  · have : elB ug = elB ue := eg.trans ef
    simp only [elB] at this; rw [this]; exact ee
  · exact vg.trans (vf.trans (ve.trans (vd.trans (vc.trans (vb.trans (va.trans (v4.trans (v3.trans
      (v2.trans
      (v1.trans v0))))))))))

theorem takeException_vecTail (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
    (s : State)
    (hc : EntryCtx el s) (hq : CatchQuiet s) (e : exception) (t : State)
    (h : AArch64_TakeException el rec ret off s = .error (.User e) t) :
    ∃ (vo : Int) (uv u6 : State), uv.regs.PSTATE.EL = el ∧ vbarB uv = vbarB s ∧ vecTail vo uv = .ok
        () u6 ∧
      t.regs._PC = u6.regs._PC ∧
      ∃ (u : State) (u3 : State), cfg u = cfg s ∧ voBlock el off u = .ok vo u3 :=
  takeException_vecTail_of_segment el rec ret off s (hc.iesb) hq e t
    (takeException_seg2 el rec ret off s hc e t h)

/-- The VBAR value the model reads at the target level is the statement's `q.vbar` (read at the
  pre-state). -/
theorem vbar_value (el : BitVec 2) (hne : el ≠ 0#2) (s uv : State) (hEL : uv.regs.PSTATE.EL = el)
    (hv : vbarB uv = vbarB s) (qv : BitVec 64) (hq : QueryD (VBAR_read el) s qv) (w : BitVec 64) (ua
        : State)
    (h : VBAR_read__1 () uv = .ok w ua) : w = qv := by
  have hs : S1TranslationRegime__1 () uv = .ok el uv := by
    have h0 : (el != EL0) = true := by
      simp only [EL0, bne_iff_ne, ne_eq]; exact hne
    simp [S1TranslationRegime__1, S1TranslationRegime, bind, EStateM.bind, readReg, PreSail.readReg,
        get, getThe,
      MonadStateOf.get, EStateM.get, hEL, h0, pure, EStateM.pure]
  simp only [VBAR_read__1, bind, EStateM.bind, hs] at h
  simp only [vbarB, Prod.mk.injEq] at hv
  obtain ⟨t', ht'⟩ := vb_congr el uv s hv.2.2 hv.1 hv.2.1 w ua h
  obtain ⟨t0, ht0, -⟩ := hq
  rw [ht0] at ht'
  injection ht' with hw
  exact hw.symm

end IsaWitness.Std.Exception
