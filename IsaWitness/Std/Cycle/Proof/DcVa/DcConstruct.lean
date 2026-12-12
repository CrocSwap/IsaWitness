/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.Proof.DcVa.DcScopeIntro
public import IsaWitness.Std.Cycle.Proof.DcVa.Zva
import IsaWitness.Std.Cycle.Proof.DcVa.DcNew
import IsaWitness.Std.Arch.Memory.Internal.MpamIFetch
import all IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
import all IsaWitness.Std.Cycle.Kit.Step.Internal.RunOK2
import all IsaWitness.Std.Kit.Memory.Defs.AccDescAtomicEL0
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Std.Kit.Memory.Internal.MpamEL0
import all IsaWitness.Std.Model.Regime

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Regime IsaWitness.Std.Mem
namespace IsaWitness.Std.Cycle.Proof.DcVa
set_option autoImplicit false


private theorem mpamCache (k : AccessType) (hk : k = .AccessType_DC ∨ k = .AccessType_IC)
    (r : Regs) (h0 : r.PSTATE.EL = EL0) (h32 : noAArch32Above r)
    (h64 : featureAt r .FEAT_AA64EL0 = true) (hv : SecurityEncodingValid r)
    (hn : r.PSTATE.nRW = 0#1) :
    ∃ label sites, ∀ t : State, t.regs = r → GenMPAMcurEL k t = .ok label (skipState sites t) := by
  rcases hk with rfl | rfl
  · refine ⟨mpamGPR0 r, mpamGPR0Sites r, fun t ht => ?_⟩
    have eq : GenMPAMatEL .AccessType_DC EL0 = GenMPAMatEL .AccessType_DCZero EL0 := by
      unfold GenMPAMatEL
      rfl
    unfold GenMPAMcurEL
    refine (bind_okS (x := readReg Register.PSTATE) (a := t.regs.PSTATE) (s' := t) rfl).trans ?_
    show GenMPAMatEL _ t.regs.PSTATE.EL t = _
    rw [ht, h0, eq]
    exact genMpamDCZero_run r h32 h64 t ht hv hn
  · refine ⟨mpamIFetch0 r, mpamIFetch0Sites r, fun t ht => ?_⟩
    have eq : GenMPAMatEL .AccessType_IC EL0 = GenMPAMatEL .AccessType_IFETCH EL0 := by
      unfold GenMPAMatEL
      rfl
    unfold GenMPAMcurEL
    refine (bind_okS (x := readReg Register.PSTATE) (a := t.regs.PSTATE) (s' := t) rfl).trans ?_
    show GenMPAMatEL _ t.regs.PSTATE.EL t = _
    rw [ht, h0, eq]
    exact genMpamIFetch_run r h32 h64 t ht hv hn

/-- The cache record is unrestricted. Both constructors preserve all three
state projections, including on the instruction-labelled MPAM path. -/
public theorem dcConstruct {W : Footprint} {sX s : State} (hC : GapCtx W sX) (hs : ExecInvW W sX s)
    (va : BitVec 64) (cr : CacheRecord) (k : AccessType) (hk : k = .AccessType_DC ∨ k = .AccessType_IC) :
    ∃ acc t c, (NewAccDesc k >>= fun a => pure { a with
      cacheop := cr.cacheop,
      cachetype := cr.cachetype, opscope := cr.opscope }) s = .ok acc t ∧
      t.regs = s.regs ∧ t.mem = s.mem ∧ t.tags = s.tags ∧ DcScope t va acc c ∧
      acc.acctype = k ∧ acc.write = false := by
  have user := hs.1.1.1.1.user
  have hNS := hs.1.1.1.2
  have hSec : security0 s.regs = .SS_NonSecure := by
    unfold security0
    simp only [hNS.1, hNS.2.1, hNS.2.2, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
    rfl
  obtain ⟨label, sites, hm⟩ := mpamCache k hk s.regs user.el0 user.noAArch32Above user.aa64el0
    user.securityEncoding user.aarch64
  have hnew := dcNew_run s k label sites user.el0 user.noAArch32Above user.securityEncoding hm
  let t := skipState sites (skipState (security0Sites s.regs) (bumpState 769 s))
  let acc := { newAccDescGPR0 (adDraw s) s.regs with
    acctype := k, mpam := label,
    cacheop := cr.cacheop, cachetype := cr.cachetype, opscope := cr.opscope }
  have hr : t.regs = s.regs := by simp only [t, skipState_regs, bump_regs]
  have hmem : t.mem = s.mem := (skipState_mem_dz _ _).trans ((skipState_mem_dz _ _).trans rfl)
  have ht : t.tags = s.tags := (skipState_tags_dz _ _).trans ((skipState_tags_dz _ _).trans rfl)
  have hi := execInvW_same hr hmem ht hs
  have kind : DcKind acc := by
    refine ⟨rfl, ?_⟩
    rcases hk with e | e
    · exact .inl ⟨e, rfl⟩
    · exact .inr (.inl ⟨e, rfl⟩)
  obtain ⟨c, hc⟩ := dcScope_of_fields hC hi va acc user.el0 hSec kind ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨acc, t, c, (bind_okS hnew).trans rfl, hr, hmem, ht, hc, rfl, rfl⟩

end IsaWitness.Std.Cycle.Proof.DcVa
