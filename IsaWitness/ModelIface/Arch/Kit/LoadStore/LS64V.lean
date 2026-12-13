/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64V.Defs
import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64V.Defs
public import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64Store

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # LOAD/STORE kit: ST64BV

`CheckST64BVEnabled` is `CheckLDST64BEnabled` with `EnASR` for `EnALS`, its draw at 2406 and the
syndrome zero:
`checkLSV_eq`, `lsvTrapProg`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.MemStep
open IsaWitness.Std.SimdAccess (el2At el2Sites hostAt hostSites hcrTge)
open IsaWitness.Std.Forms.Branch (hcrxAvailable)
open IsaWitness.Std.LdstKit.BigEnd (bigEndProg bigEndProg_run bigEndState_regs bigEndState bigEnd0)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

private theorem host_at' (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    IsInHost () t = .ok (hostAt s.regs) (BtiStep.bumpsState (hostSites s.regs) t) := by
  have := SimdAccess.isInHost_run t (ht ▸ hm.el0) (ht ▸ hm.noAArch32Above) (ht ▸ hm.aa64el0)
  rwa [ht] at this

private theorem el2_at' (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    EL2Enabled () t = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) t) := by
  rw [Regime.el2Enabled_run, SimdAccess.el2EnabledSites t (ht ▸ hm.noAArch32Above) (ht ▸
      hm.aa64el0), ht]

private theorem hcrx_at' (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    IsHCRXEL2Enabled () t = .ok (hcrxAvailable s.regs && el2At s.regs)
      (BtiStep.bumpsState (if hcrxAvailable s.regs then el2Sites s.regs else []) t) := by
  have := Forms.Branch.hcrxPlan t
    ⟨ht ▸ hm.el0, ht ▸ hm.nRW, ht ▸ hm.aa64el0, ht ▸ hm.noAArch32Above, ht ▸
        hm.implementationParameters⟩
  rw [this, ht]
  split <;> rfl

theorem checkLSV_eq (s : State) (hm : MemReady s) :
    CheckST64BVEnabled () s =
      if lsvTrap s.regs then
          LDST64BTrap (lsvEl s.regs) lsvIss (BtiStep.bumpsState (lsvSites s.regs) s)
      else .ok () (BtiStep.bumpsState (lsvSites s.regs) s) := by
  have hH : ∀ L, IsInHost () (BtiStep.bumpsState L s) =
      .ok (hostAt s.regs) (BtiStep.bumpsState (L ++ hostSites s.regs) s) := fun L => by
    rw [host_at' s _ hm (BtiStep.bumpsState_regs _ _), bs_bs]
  have hE : ∀ L, EL2Enabled () (BtiStep.bumpsState L s) =
      .ok (el2At s.regs) (BtiStep.bumpsState (L ++ el2Sites s.regs) s) := fun L => by
    rw [el2_at' s _ hm (BtiStep.bumpsState_regs _ _), bs_bs]
  have hX : ∀ L, IsHCRXEL2Enabled () (BtiStep.bumpsState L s) =
      .ok (hcrxAvailable s.regs && el2At s.regs)
        (BtiStep.bumpsState (L ++ if hcrxAvailable s.regs then el2Sites s.regs else []) s) := fun
            L => by
    rw [hcrx_at' s _ hm (BtiStep.bumpsState_regs _ _), bs_bs]
  have h0 : (Register.PSTATE.get s.regs).EL = EL0 := hm.el0
  unfold CheckST64BVEnabled
  refine (Regime.bind_okS (s' := bumpState 2406 s) rfl).trans ?_
  rw [bs_one]
  simp only [lsvTrap, lsvTrap1, lsvHcrx, lsvEl, lsvSites, enASR1, enASR2, enASRx, hcrTge]
  rcases Bool.eq_false_or_eq_true (hostAt s.regs) with hh | hh <;>
  rcases Bool.eq_false_or_eq_true (el2At s.regs) with he | he <;>
  rcases Bool.eq_false_or_eq_true (hcrxAvailable s.regs) with hx | hx <;>
  rcases Bool.eq_false_or_eq_true (_get_SCTLR_EL1_Type_EnASR (Register.SCTLR_EL1.get s.regs) == 0#1)
      with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (_get_SCTLR_EL2_Type_EnASR (Register.SCTLR_EL2.get s.regs) == 0#1)
      with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (_get_HCRX_EL2_Type_EnASR (Register.HCRX_EL2.get s.regs) == 0#1)
      with h3 | h3 <;>
  rcases Bool.eq_false_or_eq_true (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) with
      ht | ht <;>
  simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, BtiStep.bumpsState_regs,
      h0,
    beq_self_eq_true, ↓reduceIte, hH, hE, hX, hh, he, hx, h1, h2, h3, ht, Bool.not_true,
        Bool.not_false,
    Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false,
        Bool.true_or,
    Bool.false_or, Bool.false_eq_true, List.append_assoc, List.cons_append, List.nil_append,
        List.append_nil] <;>
  rfl

theorem ldst64bTrapV_eq (el : BitVec 2) (s : State) :
    LDST64BTrap el lsvIss s =
      AArch64_TakeException el (lsvRec (SimdAccess.syndrome s).1) s.regs._PC 0 (SimdAccess.syndrome
          s).2 := by
  unfold LDST64BTrap
  simp only [bind, EStateM.bind, thisInstrAddr_run, SimdAccess.exceptionSyndrome_run]
  rfl

theorem lsvTrapProg_run (el : BitVec 2) (s : State) : (lsvTrapProg el).run s = LDST64BTrap el lsvIss
    s := by
  rw [ldst64bTrapV_eq]
  unfold lsvTrapProg SimdAccess.syndrome
  simp only [Prog.run_choose, Undef.run, ModelGen.run_ExceptionRecord, ModelGen.run_PASpace,
      ModelGen.run_AccessDescriptor]
  let s1 := bumpState 721 s
  let s2 := bumpState 137 s1
  let s3 := bumpState 6 s2
  have h1 := undef_pure (.model .«ExceptionRecord») (by
    intro l state; exact ⟨_, rfl⟩) (nextLabel 721 s) s1
  have h2 := undef_pure (.model .«PASpace») (by
    intro l state; exact ⟨_, rfl⟩) (nextLabel 137 s1) s2
  have h3 := undef_pure (.bits 56) (by trivial) (nextLabel 6 s2) s3
  obtain ⟨rec, hrec⟩ := h1
  obtain ⟨sp, hsp⟩ := h2
  obtain ⟨pa, hpa⟩ := h3
  simp only [Undef.run, ModelGen.run_ExceptionRecord, ModelGen.run_PASpace,
      ModelGen.run_AccessDescriptor] at hrec hsp hpa
  simp only [hrec, hsp, hpa, Prog.run_call, Call.run, Exc.run, s1, s2, s3, Regime.bump_regs]
  obtain ⟨e, t, ht⟩ := (ae_take el (lsvRec (SimdAccess.smTrapRecord rec sp pa)) s.regs._PC 0).err s3
  simp [ht, s1, s2, s3]


theorem ae_ldst64bTrapV (el : BitVec 2) : AlwaysErr (LDST64BTrap el lsvIss) :=
  ⟨fun s => by rw [ldst64bTrapV_eq]; exact (ae_take _ _ _ _).err _⟩

theorem lsvCheck_run (m : SailM Unit) (k : Prog) (s : State) (hm : MemReady s)
    (hk : ∀ t, MemReady t → m t = k.run t) :
    (CheckST64BVEnabled () >>= fun _ => m) s = (lsvCheck k).run s := by
  have hm' : MemReady (BtiStep.bumpsState (lsvSites s.regs) s) := memReady_regs
      (BtiStep.bumpsState_regs _ _) hm
  simp only [lsvCheck, Prog.run_skip, Prog.run_peek]
  rw [show skipState (lsvSites s.regs) s = BtiStep.bumpsState (lsvSites s.regs) s from rfl,
    BtiStep.bumpsState_regs]
  show EStateM.bind (CheckST64BVEnabled ()) (fun _ => m) s = _
  rw [EStateM.bind, checkLSV_eq s hm]
  cases ht : lsvTrap s.regs
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hk _ hm'
  · simp only [↓reduceIte, lsvTrapProg_run]
    obtain ⟨e, t, he⟩ := (ae_ldst64bTrapV (lsvEl s.regs)).err (BtiStep.bumpsState (lsvSites s.regs)
        s)
    rw [he]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.UserView.readCfg_occ" in
source_success_projection_frame memStore64BRet_readCfg :
  (fun (va : BitVec 64) (v : BitVec 512) (acc : AccessDescriptor) => MemStore64BWithRet va v acc)
      using UserView.readCfg

theorem stv_run (lst : BitVec 2) (Rn Rt Rs : BitVec 5) (ht : Rt.toNat + 7 < 31) (tc : Bool) (s :
    State)
    (hm : MemReady s) :
    execute_aarch64_instrs_memory_atomicops_st_acc_st64bv Rs lst .MemOp_STORE Rn.toNat Rs.toNat
        Rt.toNat tc s =
      (stvProg Rn Rt Rs tc).run s := by
  unfold execute_aarch64_instrs_memory_atomicops_st_acc_st64bv stvProg
  refine lsvCheck_run _ _ s hm fun t ht0 => ?_
  refine bitsDraw_run 4988 512 _ _ t fun d0 => ?_
  simp only [Prog.run_bump]
  refine (Regime.bind_okS (s' := bumpState 4989 (bumpState 4988 t)) rfl).trans ?_
  obtain ⟨v0, hv0⟩ : ∃ v0, (do undefined_bitvector_at (← occLabel 4990) 64 : SailM (BitVec 64))
      (bumpState 4989 (bumpState 4988 t)) = .ok v0 (bumpState 4990 (bumpState 4989 (bumpState 4988
          t))) :=
    ⟨_, rfl⟩
  refine (Regime.bind_okS hv0).trans ?_
  have h2 : MemReady (bumpState 4990 (bumpState 4989 (bumpState 4988 t))) :=
    memReady_regs (s := t) (t := bumpState 4990 (bumpState 4989 (bumpState 4988 t))) rfl ht0
  rw [accLS64Prog_run]
  refine (Regime.bind_okS (createAccDescLS64_run _ _ _ h2)).trans ?_
  have h3 : MemReady (skipState (Mem.accSites (bumpState 4990 (bumpState 4989 (bumpState 4988
      t))).regs)
      (bumpState 769 (bumpState 4990 (bumpState 4989 (bumpState 4988 t))))) :=
    memReady_regs (s := bumpState 4990 (bumpState 4989 (bumpState 4988 t)))
      (by simp [skipState_regs, Regime.bump_regs]) h2
  generalize hacc : accLS640 MemOp.MemOp_STORE tc
    (Mem.adDraw (bumpState 4990 (bumpState 4989 (bumpState 4988 t))))
    (bumpState 4990 (bumpState 4989 (bumpState 4988 t))).regs = acc
  have hNV2 : (acc.acctype == .AccessType_NV2) = false := by
    subst hacc; rfl
  generalize skipState _ _ = u at h3 ⊢
  refine Eq.trans ?lhs (st64Loop_run acc.acctype hNV2 Rt ht (d0, v0) ?m _ u h3 ?fin)
  case lhs =>
    show EStateM.bind _ _ u = _
    simp only [RangeTransfer.model, RangeFold.bounds, st64Step, map_eq_pure_bind, bind_assoc,
        pure_bind, bind_pure]
    rfl
  case fin =>
    intro a w hw
    refine baseProg_run Rn _ _ _ hw fun addr u hu => ?_
    have hu3 : MemReady u := memReady_regs hu hw
    simp only [Prog.run_call, Call.run, Mem.Call.run]
    cases hr : MemStore64BWithRet addr a.1 acc u with
    | error e u' =>
      show EStateM.bind (MemStore64BWithRet addr a.1 acc) _ u = _
      simp only [EStateM.bind, hr]
    | ok x u' =>
      have hu' : MemReady u' := memReady_of_readCfg (memStore64BRet_readCfg addr a.1 acc u x u' hr)
          hu3
      refine (Regime.bind_okS hr).trans ?_
      unfold statusProg
      by_cases hs : Rs.toNat = 31
      · simp only [hs, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, pure_bind]
        exact speTail_run _
      · have hs' : (Rs.toNat != 31) = true := by simpa using hs
        simp only [hs', ↓reduceIte, hs]
        exact setXR_run Rs hs x speTail _ u' hu' fun t _ => speTail_run t

/-! ## Reads and effects -/

private theorem lsvAgree {r r' : Regs} (h : Agree ls64Reads r r') :
    SysEq r r' ∧ r.bank_BitVec_64 .HCRX_EL2 = r'.bank_BitVec_64 .HCRX_EL2 :=
  ⟨sysEq_of_agree fun l hl => h l (ldst_sub_ls64 l hl),
    agree_b64 h _ (List.mem_append_right _ (by decide))⟩

theorem lsvData_agree {r r' : Regs} (h : Agree ls64Reads r r') :
    lsvSites r = lsvSites r' ∧ (lsvTrap r, lsvEl r) = (lsvTrap r', lsvEl r') := by
  obtain ⟨e, hcrx⟩ := lsvAgree h
  have f := e.feat
  have scr := e.b64 .SCR_EL3 (by decide)
  have hcr := e.b64 .HCR_EL2 (by decide)
  have sc1 := e.b64 .SCTLR_EL1 (by decide)
  have sc2 := e.b64 .SCTLR_EL2 (by decide)
  constructor <;>
  simp only [lsvSites, lsvTrap, lsvTrap1, lsvHcrx, lsvEl, enASR1, enASR2, enASRx, hcrTge, hostSites,
      hostAt,
    el2Sites, el2At, SimdAccess.hostBits, hcrxAvailable, SimdAccess.hasEL2, SimdAccess.hasEL3,
        SimdAccess.nonSecure,
    SimdAccess.secureEL2, SimdAccess.secureEL2Allowed, featureAt_congr f, Register.SCR_EL3,
        Register.HCR_EL2,
    Register.HCRX_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2, Regs.ref_BitVec_64, scr, hcr, hcrx,
        sc1, sc2] <;> rfl

theorem lsvTrapProg_reads (el : BitVec 2) : (lsvTrapProg el).Reads ls64Reads :=
  .choose fun _ => .choose fun _ => .choose fun _ =>
    .call (fun s s' h => by
      have := IsaWitness.Std.agree_PC h (ldst_sub_ls64 _ (ldstReads_bti _ (by
          simp [BtiStep.btiReads])))
      simp only [this]) fun _ => .done

theorem lsvCheck_reads {k : Prog} (hk : k.Reads ls64Reads) : (lsvCheck k).Reads ls64Reads :=
  .skip (fun _ _ h => (lsvData_agree h).1) <| .peek (fun _ _ h => (lsvData_agree h).2) fun p => by
    split
    · exact lsvTrapProg_reads _
    · exact hk

theorem lsvTrapProg_fx (el : BitVec 2) : FxL (lsvTrapProg el) :=
  ⟨.choose fun _ => .choose fun _ => .choose fun _ => .call fun _ => .done,
   .choose fun _ => .choose fun _ => .choose fun _ =>
     .call (fun _ => by simp [Call.kind, Exc.kind, ls64Calls]) fun _ => .done,
   .choose (by decide) fun _ =>
       .choose (by decide) fun _ => .choose (by decide) fun _ => .call fun _ => .done⟩

theorem lsvCheck_fx {k : Prog} (hk : FxL k) : FxL (lsvCheck k) := by
  have h : ∀ p : Bool × BitVec 2, FxL (if p.1 then lsvTrapProg p.2 else k) := fun p => by
    split
    · exact lsvTrapProg_fx _
    · exact hk
  exact ⟨.skip (.peek fun _ => (h _).w), .skip (.peek fun _ => (h _).c), .skip (.peek fun _ =>
      (h _).k)⟩


theorem statusProg_reads (Rs : BitVec 5) (st : BitVec 64) : (statusProg Rs st).Reads ldstReads := by
  unfold statusProg; split
  · exact speTail_reads
  · exact setX_reads _ _ speTail_reads

theorem stvProg_reads (Rn Rt Rs : BitVec 5) (tc : Bool) : (stvProg Rn Rt Rs tc).Reads ls64Reads :=
  lsvCheck_reads <| UserView.Prog.Reads.mono ldst_sub_ls64 <|
    .choose fun d0 => .bump <| .bump <| accLS64Prog_reads _ _ fun _ =>
      RangeTransfer.program_property (fun p => p.Reads ldstReads) 8 _ d0 _
        (fun i _ _ hk => st64Lower_reads _ i _ hk) fun _ => baseProg_reads Rn fun _ =>
          .call (fun _ _ _ => rfl) fun _ => statusProg_reads _ _

theorem statusProg_fx (Rs : BitVec 5) (st : BitVec 64) : FxL (statusProg Rs st) := by
  unfold statusProg; split
  · exact speTailL_fx
  · exact setXL_fx _ _ speTailL_fx

theorem stvProg_fx (Rn Rt Rs : BitVec 5) (tc : Bool) : FxL (stvProg Rn Rt Rs tc) := by
  have h : ∀ d0 acc, FxL (RangeTransfer.program 8 (st64Lower Rt) d0 fun data =>
      baseProg Rn fun addr =>
          .call (fun _ => .mem (.store64BRet addr data acc)) (statusProg Rs)) := fun d0 acc =>
    RangeTransfer.program_property FxL 8 _ d0 _ (fun i _ _ hk => st64Lower_fx _ _ _ hk) fun _ =>
      baseProgL_fx Rn fun _ => ⟨.call fun _ => (statusProg_fx _ _).w,
        .call (fun _ => by simp [Call.kind, Mem.Call.kind, ls64Calls]) fun _ =>
            (statusProg_fx _ _).c,
        .call fun _ => (statusProg_fx _ _).k⟩
  exact lsvCheck_fx ⟨.choose fun _ => .bump <| .bump <| (accLS64Prog_fx _ _ fun _ => h _ _).w,
    .choose fun _ => .bump <| .bump <| (accLS64Prog_fx _ _ fun _ => h _ _).c,
    .choose (by decide) fun _ => .bump <| .bump <| (accLS64Prog_fx _ _ fun _ => h _ _).k⟩

end IsaWitness.Std.LdstKit
