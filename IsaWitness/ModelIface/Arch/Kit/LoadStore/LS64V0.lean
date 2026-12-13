/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64V0.Defs
import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64V0.Defs
public import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64V

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # LOAD/STORE kit: ST64BV0

`CheckST64BV0Enabled` at EL0: its draw (2407); the EL3 priority test (`EL3SDDUndefPriority` is
`false`, so it
never raises); the `EnAS0` copy of the `SCTLR` / `HCRX_EL2` decision (`lsoTrapB`, `lsoElB`); then,
if that does
not trap, the EL3 leg (`SCR_EL3.EnAS0`) to EL3, where `EL3SDDUndef` may make it UNDEFINED
(`checkLSO_eq`). -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.MemStep
open IsaWitness.Std.SimdAccess (el2At el2Sites hostAt hostSites hcrTge el3TrapUndefined)
open IsaWitness.Std.Forms.AddSubShift (rd64)
open IsaWitness.Std.Forms.Branch (hcrxAvailable)
open IsaWitness.Std.LdstKit.BigEnd (bigEndProg bigEndProg_run bigEndState_regs bigEndState bigEnd0)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

private theorem host_at0 (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    IsInHost () t = .ok (hostAt s.regs) (BtiStep.bumpsState (hostSites s.regs) t) := by
  have := SimdAccess.isInHost_run t (ht ▸ hm.el0) (ht ▸ hm.noAArch32Above) (ht ▸ hm.aa64el0)
  rwa [ht] at this

private theorem el2_at0 (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    EL2Enabled () t = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) t) := by
  rw [Regime.el2Enabled_run, SimdAccess.el2EnabledSites t (ht ▸ hm.noAArch32Above) (ht ▸
      hm.aa64el0), ht]

private theorem hcrx_at0 (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    IsHCRXEL2Enabled () t = .ok (hcrxAvailable s.regs && el2At s.regs)
      (BtiStep.bumpsState (if hcrxAvailable s.regs then el2Sites s.regs else []) t) := by
  have := Forms.Branch.hcrxPlan t
    ⟨ht ▸ hm.el0, ht ▸ hm.nRW, ht ▸ hm.aa64el0, ht ▸ hm.noAArch32Above, ht ▸
        hm.implementationParameters⟩
  rw [this, ht]
  split <;> rfl

set_option maxHeartbeats 8000000 in
theorem checkLSO_eq (s : State) (hm : MemReady s) :
    CheckST64BV0Enabled () s =
      if lsoTrap s.regs then
        (if lsoUndef s.regs then
            (sailThrow (.Error_Undefined ()) : SailM Unit) (BtiStep.bumpsState (lsoSites s.regs) s)
         else LDST64BTrap (lsoEl s.regs) lsoIss (BtiStep.bumpsState (lsoSites s.regs) s))
      else .ok () (BtiStep.bumpsState (lsoSites s.regs) s) := by
  have hH : ∀ L, IsInHost () (BtiStep.bumpsState L s) =
      .ok (hostAt s.regs) (BtiStep.bumpsState (L ++ hostSites s.regs) s) := fun L => by
    rw [host_at0 s _ hm (BtiStep.bumpsState_regs _ _), bs_bs]
  have hE : ∀ L, EL2Enabled () (BtiStep.bumpsState L s) =
      .ok (el2At s.regs) (BtiStep.bumpsState (L ++ el2Sites s.regs) s) := fun L => by
    rw [el2_at0 s _ hm (BtiStep.bumpsState_regs _ _), bs_bs]
  have hX : ∀ L, IsHCRXEL2Enabled () (BtiStep.bumpsState L s) =
      .ok (hcrxAvailable s.regs && el2At s.regs)
        (BtiStep.bumpsState (L ++ if hcrxAvailable s.regs then el2Sites s.regs else []) s) := fun
            L => by
    rw [hcrx_at0 s _ hm (BtiStep.bumpsState_regs _ _), bs_bs]
  have h3 : ∀ L, HaveEL EL3 (BtiStep.bumpsState L s) =
      .ok (Regime.haveEL s.regs EL3) (BtiStep.bumpsState L s) := fun L => by
    rw [Regime.haveEL_run, BtiStep.bumpsState_regs]
  have hP : ∀ L, EL3SDDUndefPriority () (BtiStep.bumpsState L s) = .ok false (BtiStep.bumpsState L
      s) :=
    fun L => SimdAccess.el3Priority_run _
  have hU : ∀ L, EL3SDDUndef () (BtiStep.bumpsState L s) =
      .ok (el3TrapUndefined s.regs) (BtiStep.bumpsState L s) := fun L => by
    rw [SimdAccess.el3TrapUndefined_run, BtiStep.bumpsState_regs]
  have h0 : (Register.PSTATE.get s.regs).EL = EL0 := hm.el0
  have hne : (EL0 != EL3) = true := by decide
  have e01 : (EL0 == EL1) = false := by decide
  have e03 : (EL0 == EL3) = false := by decide
  have e13 : (EL1 == EL3) = false := by decide
  have e23 : (EL2 == EL3) = false := by decide
  unfold CheckST64BV0Enabled
  refine (Regime.bind_okS (s' := bumpState 2407 s) rfl).trans ?_
  rw [bs_one]
  simp only [lsoTrap, lsoUndef, lsoEl, lsoTrapB, lsoTrap1, lsoHcrx, lsoElB, lsoSites, scrAS0,
      enAS01, enAS02,
    enAS0x, hcrTge]
  rcases Bool.eq_false_or_eq_true (hostAt s.regs) with hh | hh <;>
  rcases Bool.eq_false_or_eq_true (el2At s.regs) with he | he <;>
  rcases Bool.eq_false_or_eq_true (hcrxAvailable s.regs) with hx | hx <;>
  rcases Bool.eq_false_or_eq_true (Regime.haveEL s.regs EL3) with h3e | h3e <;>
  rcases Bool.eq_false_or_eq_true (_get_SCTLR_EL1_Type_EnAS0 (Register.SCTLR_EL1.get s.regs) == 0#1)
      with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (_get_SCTLR_EL2_Type_EnAS0 (Register.SCTLR_EL2.get s.regs) == 0#1)
      with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (_get_HCRX_EL2_Type_EnAS0 (Register.HCRX_EL2.get s.regs) == 0#1)
      with hc | hc <;>
  rcases Bool.eq_false_or_eq_true (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) with
      ht | ht <;>
  rcases Bool.eq_false_or_eq_true (_get_SCR_EL3_Type_EnAS0 (Register.SCR_EL3.get s.regs) == 0#1)
      with hs | hs <;>
  simp only [bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply, BtiStep.bumpsState_regs,
      h0,
    beq_self_eq_true, hne, e01, e03, e13, e23, ↓reduceIte, hH, hE, hX, h3, hP, hU, hh, he, hx, h3e,
        h1, h2, hc, ht, hs, Bool.not_true,
    Bool.not_false, Bool.true_and, Bool.false_and, Bool.and_true, Bool.and_false, Bool.or_true,
        Bool.or_false,
    Bool.true_or, Bool.false_or, Bool.false_eq_true, List.append_assoc, List.cons_append,
        List.nil_append,
    List.append_nil, ite_self] <;>
  first | rfl | (split <;> rfl)

theorem ldst64bTrapO_eq (el : BitVec 2) (s : State) :
    LDST64BTrap el lsoIss s =
      AArch64_TakeException el (lsoRec (SimdAccess.syndrome s).1) s.regs._PC 0 (SimdAccess.syndrome
          s).2 := by
  unfold LDST64BTrap
  simp only [bind, EStateM.bind, thisInstrAddr_run, SimdAccess.exceptionSyndrome_run]
  rfl

theorem lsoTrapProg_run (el : BitVec 2) (s : State) : (lsoTrapProg el).run s = LDST64BTrap el lsoIss
    s := by
  rw [ldst64bTrapO_eq]
  unfold lsoTrapProg SimdAccess.syndrome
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
  obtain ⟨e, t, ht⟩ := (ae_take el (lsoRec (SimdAccess.smTrapRecord rec sp pa)) s.regs._PC 0).err s3
  simp [ht, s1, s2, s3]


theorem ae_ldst64bTrapO (el : BitVec 2) : AlwaysErr (LDST64BTrap el lsoIss) :=
  ⟨fun s => by rw [ldst64bTrapO_eq]; exact (ae_take _ _ _ _).err _⟩

theorem lsoCheck_run (m : SailM Unit) (k : Prog) (s : State) (hm : MemReady s)
    (hk : ∀ t, MemReady t → m t = k.run t) :
    (CheckST64BV0Enabled () >>= fun _ => m) s = (lsoCheck k).run s := by
  have hm' : MemReady (BtiStep.bumpsState (lsoSites s.regs) s) := memReady_regs
      (BtiStep.bumpsState_regs _ _) hm
  simp only [lsoCheck, Prog.run_skip, Prog.run_peek]
  rw [show skipState (lsoSites s.regs) s = BtiStep.bumpsState (lsoSites s.regs) s from rfl,
    BtiStep.bumpsState_regs]
  show EStateM.bind (CheckST64BV0Enabled ()) (fun _ => m) s = _
  rw [EStateM.bind, checkLSO_eq s hm]
  cases ht : lsoTrap s.regs
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hk _ hm'
  · cases hu : lsoUndef s.regs
    · simp only [↓reduceIte, Bool.false_eq_true, lsoTrapProg_run]
      obtain ⟨e, t, he⟩ := (ae_ldst64bTrapO (lsoEl s.regs)).err (BtiStep.bumpsState (lsoSites
          s.regs) s)
      rw [he]
    · simp only [↓reduceIte, Prog.run_raise]
      rfl

theorem modelFrom_run {α β : Type} (first count : Nat) (step : Int → α → SailM α)
    (project : α → β) (lower : Nat → β → (β → Prog) → Prog) (I : α → State → Prop)
    (step_run : ∀ (i : Nat), first ≤ i → i < first + count → ∀ (a : α) (m : α → SailM Unit) (k : β →
        Prog)
      (s : State), I a s → (∀ a t, I a t → m a t = (k (project a)).run t) →
      EStateM.bind (step i a) m s = (lower i (project a) k).run s)
    (accum : α) (m : α → SailM Unit) (k : β → Prog) (s : State) (hs : I accum s)
    (ends : ∀ a t, I a t → m a t = (k (project a)).run t) :
    EStateM.bind (modelFrom first count step accum) m s =
      (RangeTransfer.programFrom first count lower (project accum) k).run s := by
  have aux (remaining start : Nat) (h : start + remaining = first + count) (hf : first ≤ start) (a :
      α)
      (t : State) (ht : I a t)
      (modular : (↑start - (RangeFold.boundsFrom first count).start) % (RangeFold.boundsFrom first
          count).step = 0) :
      EStateM.bind (IntRange.forIn'.loop (RangeFold.boundsFrom first count)
        (fun i _ x => ForInStep.yield <$> step i x) a start modular) m t =
        (RangeTransfer.programFrom start remaining lower (project a) k).run t := by
    induction remaining generalizing start a t with
    | zero =>
      have outside : ¬ (start : Int) ∈ RangeFold.boundsFrom first count := by
        rw [RangeFold.mem_boundsFrom]; omega
      rw [IntRange.forIn'.loop.eq_1, dite_eq_right outside]
      exact ends a t ht
    | succ n ih =>
      have member : (start : Int) ∈ RangeFold.boundsFrom first count :=
        RangeFold.mem_boundsFrom.mpr ⟨by omega, by omega⟩
      rw [IntRange.forIn'.loop.eq_1, dite_eq_left member]
      have modNext : (↑(start + 1 : Nat) - (RangeFold.boundsFrom first count).start) %
          (RangeFold.boundsFrom first count).step = 0 := by simp [RangeFold.boundsFrom]
      let rest := fun v => IntRange.forIn'.loop (RangeFold.boundsFrom first count)
        (fun i _ x => ForInStep.yield <$> step i x) v (start + 1 : Nat) modNext
      have same : EStateM.bind
          (EStateM.bind (ForInStep.yield <$> step start a) (fun v =>
            match v with
            | .done v => pure v
            | .yield v => rest v)) m t =
          EStateM.bind (step start a) (fun v => EStateM.bind (rest v) m) t := by
        cases he : step start a t <;>
          simp [Functor.map, EStateM.map, EStateM.bind, he]
      change EStateM.bind
        (EStateM.bind (ForInStep.yield <$> step start a) (fun v =>
          match v with
          | .done v => pure v
          | .yield v => rest v)) m t = _
      rw [same]
      exact step_run start hf (by omega) a _ _ t ht fun v u hu =>
        ih (start + 1) (by omega) (by omega) v u hu modNext
  exact aux count first rfl (Nat.le_refl _) accum s hs (by simp [RangeFold.boundsFrom])

theorem st64LoopFrom_run (acctype : AccessType) (hNV2 : (acctype == .AccessType_NV2) = false)
    (Rt : BitVec 5) (ht : Rt.toNat + 7 < 31) (a0 : BitVec 512 × BitVec 64)
    (m : BitVec 512 × BitVec 64 → SailM Unit) (k : BitVec 512 → Prog) (s : State) (hm : MemReady s)
    (hk : ∀ a t, MemReady t → m a t = (k a.1).run t) :
    EStateM.bind (modelFrom 1 7 (st64Step acctype Rt.toNat) a0) m s =
      (RangeTransfer.programFrom 1 7 (st64Lower Rt) a0.1 k).run s :=
  modelFrom_run 1 7 _ Prod.fst _ (fun _ => MemReady)
    (fun i _ hi a m k s hs hm' => st64Step_run acctype hNV2 Rt ht i (by omega) a m k s hs hm') a0 m
        k s hm hk

theorem stvo_run (lst : BitVec 2) (Rn Rt Rs : BitVec 5) (ht : Rt.toNat + 7 < 31) (tc : Bool) (s :
    State)
    (hm : MemReady s) :
    execute_aarch64_instrs_memory_atomicops_st_acc_st64bv0 Rs lst .MemOp_STORE Rn.toNat Rs.toNat
        Rt.toNat tc s =
      (stvoProg Rn Rt Rs tc).run s := by
  unfold execute_aarch64_instrs_memory_atomicops_st_acc_st64bv0 stvoProg
  refine lsoCheck_run _ _ s hm fun t ht0 => ?_
  refine bitsDraw_run 4991 512 _ _ t fun d0 => ?_
  simp only [Prog.run_bump]
  refine (Regime.bind_okS (s' := bumpState 4992 (bumpState 4991 t)) rfl).trans ?_
  refine bitsDraw_run 4993 64 _ _ _ fun v0 => ?_
  have h2 : MemReady (bumpState 4993 (bumpState 4992 (bumpState 4991 t))) :=
    memReady_regs (s := t) (t := bumpState 4993 (bumpState 4992 (bumpState 4991 t))) rfl ht0
  rw [accLS64Prog_run]
  refine (Regime.bind_okS (createAccDescLS64_run _ _ _ h2)).trans ?_
  have h3 : MemReady (skipState (Mem.accSites (bumpState 4993 (bumpState 4992 (bumpState 4991
      t))).regs)
      (bumpState 769 (bumpState 4993 (bumpState 4992 (bumpState 4991 t))))) :=
    memReady_regs (s := bumpState 4993 (bumpState 4992 (bumpState 4991 t)))
      (by simp [skipState_regs, Regime.bump_regs]) h2
  generalize hacc : accLS640 MemOp.MemOp_STORE tc
    (Mem.adDraw (bumpState 4993 (bumpState 4992 (bumpState 4991 t))))
    (bumpState 4993 (bumpState 4992 (bumpState 4991 t))).regs = acc
  have hNV2 : (acc.acctype == .AccessType_NV2) = false := by
    subst hacc; rfl
  generalize skipState _ _ = u at h3 ⊢
  simp only [Prog.run_peek]
  refine (Regime.bind_okS (IsaWitness.Std.Regs.x_read64_total_spec _ u (by omega))).trans ?_
  refine (Regime.bind_okS (x := readReg Register.ACCDATA_EL1) (a := Register.ACCDATA_EL1.get u.regs)
    (s' := u) rfl).trans ?_
  refine bigEndProg_run acc.acctype hNV2 _ _ u h3 ?_
  have hb : MemReady (bigEndState u) := memReady_regs (bigEndState_regs u) h3
  generalize bigEndState u = w at hb ⊢
  refine Eq.trans ?lhs (st64LoopFrom_run acc.acctype hNV2 Rt ht
    (lane0 d0 v0 (Register.ACCDATA_EL1.get u.regs) (Forms.AddSubShift.rd64 Rt u.regs) (bigEnd0
        u.regs),
     st64Val (lane0Val v0 (Register.ACCDATA_EL1.get u.regs) (Forms.AddSubShift.rd64 Rt u.regs))
         (bigEnd0 u.regs))
    ?m _ w hb ?fin)
  case lhs =>
    show EStateM.bind _ _ w = _
    simp only [modelFrom, RangeFold.boundsFrom, st64Step, lane0, lane0Val, st64Val,
        map_eq_pure_bind, bind_assoc,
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

theorem lso_sub : ∀ l ∈ ldstReads, l ∈ lsoReads := fun l hl =>
    List.mem_append_left _ (ldst_sub_ls64 l hl)

theorem programFrom_property {α : Type} (P : Prog → Prop) (start count : Nat)
    (step : Nat → α → (α → Prog) → Prog) (accum : α) (next : α → Prog)
    (each : ∀ i a k, (∀ v, P (k v)) → P (step i a k)) (finish : ∀ a, P (next a)) :
    P (RangeTransfer.programFrom start count step accum next) := by
  induction count generalizing start accum with
  | zero => exact finish accum
  | succ n ih => exact each start accum _ fun v => ih (start + 1) v

private theorem lsoAgree {r r' : Regs} (h : Agree lsoReads r r') :
    SysEq r r' ∧ r.bank_BitVec_64 .HCRX_EL2 = r'.bank_BitVec_64 .HCRX_EL2 ∧
      r.bank_BitVec_32 ._EDSCR = r'.bank_BitVec_32 ._EDSCR ∧
      r.bank_BitVec_64 .MDCCSR_EL0 = r'.bank_BitVec_64 .MDCCSR_EL0 :=
  ⟨sysEq_of_agree fun l hl => h l (lso_sub l hl),
    agree_b64 h _ (by simp [lsoReads, ls64Reads]),
    agree_b32 h _ (by simp [lsoReads]),
    agree_b64 h _ (by simp [lsoReads])⟩

theorem lsoData_agree {r r' : Regs} (h : Agree lsoReads r r') :
    lsoSites r = lsoSites r' ∧ (lsoTrap r, lsoUndef r, lsoEl r) = (lsoTrap r', lsoUndef r', lsoEl
        r') := by
  obtain ⟨e, hcrx, ed, md⟩ := lsoAgree h
  have f := e.feat
  have scr := e.b64 .SCR_EL3 (by decide)
  have hcr := e.b64 .HCR_EL2 (by decide)
  have sc1 := e.b64 .SCTLR_EL1 (by decide)
  have sc2 := e.b64 .SCTLR_EL2 (by decide)
  constructor <;>
  simp only [lsoSites, lsoTrap, lsoUndef, lsoEl, lsoTrapB, lsoTrap1, lsoHcrx, lsoElB, scrAS0,
      enAS01, enAS02, enAS0x,
    hcrTge, hostSites, hostAt, el2Sites, el2At, SimdAccess.hostBits, hcrxAvailable,
        SimdAccess.hasEL2,
    SimdAccess.hasEL3, SimdAccess.nonSecure, SimdAccess.secureEL2, SimdAccess.secureEL2Allowed,
        Regime.haveEL,
    el3TrapUndefined, haltedAt, featureAt_congr f, Register.SCR_EL3, Register.HCR_EL2,
        Register.HCRX_EL2,
    Register.SCTLR_EL1, Register.SCTLR_EL2, Register._EDSCR, Register.MDCCSR_EL0,
        Regs.ref_BitVec_64,
    Regs.ref_BitVec_32, scr, hcr, hcrx, sc1, sc2, ed, md] <;> rfl

theorem lsoTrapProg_reads (el : BitVec 2) : (lsoTrapProg el).Reads lsoReads :=
  .choose fun _ => .choose fun _ => .choose fun _ =>
    .call (fun s s' h => by
      have := IsaWitness.Std.agree_PC h (lso_sub _ (ldstReads_bti _ (by simp [BtiStep.btiReads])))
      simp only [this]) fun _ => .done

theorem lsoCheck_reads {k : Prog} (hk : k.Reads lsoReads) : (lsoCheck k).Reads lsoReads :=
  .skip (fun _ _ h => (lsoData_agree h).1) <| .peek (fun _ _ h => (lsoData_agree h).2) fun p => by
    split
    · split
      · exact .raise fun _ _ _ => rfl
      · exact lsoTrapProg_reads _
    · exact hk

/-- Everything after `ACCDATA_EL1` reads only `ldstReads`. -/
theorem stvoTail_reads (Rn Rt Rs : BitVec 5) (acc : AccessDescriptor) (d0 : BitVec 512) (v0 xt ad :
    BitVec 64) :
    (bigEndProg fun be =>
        RangeTransfer.programFrom 1 7 (st64Lower Rt) (lane0 d0 v0 ad xt be) fun data =>
      baseProg Rn fun addr =>
          .call (fun _ => .mem (.store64BRet addr data acc)) (statusProg Rs)).Reads ldstReads :=
  .bump <| .skip (fun _ _ h => by rw [regime0Sites_agree (sysEq_of_agree h)]) <|
    .peek (fun _ _ h => by unfold BigEnd.bigEnd0; rw [sctlr0_agree (sysEq_of_agree h)]) fun _ =>
      programFrom_property (fun p => p.Reads ldstReads) 1 7 _ _ _ (fun i _ _ hk =>
          st64Lower_reads _ i _ hk)
        fun _ => baseProg_reads Rn fun _ => .call (fun _ _ _ => rfl) fun _ => statusProg_reads _ _

theorem stvoProg_reads (Rn Rt Rs : BitVec 5) (tc : Bool) : (stvoProg Rn Rt Rs tc).Reads lsoReads :=
  lsoCheck_reads <| .choose fun _ => .bump <| .choose fun _ =>
    .choose fun D =>
        .skip (fun _ _ h => accSites_agree (sysEq_of_agree fun l hl => h l (lso_sub l hl)))
      (.peek (fun _ _ h => by
        simp only [accLS640, accGPR0_agree (sysEq_of_agree fun l hl => h l (lso_sub l hl))
            .MemOp_STORE false tc D])
        fun _ => .peek (fun _ _ h => IsaWitness.Std.Forms.AddSubShift.rd64_agree _
          (toReadsList fun l hl => h l (lso_sub l hl))) fun _ =>
          .peek (fun _ _ h => by
            simp only [Register.ACCDATA_EL1, Regs.ref_BitVec_64]
            exact agree_b64 h _ (by simp [lsoReads])) fun _ =>
            UserView.Prog.Reads.mono lso_sub (stvoTail_reads _ _ _ _ _ _ _ _))

theorem lsoTrapProg_fx (el : BitVec 2) : FxL (lsoTrapProg el) :=
  ⟨.choose fun _ => .choose fun _ => .choose fun _ => .call fun _ => .done,
   .choose fun _ => .choose fun _ => .choose fun _ =>
     .call (fun _ => by simp [Call.kind, Exc.kind, ls64Calls]) fun _ => .done,
   .choose (by decide) fun _ =>
       .choose (by decide) fun _ => .choose (by decide) fun _ => .call fun _ => .done⟩

theorem lsoCheck_fx {k : Prog} (hk : FxL k) : FxL (lsoCheck k) := by
  have h : ∀ p : Bool × Bool × BitVec 2, FxL (if p.1 then
      (if p.2.1 then .raise (fun _ => .Error_Undefined ()) else lsoTrapProg p.2.2) else
          k) := fun p => by
    split
    · split
      · exact raiseL_fx _
      · exact lsoTrapProg_fx _
    · exact hk
  exact ⟨.skip (.peek fun _ => (h _).w), .skip (.peek fun _ => (h _).c), .skip (.peek fun _ =>
      (h _).k)⟩

theorem stvoProg_fx (Rn Rt Rs : BitVec 5) (tc : Bool) : FxL (stvoProg Rn Rt Rs tc) := by
  have loop : ∀ (acc : AccessDescriptor) (d : BitVec 512), FxL (RangeTransfer.programFrom 1 7
      (st64Lower Rt) d
      fun data => baseProg Rn fun addr =>
                    .call (fun _ => .mem (.store64BRet addr data acc)) (statusProg Rs)) :=
    fun acc d => programFrom_property FxL 1 7 _ d _ (fun i _ _ hk => st64Lower_fx _ _ _ hk) fun _ =>
      baseProgL_fx Rn fun _ => ⟨.call fun _ => (statusProg_fx _ _).w,
        .call (fun _ => by simp [Call.kind, Mem.Call.kind, ls64Calls]) fun _ =>
            (statusProg_fx _ _).c,
        .call fun _ => (statusProg_fx _ _).k⟩
  have tail : ∀ (acc : AccessDescriptor) (d0 : BitVec 512) (v0 : BitVec 64), FxL
      (.peek (Forms.AddSubShift.rd64 Rt) fun xt =>
          .peek (fun r => Register.ACCDATA_EL1.get r) fun ad =>
        bigEndProg fun be =>
            RangeTransfer.programFrom 1 7 (st64Lower Rt) (lane0 d0 v0 ad xt be) fun data =>
          baseProg Rn fun addr =>
              .call (fun _ => .mem (.store64BRet addr data acc)) (statusProg Rs)) :=
    fun acc d0 v0 =>
      ⟨.peek fun _ => .peek fun _ => .bump <| .skip <| .peek fun _ => (loop _ _).w,
       .peek fun _ => .peek fun _ => .bump <| .skip <| .peek fun _ => (loop _ _).c,
       .peek fun _ => .peek fun _ => .bump <| .skip <| .peek fun _ => (loop _ _).k⟩
  exact lsoCheck_fx ⟨.choose fun _ =>
      .bump <| .choose fun _ => (accLS64Prog_fx _ _ fun _ => tail _ _ _).w,
    .choose fun _ => .bump <| .choose fun _ => (accLS64Prog_fx _ _ fun _ => tail _ _ _).c,
    .choose (by decide) fun _ =>
        .bump <| .choose (by decide) fun _ => (accLS64Prog_fx _ _ fun _ => tail _ _ _).k⟩

end IsaWitness.Std.LdstKit
