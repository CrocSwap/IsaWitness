/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64.Defs
import IsaWitness.ModelIface.Arch.Kit.LoadStore.LS64.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.LoadStore.Single
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.Branch.GcsPlan.Defs
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.UserView.ReadOk
public import IsaWitness.ModelIface.Arch.Kit.UserView.Liftable

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
include hMF

/-! # LOAD/STORE kit: FEAT_LS64 (LD64B, ST64B, ST64BV, ST64BV0)

* `checkLS64_eq`: `CheckLDST64BEnabled` at EL0 is its draw (2405), the state-dependent sites
`ls64Sites` of
  `IsInHost` / `EL2Enabled` / `IsHCRXEL2Enabled`, and the trap decision `ls64Trap` to `ls64El`. -/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.MemStep
open IsaWitness.Std.SimdAccess (el2At el2Sites hostAt hostSites hcrTge)
open IsaWitness.Std.Forms.Branch (hcrxAvailable)
open IsaWitness.Std.LdstKit.BigEnd (bigEndProg bigEndProg_run bigEndState_regs bigEndState bigEnd0)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.LdstKit

private theorem host_at (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    IsInHost () t = .ok (hostAt s.regs) (BtiStep.bumpsState (hostSites s.regs) t) := by
  have := SimdAccess.isInHost_run t (ht ▸ hm.el0) (ht ▸ hm.noAArch32Above) (ht ▸ hm.aa64el0)
  rwa [ht] at this

private theorem el2_at (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    EL2Enabled () t = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) t) := by
  rw [Regime.el2Enabled_run, SimdAccess.el2EnabledSites t (ht ▸ hm.noAArch32Above) (ht ▸
      hm.aa64el0), ht]

private theorem hcrx_at (s t : State) (hm : MemReady s) (ht : t.regs = s.regs) :
    IsHCRXEL2Enabled () t = .ok (hcrxAvailable s.regs && el2At s.regs)
      (BtiStep.bumpsState (if hcrxAvailable s.regs then el2Sites s.regs else []) t) := by
  have := Forms.Branch.hcrxPlan t
    ⟨ht ▸ hm.el0, ht ▸ hm.nRW, ht ▸ hm.aa64el0, ht ▸ hm.noAArch32Above, ht ▸
        hm.implementationParameters⟩
  rw [this, ht]
  split <;> rfl

theorem bs_one (k : Nat) (s : State) : bumpState k s = BtiStep.bumpsState [k] s := rfl

theorem bs_bs (L1 L2 : List Nat) (s : State) :
    BtiStep.bumpsState L2 (BtiStep.bumpsState L1 s) = BtiStep.bumpsState (L1 ++ L2) s := by
  simp only [BtiStep.bumpsState, List.foldl_append]

theorem checkLS64_eq (s : State) (hm : MemReady s) :
    CheckLDST64BEnabled () s =
      if ls64Trap s.regs then
          LDST64BTrap (ls64El s.regs) ls64Iss (BtiStep.bumpsState (ls64Sites s.regs) s)
      else .ok () (BtiStep.bumpsState (ls64Sites s.regs) s) := by
  have hH : ∀ L, IsInHost () (BtiStep.bumpsState L s) =
      .ok (hostAt s.regs) (BtiStep.bumpsState (L ++ hostSites s.regs) s) := fun L => by
    rw [host_at s _ hm (BtiStep.bumpsState_regs _ _), bs_bs]
  have hE : ∀ L, EL2Enabled () (BtiStep.bumpsState L s) =
      .ok (el2At s.regs) (BtiStep.bumpsState (L ++ el2Sites s.regs) s) := fun L => by
    rw [el2_at s _ hm (BtiStep.bumpsState_regs _ _), bs_bs]
  have hX : ∀ L, IsHCRXEL2Enabled () (BtiStep.bumpsState L s) =
      .ok (hcrxAvailable s.regs && el2At s.regs)
        (BtiStep.bumpsState (L ++ if hcrxAvailable s.regs then el2Sites s.regs else []) s) := fun
            L => by
    rw [hcrx_at s _ hm (BtiStep.bumpsState_regs _ _), bs_bs]
  have h0 : (Register.PSTATE.get s.regs).EL = EL0 := hm.el0
  unfold CheckLDST64BEnabled
  refine (Regime.bind_okS (s' := bumpState 2405 s) rfl).trans ?_
  rw [bs_one]
  simp only [ls64Trap, ls64Trap1, ls64Hcrx, ls64El, ls64Sites, enALS1, enALS2, enALSx, hcrTge]
  rcases Bool.eq_false_or_eq_true (hostAt s.regs) with hh | hh <;>
  rcases Bool.eq_false_or_eq_true (el2At s.regs) with he | he <;>
  rcases Bool.eq_false_or_eq_true (hcrxAvailable s.regs) with hx | hx <;>
  rcases Bool.eq_false_or_eq_true (_get_SCTLR_EL1_Type_EnALS (Register.SCTLR_EL1.get s.regs) == 0#1)
      with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (_get_SCTLR_EL2_Type_EnALS (Register.SCTLR_EL2.get s.regs) == 0#1)
      with h2 | h2 <;>
  rcases Bool.eq_false_or_eq_true (_get_HCRX_EL2_Type_EnALS (Register.HCRX_EL2.get s.regs) == 0#1)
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

theorem ldst64bTrap_eq (el : BitVec 2) (s : State) :
    LDST64BTrap el ls64Iss s =
      AArch64_TakeException el (ls64Rec (SimdAccess.syndrome s).1) s.regs._PC 0 (SimdAccess.syndrome
          s).2 := by
  unfold LDST64BTrap
  simp only [bind, EStateM.bind, thisInstrAddr_run, SimdAccess.exceptionSyndrome_run]
  rfl

theorem ls64TrapProg_run (el : BitVec 2) (s : State) : (ls64TrapProg el).run s = LDST64BTrap el
    ls64Iss s := by
  rw [ldst64bTrap_eq]
  unfold ls64TrapProg SimdAccess.syndrome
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
  obtain ⟨e, t, ht⟩ := (ae_take el (ls64Rec (SimdAccess.smTrapRecord rec sp pa)) s.regs._PC 0).err
      s3
  simp [ht, s1, s2, s3]

theorem createAccDescLS64_eq (memop : MemOp) (tagchecked : Bool) :
    (CreateAccDescLS64 memop tagchecked : SailM AccessDescriptor) = (do
      let D ← (Undef.model .AccessDescriptor).run (← occLabel 769)
      let _ ← readReg Register.PSTATE
      let r ← readReg Register.PSTATE
      let ss ← SecurityStateAtEL r.EL
      let mp ← GenMPAMcurEL AccessType.AccessType_GPR
      let tr ← (HaveTME () >>= fun b =>
        (if b = true then (readReg Register.TSTATE >>= fun w => pure (w.depth >b 0)) else
            pure false))
      pure (accLS64 memop tagchecked D r.EL ss mp tr)) := by
  funext s
  simp only [CreateAccDescLS64, NewAccDesc, Undef.run, ModelGen.run_ExceptionRecord,
      ModelGen.run_PASpace, ModelGen.run_AccessDescriptor, accLS64, Mem.accGPR, bind_assoc,
      pure_bind]
  rfl

theorem createAccDescLS64_run (memop : MemOp) (tagchecked : Bool) (s : State) (hm : MemReady s) :
    CreateAccDescLS64 memop tagchecked s =
      .ok (accLS640 memop tagchecked (Mem.adDraw s) s.regs) (skipState (Mem.accSites s.regs)
          (bumpState 769 s)) := by
  let s1 := bumpState 769 s
  let t1 := skipState (Mem.security0Sites s.regs) s1
  let t2 := skipState (Mem.mpamGPR0Sites s.regs) t1
  have ht1 : t1.regs = s.regs := by simp [t1, s1, skipState_regs, Regime.bump_regs]
  have ht2 : t2.regs = s.regs := by simp [t2, ht1, skipState_regs]
  rw [createAccDescLS64_eq]
  refine (Regime.bind_okS (occLabel_run 769 s)).trans ?_
  refine (Regime.bind_okS (Mem.adDraw_eq s)).trans ?_
  refine (Regime.bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans
      ?_
  refine (Regime.bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := s1) rfl).trans
      ?_
  refine (Regime.bind_okS (Mem.securityStateAtEL_run' _ hm.el0 s1 hm.noAArch32Above
      hm.securityEncoding)).trans ?_
  refine (Regime.bind_okS (Mem.genMpamCur_run s.regs t1 ht1 hm.el0 hm.noAArch32Above hm.aa64el0
    hm.securityEncoding hm.nRW)).trans ?_
  refine (Regime.bind_okS (a := Mem.tmeFlag s.regs) (s' := t2) ?_).trans ?_
  · refine (Regime.bind_okS (show HaveTME () t2 = .ok (featureAt s.regs .FEAT_TME) t2 by
      rw [HaveTME, IsaWitness.Std.feature_run, ht2])).trans ?_
    cases hT : featureAt s.regs .FEAT_TME
    · simp [Mem.tmeFlag, hT, pure, EStateM.pure]
    · simp [Mem.tmeFlag, hT, bind, EStateM.bind, PreSail.readReg_apply, pure, EStateM.pure, ht2]
  have h0 : s.regs.PSTATE.EL = EL0 := hm.el0
  simp only [Mem.accSites, skipState_append, accLS640, accLS64, Mem.accGPR0, Mem.accEL, h0]
  rfl

theorem accLS64Prog_run (memop : MemOp) (tagchecked : Bool) (k : AccessDescriptor → Prog) (s :
    State) :
    (accLS64Prog memop tagchecked k).run s =
      (k (accLS640 memop tagchecked (Mem.adDraw s) s.regs)).run (skipState (Mem.accSites s.regs)
          (bumpState 769 s)) := by
  simp only [accLS64Prog, Prog.run_choose, Undef.run, ModelGen.run_ExceptionRecord,
      ModelGen.run_PASpace, ModelGen.run_AccessDescriptor, Mem.adDraw_eq, Prog.run_skip,
      Prog.run_peek,
    skipState_regs, Regime.bump_regs]

theorem memReady_setX (n : Nat) (v : BitVec 64) (s : State) (hm : MemReady s) :
    MemReady { s with regs := { s.regs with gpr := s.regs.gpr.setIfInBounds n v } } :=
  ⟨hm.el0, hm.nRW, hm.noAArch32Above, hm.aa64el0, hm.securityEncoding, hm.implementationParameters⟩

/-- `setX_run` with the continuation needed only on `MemReady` states. -/
theorem setXR_run (Rn : BitVec 5) (hn : Rn.toNat ≠ 31) (v : BitVec 64) (k : Prog) (m : SailM Unit)
    (s : State)
    (hm : MemReady s) (hk : ∀ t, MemReady t → m t = k.run t) :
    (X_set (Rn.toNat : Int) 64 v >>= fun _ => m) s = (setX Rn v k).run s := by
  simp only [setX, Prog.run_setRegs]
  rw [Regime.bind_okS (IsaWitness.Std.Regs.x_write64_total_spec Rn.toNat v s Rn.isLt)]
  simp only [hn, ↓reduceIte]
  rw [hk _ (memReady_setX _ _ _ hm)]
  congr 2
  simp (config := { decide := true }) only [Forms.AddSubShift.writeX64, hn, ↓reduceIte]

theorem ld64Step_run (data : BitVec 512) (acctype : AccessType) (hNV2 : (acctype == .AccessType_NV2)
    = false)
    (Rt : BitVec 5) (ht : Rt.toNat + 7 < 31) (i : Nat) (hi : i < 8) (a : BitVec 64)
    (m : BitVec 64 → SailM Unit) (k : Unit → Prog) (s : State) (hm : MemReady s)
    (hk : ∀ a t, MemReady t → m a t = (k ()).run t) :
    EStateM.bind (ld64Step data acctype Rt.toNat i a) m s = (ld64Lower data Rt i () k).run s := by
  have hidx : (Rt + BitVec.ofNat 5 i).toNat = Rt.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hn : (Rt + BitVec.ofNat 5 i).toNat ≠ 31 := by omega
  have hb : EStateM.bind (ld64Step data acctype Rt.toNat i a) m =
      (BigEndian acctype >>= fun w =>
        X_set (((Rt + BitVec.ofNat 5 i).toNat : Nat) : Int) 64 (ld64Val data i w) >>= fun _ =>
          m (ld64Val data i w)) := by
    rw [hidx]
    change (ld64Step data acctype Rt.toNat i a >>= m) = _
    simp only [ld64Step, ld64Val, bind_assoc, pure_bind]
    rfl
  rw [hb]
  unfold ld64Lower
  refine bigEndProg_run acctype hNV2 _ _ s hm ?_
  exact setXR_run _ hn _ _ _ _ (memReady_regs (bigEndState_regs s) hm) (fun t ht => hk _ t ht)

theorem ld64Loop_run (data : BitVec 512) (acctype : AccessType) (hNV2 : (acctype == .AccessType_NV2)
    = false)
    (Rt : BitVec 5) (ht : Rt.toNat + 7 < 31) (v0 : BitVec 64) (m : BitVec 64 → SailM Unit) (k : Unit
        → Prog)
    (s : State) (hm : MemReady s) (hk : ∀ a t, MemReady t → m a t = (k ()).run t) :
    EStateM.bind (RangeTransfer.model 8 (ld64Step data acctype Rt.toNat) v0) m s =
      (RangeTransfer.program 8 (ld64Lower data Rt) () k).run s :=
  RangeTransfer.model_run 8 _ (fun _ => ()) _ (fun _ => MemReady)
    (fun i hi a m k s hs hm' => ld64Step_run data acctype hNV2 Rt ht i hi a m k s hs hm') v0 m k s
        hm hk

/-- A state with the same `readCfg` as a `MemReady` one is `MemReady`. -/
theorem memReady_of_readCfg {s t : State} (h : UserView.readCfg t = UserView.readCfg s) (hm :
    MemReady s) :
    MemReady t := by
  have hc := UserView.execConfig_of_readCfg h
    ⟨hm.el0, hm.nRW, hm.aa64el0, hm.noAArch32Above, hm.implementationParameters⟩
  refine ⟨hc.el0, hc.aarch64, hc.noAArch32Above, hc.aa64el0, ?_, hc.implementationParameters⟩
  simp only [UserView.readCfg, Prod.mk.injEq] at h
  obtain ⟨-, -, -, hf, -, -, -, hscr, -⟩ := h
  have hfa : ∀ f, featureAt t.regs f = featureAt s.regs f := fun f => by simp only [featureAt, hf]
  have := hm.securityEncoding
  simp only [SecurityEncodingValid, effectiveSCR_EL3_NS, rmeEL3, hfa, hscr] at this ⊢
  exact this

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
set_option isawitness.sourceFrame.projectionFacts "IsaWitness.Std.UserView.readCfg_occ" in
source_success_projection_frame memLoad64B_readCfg :
  (fun (va : BitVec 64) (acc : AccessDescriptor) => MemLoad64B va acc) using UserView.readCfg

theorem ae_ldst64bTrap (el : BitVec 2) : AlwaysErr (LDST64BTrap el ls64Iss) :=
  ⟨fun s => by rw [ldst64bTrap_eq]; exact (ae_take _ _ _ _).err _⟩

theorem ls64Check_run (m : SailM Unit) (k : Prog) (s : State) (hm : MemReady s)
    (hk : ∀ t, MemReady t → m t = k.run t) :
    (CheckLDST64BEnabled () >>= fun _ => m) s = (ls64Check k).run s := by
  have hm' : MemReady (BtiStep.bumpsState (ls64Sites s.regs) s) := memReady_regs
      (BtiStep.bumpsState_regs _ _) hm
  simp only [ls64Check, Prog.run_skip, Prog.run_peek]
  rw [show skipState (ls64Sites s.regs) s = BtiStep.bumpsState (ls64Sites s.regs) s from rfl,
    BtiStep.bumpsState_regs]
  show EStateM.bind (CheckLDST64BEnabled ()) (fun _ => m) s = _
  rw [EStateM.bind, checkLS64_eq s hm]
  cases ht : ls64Trap s.regs
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact hk _ hm'
  · simp only [↓reduceIte, ls64TrapProg_run]
    obtain ⟨e, t, he⟩ := (ae_ldst64bTrap (ls64El s.regs)).err (BtiStep.bumpsState (ls64Sites s.regs)
        s)
    rw [he]

theorem ld64_run (lst : BitVec 2) (Rn Rt : BitVec 5) (ht : Rt.toNat + 7 < 31) (tc : Bool) (s :
    State)
    (hm : MemReady s) :
    execute_aarch64_instrs_memory_atomicops_ld_acc lst .MemOp_LOAD Rn.toNat Rt.toNat tc s =
      (ld64Prog Rn Rt tc).run s := by
  unfold execute_aarch64_instrs_memory_atomicops_ld_acc ld64Prog
  refine ls64Check_run _ _ s hm fun t ht0 => ?_
  simp only [Prog.run_bump]
  refine (Regime.bind_okS (s' := bumpState 4365 t) rfl).trans ?_
  refine (Regime.bind_okS (s' := bumpState 4366 (bumpState 4365 t)) rfl).trans ?_
  have h2 : MemReady (bumpState 4366 (bumpState 4365 t)) :=
    memReady_regs (s := t) (t := bumpState 4366 (bumpState 4365 t)) rfl ht0
  rw [accLS64Prog_run]
  refine (Regime.bind_okS (createAccDescLS64_run _ _ _ h2)).trans ?_
  have h3 : MemReady (skipState (Mem.accSites (bumpState 4366 (bumpState 4365 t)).regs)
      (bumpState 769 (bumpState 4366 (bumpState 4365 t)))) :=
    memReady_regs (s := bumpState 4366 (bumpState 4365 t)) (by
        simp [skipState_regs, Regime.bump_regs]) h2
  simp only [Regime.bump_regs, skipState_regs] at h3 ⊢
  refine baseProg_run Rn _ _ _ h3 fun addr u hu => ?_
  have hu3 : MemReady u := memReady_regs hu h3
  simp only [Prog.run_call, Call.run, Mem.Call.run]
  generalize hacc : accLS640 MemOp.MemOp_LOAD tc (Mem.adDraw (bumpState 4366 (bumpState 4365 t)))
      t.regs = acc
  have hNV2 : (acc.acctype == .AccessType_NV2) = false := by
    subst hacc; rfl
  cases hr : MemLoad64B addr acc u with
  | error e u' =>
    show EStateM.bind (MemLoad64B addr acc) _ u = _
    simp only [EStateM.bind, hr]
  | ok data u' =>
    have hu' : MemReady u' := memReady_of_readCfg (memLoad64B_readCfg addr acc u data u' hr) hu3
    refine (Regime.bind_okS hr).trans ?_
    simp only [bind_pure]
    refine Eq.trans ?_ (ld64Loop_run data acc.acctype hNV2 Rt ht ?v0 _ (fun _ => speTail) u' hu'
      fun _ v _ => speTail_run v)
    show EStateM.bind _ _ u' = _
    simp only [RangeTransfer.model, RangeFold.bounds, ld64Step, map_eq_pure_bind, bind_assoc,
        pure_bind]
    rfl

theorem ldst_sub_ls64 : ∀ l ∈ ldstReads, l ∈ ls64Reads := fun _ h => List.mem_append_left _ h

private theorem ls64Agree {r r' : Regs} (h : Agree ls64Reads r r') :
    SysEq r r' ∧ r.bank_BitVec_64 .HCRX_EL2 = r'.bank_BitVec_64 .HCRX_EL2 :=
  ⟨sysEq_of_agree fun l hl => h l (ldst_sub_ls64 l hl),
    agree_b64 h _ (List.mem_append_right _ (by decide))⟩

theorem ls64Data_agree {r r' : Regs} (h : Agree ls64Reads r r') :
    ls64Sites r = ls64Sites r' ∧ (ls64Trap r, ls64El r) = (ls64Trap r', ls64El r') := by
  obtain ⟨e, hcrx⟩ := ls64Agree h
  have f := e.feat
  have scr := e.b64 .SCR_EL3 (by decide)
  have hcr := e.b64 .HCR_EL2 (by decide)
  have sc1 := e.b64 .SCTLR_EL1 (by decide)
  have sc2 := e.b64 .SCTLR_EL2 (by decide)
  constructor <;>
  simp only [ls64Sites, ls64Trap, ls64Trap1, ls64Hcrx, ls64El, enALS1, enALS2, enALSx, hcrTge,
      hostSites, hostAt,
    el2Sites, el2At, SimdAccess.hostBits, hcrxAvailable, SimdAccess.hasEL2, SimdAccess.hasEL3,
        SimdAccess.nonSecure,
    SimdAccess.secureEL2, SimdAccess.secureEL2Allowed, featureAt_congr f, Register.SCR_EL3,
        Register.HCR_EL2,
    Register.HCRX_EL2, Register.SCTLR_EL1, Register.SCTLR_EL2, Regs.ref_BitVec_64, scr, hcr, hcrx,
        sc1, sc2] <;> rfl

theorem ls64TrapProg_reads (el : BitVec 2) : (ls64TrapProg el).Reads ls64Reads :=
  .choose fun _ => .choose fun _ => .choose fun _ =>
    .call (fun s s' h => by
      have := IsaWitness.Std.agree_PC h (ldst_sub_ls64 _ (ldstReads_bti _ (by
          simp [BtiStep.btiReads])))
      simp only [this]) fun _ => .done

theorem ls64Check_reads {k : Prog} (hk : k.Reads ls64Reads) : (ls64Check k).Reads ls64Reads :=
  .skip (fun _ _ h => (ls64Data_agree h).1) <| .peek (fun _ _ h => (ls64Data_agree h).2) fun p => by
    split
    · exact ls64TrapProg_reads _
    · exact hk

theorem accLS64Prog_reads (memop : MemOp) (tc : Bool) {k : AccessDescriptor → Prog}
    (hk : ∀ D, (k D).Reads ldstReads) : (accLS64Prog memop tc k).Reads ldstReads :=
  .choose fun D => .skip (fun _ _ h => accSites_agree (sysEq_of_agree h))
    (.peek (fun _ _ h => by
      simp only [accLS640, accGPR0_agree (sysEq_of_agree h) memop false tc D]) hk)

theorem ld64Lower_reads (data : BitVec 512) (Rt : BitVec 5) (i : Nat) {k : Unit → Prog}
    (hk : ∀ v, (k v).Reads ldstReads) : (ld64Lower data Rt i () k).Reads ldstReads :=
  .bump <| .skip (fun _ _ h => by rw [regime0Sites_agree (sysEq_of_agree h)]) <|
    .peek (fun _ _ h => by unfold BigEnd.bigEnd0; rw [sctlr0_agree (sysEq_of_agree h)]) fun _ =>
        setX_reads _ _ (hk _)

theorem ld64Prog_reads (Rn Rt : BitVec 5) (tc : Bool) : (ld64Prog Rn Rt tc).Reads ls64Reads :=
  ls64Check_reads <| UserView.Prog.Reads.mono ldst_sub_ls64 <|
    .bump <| .bump <| accLS64Prog_reads _ _ fun _ => baseProg_reads Rn fun _ =>
      .call (fun _ _ _ => rfl) fun _ =>
        RangeTransfer.program_property (fun p => p.Reads ldstReads) 8 _ () _
          (fun i _ _ hk => ld64Lower_reads _ _ i hk) fun _ => speTail_reads

theorem ls64TrapProg_fx (el : BitVec 2) : FxL (ls64TrapProg el) :=
  ⟨.choose fun _ => .choose fun _ => .choose fun _ => .call fun _ => .done,
   .choose fun _ => .choose fun _ => .choose fun _ =>
     .call (fun _ => by simp [Call.kind, Exc.kind, ls64Calls]) fun _ => .done,
   .choose (by decide) fun _ =>
       .choose (by decide) fun _ => .choose (by decide) fun _ => .call fun _ => .done⟩

theorem ls64Check_fx {k : Prog} (hk : FxL k) : FxL (ls64Check k) := by
  have h : ∀ p : Bool × BitVec 2, FxL (if p.1 then ls64TrapProg p.2 else k) := fun p => by
    split
    · exact ls64TrapProg_fx _
    · exact hk
  exact ⟨.skip (.peek fun _ => (h _).w), .skip (.peek fun _ => (h _).c), .skip (.peek fun _ =>
      (h _).k)⟩

theorem accLS64Prog_fx (memop : MemOp) (tc : Bool) {k : AccessDescriptor → Prog} (hk : ∀ D, FxL (k
    D)) :
    FxL (accLS64Prog memop tc k) :=
  ⟨.choose fun _ => .skip (.peek fun _ => (hk _).w), .choose fun _ =>
      .skip (.peek fun _ => (hk _).c),
    .choose (by decide) fun _ => .skip (.peek fun _ => (hk _).k)⟩

theorem baseProgL_fx (Rn : BitVec 5) {k : BitVec 64 → Prog} (hk : ∀ v, FxL (k v)) : FxL (baseProg Rn
    k) := by
  unfold baseProg spCheckProg
  split
  · exact ⟨.bump <| .skip <| .test (.call fun _ => .peek fun _ => (hk _).w) (.peek fun _ =>
      (hk _).w),
      .bump <| .skip <| .test (.call (fun _ => by simp [Call.kind, Exc.kind, ls64Calls]) fun _ =>
        .peek fun _ => (hk _).c) (.peek fun _ => (hk _).c),
      .bump <| .skip <| .test (.call fun _ => .peek fun _ => (hk _).k) (.peek fun _ => (hk _).k)⟩
  · exact ⟨.peek fun _ => (hk _).w, .peek fun _ => (hk _).c, .peek fun _ => (hk _).k⟩

theorem setXL_fx (d : BitVec 5) (v : BitVec 64) {k : Prog} (hk : FxL k) : FxL (setX d v k) := by
  have hw : (setX d v .done).Writes ldstWrites := (setX_fx d v ⟨.done, .done, .done⟩).w
  unfold setX at hw ⊢
  cases hw with
  | setRegs hin _ => exact ⟨.setRegs hin hk.w, .setRegs hk.c, .setRegs hk.k⟩

theorem speTailL_fx : FxL speTail := ⟨speTail_fx.w, .test (.setRegs .done) .done, .test (.setRegs
    .done) .done⟩

theorem eodWL_fx (b : Bool) {k : Prog} (hk : FxL k) : FxL (EodCases.eodW b k) := by
  unfold EodCases.eodW EodCases.bteCall
  split
  · exact ⟨.test (.call fun _ => hk.w) hk.w,
      .test (.call (fun _ => by simp [Call.kind, Exc.kind, ls64Calls]) fun _ => hk.c) hk.c,
      .test (.call fun _ => hk.k) hk.k⟩
  · exact hk

theorem raiseL_fx (e : State → exception) : FxL (.raise e) := ⟨.raise, .raise, .raise⟩

theorem ld64Prog_fx (Rn Rt : BitVec 5) (tc : Bool) : FxL (ld64Prog Rn Rt tc) := by
  have hloop : ∀ data, FxL (RangeTransfer.program 8 (ld64Lower data Rt) () fun _ => speTail) := fun
      data =>
    RangeTransfer.program_property FxL 8 _ () _ (fun i _ _ hk =>
      ⟨.bump <| .skip <| .peek fun _ => (setXL_fx _ _ (hk ())).w,
       .bump <| .skip <| .peek fun _ => (setXL_fx _ _ (hk ())).c,
       .bump <| .skip <| .peek fun _ => (setXL_fx _ _ (hk ())).k⟩) fun _ => speTailL_fx
  refine ls64Check_fx ⟨.bump <| .bump <| (accLS64Prog_fx _ _ fun _ =>
      baseProgL_fx Rn fun _ => ?_).w,
    .bump <| .bump <| (accLS64Prog_fx _ _ fun _ => baseProgL_fx Rn fun _ => ?_).c,
    .bump <| .bump <| (accLS64Prog_fx _ _ fun _ => baseProgL_fx Rn fun _ => ?_).k⟩ <;>
  exact ⟨.call fun _ => (hloop _).w, .call (fun _ => by simp [Call.kind, Mem.Call.kind, ls64Calls])
      fun _ =>
    (hloop _).c, .call fun _ => (hloop _).k⟩

namespace EodEffectsL

variable {F : Type}

end EodEffectsL

end IsaWitness.Std.LdstKit
