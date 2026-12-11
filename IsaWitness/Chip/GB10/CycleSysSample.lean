/- SPDX-License-Identifier: Apache-2.0 -/
module
import all IsaWitness.Chip.GB10.VheWitness
import all IsaWitness.Chip.GB10.Discharge
import all IsaWitness.Chip.GB10.CacheTranslateNoME
import all IsaWitness.Chip.GB10.CacheInstructionNoME
import all IsaWitness.Chip.GB10.InstructionCacheMaintenancePhase
import all IsaWitness.Std.Forms.System.Immediate
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSys
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSys
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysCore
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysDc
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSysIc
import all IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
import all IsaWitness.Std.UserView.Leak.Internal.LeakKey
import all IsaWitness.Std.Arch.Translate.Internal.WpEL20Lo
import all IsaWitness.Std.Arch.Translate.Internal.L2.S1Top
import all IsaWitness.Std.Arch.Translate.Internal.L2.Loop
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFull
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopAddr
import all IsaWitness.Std.Arch.Translate.Internal.L2.Tail
import all IsaWitness.Std.Arch.Translate.Internal.L4.Block
public import Sail.AbstractRealRat
import IsaWitness.Std.UserView.Agreement.Internal.HostWalkQueries
import all IsaWitness.Chip.GB10.CycleSysSampleFacts

/-! Concrete GB10 VHE reached-safe state-pair audit sample for the EL0
`SYS` (`Sys.fullWitness`) step certificate, using `IC IVAU, X0`
(`op1=3, crn=7, crm=5, op2=1, rt=0`) on `vheWitness (-1)` with Stage-1 MMU disabled
(`SCTLR_EL2.M = 0`) so `AArch64_TranslateAddress` takes the non-faulting
`AArch64_S1DisabledOutput` path without page-table walks. -/

namespace IsaWitness.Chip.GB10

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Leak IsaWitness.Std.UserView IsaWitness.Std.Forms.System
open IsaWitness.Std.UserView.Decode IsaWitness.Std.UserView.Decode.CacheWalk
open IsaWitness.Std.Regime IsaWitness.Std.Exception IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.Translate.Loop.StageLoopBodies
open IsaWitness.Std.Mem IsaWitness.Std.SimdAccess
open IsaWitness.Chip IsaWitness.Chip.GB10 IsaWitness.Chip.GB10.CacheMaintenance

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000

-- The VMID/ASID read facts as top-level lemmas, each with its own heartbeat budget: inside icByVa_off_runs
-- both det_tac runs shared one declaration budget, which the ASID one exceeded in the fresh tree.
private theorem sNoMSee_vmid_det : DetH (VMID_read ()) (VMID_read ()) sNoMSee Eq := by unfold VMID_read; det_tac
private theorem sNoMSee_vmid_isSome : (runVal (VMID_read ()) sNoMSee).isSome = true := see_facts.2.2.2.2.2.2.2.1
/-- `ASID_read` on any state with `sNoMSee`'s registers, by hand (as `asidRun` in SysCacheQueryNoME):
`det_tac` over the whole `ASID_read` tree cost more than 90 s in the fresh tree. -/
private theorem sNoMSee_asid_runs (s : State) (hs : s.regs = sNoMSee.regs) :
    ∃ v t, ASID_read () s = .ok v t ∧ t.regs = s.regs := by
  have user : Debug.UserCtx s := userCtx_congr sNoMSee_userCtx hs
  have enabled : (el2Enabled s).1 = true := by
    rw [(EStateM.Result.ok.inj ((el2Enabled_run s).symm.trans
      (el2Query_run s user.noAArch32Above user.aa64el0))).1, hs]
    exact see_facts.2.2.2.2.2.2.2.2.1
  let t := (el2Enabled s).2
  let u := (elUsing EL2 t).2
  have ht : t.regs = s.regs := el2Enabled_regs s
  have hu : u.regs = s.regs := (elUsing_regs EL2 t).trans ht
  have query : EL2Enabled () s = .ok true t := by
    rw [el2Enabled_run, enabled]
  have mode : ELUsingAArch32 EL2 t = .ok false u :=
    elUsingAbove_run EL2 t (ht.symm ▸ user.noAArch32Above) (by decide)
  have hcr : Register.HCR_EL2.get u.regs = vheHcr := by
    rw [hu, hs]; exact see_facts.2.2.2.2.2.2.2.2.2
  have both : ((_get_HCR_EL2_Type_E2H vheHcr +++ _get_HCR_EL2_Type_TGE vheHcr) == 0b11#2) = true := rfl
  unfold ASID_read
  simp only [bind, EStateM.bind, query, mode, pure, EStateM.pure, Bool.not_false, ↓reduceIte,
    PreSail.readReg_apply, hcr, both]
  split <;> exact ⟨_, u, rfl, hu⟩

private theorem icByVa_off_runs {t : State} (hregs : t.regs = sNoMSee.regs) :
    Runs (AArch64_IC__1 0#64 .CacheOpScope_PoU) t (fun _ u => u.regs = sNoMSee.regs) := by
  rw [funext (aarch64_ic_pou_eq_prefix_tail 0#64)]
  have hvmid : ∀ c s, s.regs = sNoMSee.regs → Runs (dcVmid c) s (fun _ u => u.regs = sNoMSee.regs) := by
    intro c s hs
    unfold dcVmid
    refine Runs.bind (Runs.frameOk FrameOk.el2En fun b1 u1 g1 => ?_)
    have hu1 : u1.regs = sNoMSee.regs := g1.1.trans hs
    refine Runs.bind (Runs.mono (P := fun _ u => u.regs = sNoMSee.regs) ?_ fun b2 u2 hu2 => ?_)
    · cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact Runs.pure hu1
      · simp only [↓reduceIte]
        obtain ⟨b, u, hrun, g⟩ := currentHostFrame sNoMSee rfl u1 hu1
        exact ⟨!b, u, by simp only [Bind.bind, EStateM.bind, hrun, Pure.pure, EStateM.pure], g.1.trans hu1⟩
    · cases b2
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact Runs.pure hu2
      · simp only [↓reduceIte]
        have hel0 : u2.regs.PSTATE.EL = EL0 := by rw [hu2]; rfl
        have hdet := sNoMSee_vmid_det
        have his := sNoMSee_vmid_isSome
        have hev := EvalTo.ofDetH hdet (Option.some_get his).symm rfl
        obtain ⟨u3, hrun, g3⟩ := hev u2 hu2
        refine ⟨{ c with is_vmid_valid := true, vmid := (runVal (VMID_read ()) sNoMSee).get his }, u3, ?_, g3.1.trans hu2⟩
        simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, readReg, PreSail.readReg,
          Register.PSTATE, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get, hel0, beq_self_eq_true, ↓reduceIte, hrun]
  have hasid : ∀ c s, s.regs = sNoMSee.regs → Runs (dcAsid c) s (fun _ u => u.regs = sNoMSee.regs) := by
    intro c s hs
    unfold dcAsid
    have hel0 : s.regs.PSTATE.EL = EL0 := by rw [hs]; rfl
    obtain ⟨v, u, hrun, g⟩ := sNoMSee_asid_runs s hs
    refine ⟨{ c with is_asid_valid := true, asid := v }, u, ?_, g.trans hs⟩
    simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, readReg, PreSail.readReg,
      Register.PSTATE, get, MonadState.get, getThe, MonadStateOf.get, EStateM.get, hel0, beq_self_eq_true, ↓reduceIte, hrun]
  refine Runs.bind (Runs.mono (P := fun res u => res.2 = true ∧ u.regs = sNoMSee.regs) ?_ fun res u hres => ?_)
  · unfold icPrefix
    refine Runs.bind (Runs.frameOk (FrameOk.occ _) fun _ t0 g0 => ?_)
    refine Runs.bind (Runs.frameOk (FrameOk.undefSS _) fun _ t1 g1 => ?_)
    refine Runs.bind (Runs.frameOk (FrameOk.occ _) fun _ t1a g1a => ?_)
    refine Runs.bind (Runs.frameOk (frameOk_undefCacheRec _) fun c t2 g2 => ?_)
    have hr2 : t2.regs = sNoMSee.regs := g2.1.trans (g1a.1.trans (g1.1.trans (g0.1.trans hregs)))
    refine Runs.bind (Runs.mono (hvmid _ t2 hr2) fun c1 t3 hr3 => ?_)
    refine Runs.bind (Runs.mono (hasid _ t3 hr3) fun c2 t4 hr4 => ?_)
    refine Runs.bind ⟨true, t4, rfl, ?_⟩
    exact Runs.pure ⟨rfl, hr4⟩
  · obtain ⟨cache, needTrans⟩ := res
    obtain ⟨rfl, hru⟩ := hres
    unfold icTail
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.mono (icDesc_off _ u hru) fun acc t2 hacc => ?_)
    obtain ⟨hr2, hacctype, hel, hss, htag, ha32⟩ := hacc
    refine Runs.bind (Runs.mono (translateAddress_off_runs hel hss hacctype htag ha32 hr2)
      fun ad t3 had => ?_)
    obtain ⟨hnf, hr3⟩ := had
    simp only [hnf, Bool.false_eq_true, ↓reduceIte]
    unfold CACHE_OP
    exact ⟨(), _, rfl, hr3⟩

private theorem sNoMSee_el2Enabled (u : State) (hu : u.regs = sNoMSee.regs) :
    ∃ v, EL2Enabled () u = .ok true v ∧ v.regs = sNoMSee.regs := by
  refine ⟨(Regime.el2Enabled u).2, ?_, (Regime.el2Enabled_regs u).trans hu⟩
  rw [Regime.el2Enabled_run]
  unfold Regime.el2Enabled Regime.isSecureEL2Enabled Regime.haveEL Regime.scrGen
  simp only [hu, EL0, EL1, EL2, EL3, BitVec.reduceBEq, Bool.or_false,
    show featureAt sNoMSee.regs .FEAT_AA64EL2 = true from wrap_facts.2.2.2.2.1,
    show featureAt sNoMSee.regs .FEAT_AA64EL3 = true from wrap_facts.2.2.2.2.2.1,
    show haveAArch64 sNoMSee.regs = true from wrap_facts.2.2.2.2.2.2.1,
    show (_get_SCRType_NS (Mk_SCRType (Register.SCR_EL3.get sNoMSee.regs)) == 1#1) = true from wrap_facts.2.2.2.2.2.2.2.1,
    Bool.true_or, ↓reduceIte, Bool.not_true, Bool.false_eq_true]

private theorem icIvau_wrapper_runs (s1 : State) (hs1 : s1.regs = sNoMSee.regs) :
    Runs (IC_IVAU_SysOpsWrite_f40d5c6453a840a5 EL0 1#2 3#3 7#4 1#3 5#4 0) s1
      (fun _ u => u.regs = sNoMSee.regs) := by
  have hxr : ∀ u : State, u.regs = sNoMSee.regs → X_read 0 64 u = .ok 0#64 u := by
    intro u hu
    cases u with
    | mk r' cs' co' m' tg' cyc' out' ev' =>
      dsimp only at hu; subst hu
      unfold X_read; rfl
  have hcr_eq : (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get sNoMSee.regs) +++
      _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get sNoMSee.regs) == 3#2) = true := wrap_facts.1
  have hcr_ne : (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get sNoMSee.regs) +++
      _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get sNoMSee.regs) != 3#2) = false := wrap_facts.2.1
  have hsctlr2 : (_get_SCTLR_EL2_Type_UCI (Register.SCTLR_EL2.get sNoMSee.regs) == 0#1) = false := wrap_facts.2.2.1
  have hel0 : (s1.regs.PSTATE.EL == EL0) = true := by rw [hs1]; exact wrap_facts.2.2.2.1
  have hsctlr2_s1 : (_get_SCTLR_EL2_Type_UCI (Register.SCTLR_EL2.get s1.regs) == 0#1) = false := by
    rw [hs1]; exact hsctlr2
  unfold IC_IVAU_SysOpsWrite_f40d5c6453a840a5
  refine Runs.bind ⟨s1.regs.PSTATE, s1, rfl, ?_⟩
  refine Runs.bind ⟨Register.SCTLR_EL1.get s1.regs, s1, rfl, ?_⟩
  refine Runs.bind ⟨Register.HCR_EL2.get s1.regs, s1, rfl, ?_⟩
  refine Runs.bind ⟨Register.HCR_EL2.get s1.regs, s1, rfl, ?_⟩
  refine Runs.bind ⟨Register.HCR_EL2.get s1.regs, s1, rfl, ?_⟩
  refine Runs.bind ⟨Register.SCR_EL3.get s1.regs, s1, rfl, ?_⟩
  refine Runs.bind ⟨Register.HFGITR_EL2.get s1.regs, s1, rfl, ?_⟩
  refine Runs.bind ⟨Register.SCTLR_EL2.get s1.regs, s1, rfl, ?_⟩
  simp only [hel0, ↓reduceIte]
  obtain ⟨u1, he1, hr1⟩ := sNoMSee_el2Enabled s1 hs1
  refine Runs.bind (Runs.mono (P := fun b u => b = false ∧ u.regs = sNoMSee.regs) ?_ ?_)
  · refine Runs.bind (Runs.mono (P := fun b u => b = true ∧ u.regs = sNoMSee.regs) ?_ ?_)
    · refine Runs.bind ⟨true, u1, he1, ?_⟩
      simp only [↓reduceIte]
      refine Runs.bind ⟨Register.HCR_EL2.get u1.regs, u1, rfl, ?_⟩
      refine Runs.bind ⟨Register.HCR_EL2.get u1.regs, u1, rfl, ?_⟩
      refine ⟨_, u1, rfl, ?_, hr1⟩
      rw [hr1]; exact hcr_eq
    · rintro _ u ⟨rfl, hru⟩
      refine Runs.bind ⟨false, u, rfl, ?_⟩
      exact ⟨false, u, rfl, rfl, hru⟩
  rintro _ u1' ⟨rfl, hr1'⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨u2, he2, hr2⟩ := sNoMSee_el2Enabled u1' hr1'
  refine Runs.bind (Runs.mono (P := fun b u => b = false ∧ u.regs = sNoMSee.regs) ?_ ?_)
  · refine Runs.bind ⟨true, u2, he2, ?_⟩
    simp only [↓reduceIte]
    refine Runs.bind (Runs.mono (P := fun b u => b = false ∧ u.regs = sNoMSee.regs) ?_ ?_)
    · refine Runs.bind ⟨Register.HCR_EL2.get u2.regs, u2, rfl, ?_⟩
      refine Runs.bind ⟨Register.HCR_EL2.get u2.regs, u2, rfl, ?_⟩
      refine ⟨_, u2, rfl, ?_, hr2⟩
      rw [hr2]; exact hcr_ne
    · rintro _ u ⟨rfl, hru⟩
      exact ⟨false, u, rfl, rfl, hru⟩
  rintro _ u2' ⟨rfl, hr2'⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨u3, he3, hr3⟩ := sNoMSee_el2Enabled u2' hr2'
  refine Runs.bind (Runs.mono (P := fun b u => b = false ∧ u.regs = sNoMSee.regs) ?_ ?_)
  · refine Runs.bind ⟨true, u3, he3, ?_⟩
    simp only [↓reduceIte]
    refine Runs.bind (Runs.mono (P := fun b u => b = false ∧ u.regs = sNoMSee.regs) ?_ ?_)
    · refine Runs.bind ⟨Register.HCR_EL2.get u3.regs, u3, rfl, ?_⟩
      refine Runs.bind ⟨Register.HCR_EL2.get u3.regs, u3, rfl, ?_⟩
      refine ⟨_, u3, rfl, ?_, hr3⟩
      rw [hr3]; exact hcr_ne
    · rintro _ u ⟨rfl, hru⟩
      exact ⟨false, u, rfl, rfl, hru⟩
  rintro _ u3' ⟨rfl, hr3'⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨u4, he4, hr4⟩ := sNoMSee_el2Enabled u3' hr3'
  refine Runs.bind (Runs.mono (P := fun b u => b = false ∧ u.regs = sNoMSee.regs) ?_ ?_)
  · refine Runs.bind ⟨true, u4, he4, ?_⟩
    simp only [↓reduceIte]
    refine Runs.bind (Runs.mono (P := fun b u => b = false ∧ u.regs = sNoMSee.regs) ?_ ?_)
    · refine Runs.bind ⟨Register.HCR_EL2.get u4.regs, u4, rfl, ?_⟩
      refine Runs.bind ⟨Register.HCR_EL2.get u4.regs, u4, rfl, ?_⟩
      refine ⟨_, u4, rfl, ?_, hr4⟩
      rw [hr4]; exact hcr_ne
    · rintro _ u ⟨rfl, hru⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind ⟨false, u, rfl, ?_⟩
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Runs.bind ⟨false, u, rfl, ?_⟩
      exact ⟨false, u, rfl, rfl, hru⟩
  rintro _ u4' ⟨rfl, hr4'⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  obtain ⟨u5, he5, hr5⟩ := sNoMSee_el2Enabled u4' hr4'
  refine Runs.bind (Runs.mono (P := fun b u => b = false ∧ u.regs = sNoMSee.regs) ?_ ?_)
  · refine Runs.bind ⟨true, u5, he5, ?_⟩
    simp only [↓reduceIte]
    refine Runs.bind (Runs.mono (P := fun b u => b = true ∧ u.regs = sNoMSee.regs) ?_ ?_)
    · refine Runs.bind ⟨Register.HCR_EL2.get u5.regs, u5, rfl, ?_⟩
      refine Runs.bind ⟨Register.HCR_EL2.get u5.regs, u5, rfl, ?_⟩
      refine ⟨_, u5, rfl, ?_, hr5⟩
      rw [hr5]; exact hcr_eq
    · rintro _ u ⟨rfl, hru⟩
      refine ⟨_, u, rfl, ?_, hru⟩
      exact hsctlr2_s1
  rintro _ u5' ⟨rfl, hr5'⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind ⟨0#64, u5', hxr u5' hr5', ?_⟩
  exact icByVa_off_runs hr5'

private theorem bind_readPstate {α : Type} (f : ProcState → SailM α) (s : State) :
    (readReg Register.PSTATE >>= f) s = f s.regs.PSTATE s := rfl

private theorem sys_execute_ic_ivau (s : State) (hel : s.regs.PSTATE.EL = EL0) :
    Sys.execute sysIcIvauFields s =
      IC_IVAU_SysOpsWrite_f40d5c6453a840a5 EL0 1#2 3#3 7#4 1#3 5#4 0 s := by
  have hauto : AArch64_AutoGen_SysOpsWrite EL0 1#2 3#3 7#4 1#3 5#4 (0 : Int) =
      IC_IVAU_SysOpsWrite_f40d5c6453a840a5 EL0 1#2 3#3 7#4 1#3 5#4 0 := rfl
  rw [← congrFun hauto s]
  unfold Sys.execute execute_aarch64_instrs_system_sysops AArch64_SysInstr sysIcIvauFields
  dsimp only
  rw [ite_eq_right (by decide)]
  rw [bind_readPstate]
  have h1 : (integer_subrange (↑(1 : Nat) : Int) 1 0 : BitVec 2) = 1#2 := rfl
  have h2 : (integer_subrange ((3#3).toNat : Int) 2 0 : BitVec 3) = 3#3 := rfl
  have h3 : (integer_subrange ((7#4).toNat : Int) 3 0 : BitVec 4) = 7#4 := rfl
  have h4 : (integer_subrange ((1#3).toNat : Int) 2 0 : BitVec 3) = 1#3 := rfl
  have h5 : (integer_subrange ((5#4).toNat : Int) 3 0 : BitVec 4) = 5#4 := rfl
  have h6 : ((0#5).toNat : Int) = 0 := rfl
  rw [hel, h1, h2, h3, h4, h5, h6]

private theorem icIvau_run_of {s : State}
    (hregs : s.regs = sNoMSee.regs) :
    ∃ t, (do Sys.access sysIcIvauFields; Sys.execute sysIcIvauFields) s = .ok () t ∧
      t.regs._PC = (vheWitness (-1)).regs._PC := by
  cases s with
  | mk r cs co m tg cyc out ev =>
    dsimp only at hregs
    subst hregs
    let s1 : State := ⟨sNoMSee.regs, cs, co, m, tg, cyc, out, ev⟩
    have hacc : Sys.access sysIcIvauFields s1 = .ok () s1 := by
      unfold Sys.access AArch64_CheckSystemAccess
      simp only [sysIcIvauFields]
      rfl
    have hexec : ∃ t, Sys.execute sysIcIvauFields s1 = .ok () t ∧
        t.regs._PC = (vheWitness (-1)).regs._PC := by
      rw [sys_execute_ic_ivau s1 rfl]
      obtain ⟨_, t, hrun, hr⟩ := icIvau_wrapper_runs s1 rfl
      exact ⟨t, hrun, by rw [hr]; rfl⟩
    have hseq : ∀ {α β : Type} {a : SailM α} {b : SailM β} {u : State} {v : α},
        a s1 = .ok v u → (do let _ ← a; b) s1 = b u := fun ha => by
      simp only [Bind.bind, EStateM.bind, ha]
    rw [hseq hacc]
    exact hexec

private theorem icIvau_run (value : BitVec 8) :
    ∃ t, (sysCase.prog Rat sysIcIvauFields).run (sysEntryState value) = .ok () t ∧
      t.regs._PC = (vheWitness (-1)).regs._PC := by
  have hprog : sysCase.prog Rat sysIcIvauFields =
      BtiStep.decodePrefix Sys.form.seeIndex [] (Sys.fullBody true sysIcIvauFields) := by
    unfold sysCase Sys.fullWitness Sys.fullSpec EodCases.spec EodCases.cases
    rfl
  rw [hprog]
  have hbti : btiFault { sysEntryState value with
      regs := Register.SEE.set Sys.form.seeIndex (sysEntryState value).regs } = false := by
    unfold btiFault; rfl
  rw [BtiStep.decodePrefix, BtiStep.bumps, List.foldr, Prog.run_setRegs, Sys.fullBody,
    EodCases.eodW, ite_eq_left rfl, Prog.run_test, hbti, ite_eq_right (by decide), Sys.fullExec_run]
  exact icIvau_run_of rfl

/-- Concrete GB10 VHE reached-safe state-pair witness for `SYS` (`Sys.fullWitness`),
using `IC IVAU, X0`. -/
public theorem sys_pair_sample :
    ∃ c ∈ Sys.fullWitness.spec.cases, ∃ (x : Sys.Fields) (s t a b : IsaWitness.Std.State),
      UserReady Sys.form s ∧ UserReady Sys.form t ∧ c.ctx.Holds s.regs ∧ c.ctx.Holds t.regs ∧
      SysEl0Entry x s t ∧
      s.mem.get? 0x80000400 ≠ t.mem.get? 0x80000400 ∧
      ProgSafeOn (· = s) (c.prog Rat x) ∧ ProgSafeOn (· = t) (c.prog Rat x) ∧
      LowEq (· = 0x80000400) s t ∧
      (c.prog Rat x).run s = .ok () a ∧ (c.prog Rat x).run t = .ok () b ∧
      a.regs._PC = b.regs._PC := by
  obtain ⟨a, ha, hpca⟩ := icIvau_run 0#8
  obtain ⟨b, hb, hpcb⟩ := icIvau_run 1#8
  exact ⟨sysCase, List.getElem_mem (n := 1) _, sysIcIvauFields,
    sysEntryState 0#8, sysEntryState 1#8, a, b,
    sysReady _, sysReady _, sysBtiOnCtx rfl _, sysBtiOnCtx rfl _,
    sysIcIvau_entry, sysMemNeq,
    ProgSafeOn.of_ok sysUndefSafe ha, ProgSafeOn.of_ok sysUndefSafe hb,
    sysLow, ha, hb, hpca.trans hpcb.symm⟩


end IsaWitness.Chip.GB10
