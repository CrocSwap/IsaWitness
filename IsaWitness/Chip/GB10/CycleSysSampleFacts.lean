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

/-! Facts about the concrete `sNoMSee` sample state (VHE witness, Stage-1 MMU off) and its non-faulting
translation, for `CycleSysSample`. Split from it to keep each module under the 60 s build budget. -/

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

private def sysPrivateByte : Nat := 0x80000400

private def sctlrNoM : BitVec 64 := vheSctlr &&& ~~~1#64

private noncomputable def sNoM : State :=
  let s := vheWitness (-1)
  { s with regs := Register.SCTLR_EL2.set sctlrNoM s.regs }

private noncomputable def sNoMSee : State :=
  { sNoM with regs := Register.SEE.set Sys.form.seeIndex sNoM.regs }

private noncomputable def sysEntryState (value : BitVec 8) : IsaWitness.Std.State :=
  { sNoM with mem := sNoM.mem.insert sysPrivateByte value }

private theorem sysLow :
    LowEq (· = sysPrivateByte) (sysEntryState 0#8) (sysEntryState 1#8) := by
  refine ⟨(lowEq_refl (· = sysPrivateByte) (sysEntryState 0#8)).regs, ?_, rfl⟩
  intro pa outside
  have away : (sysPrivateByte == pa) = false := beq_eq_false_iff_ne.mpr (Ne.symm outside)
  simp only [sysEntryState, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
    away, Bool.false_eq_true, ite_false]

private theorem sysMemNeq :
    (sysEntryState 0#8).mem.get? sysPrivateByte ≠
      (sysEntryState 1#8).mem.get? sysPrivateByte := by
  simp only [sysEntryState, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
    beq_self_eq_true, ↓reduceIte]
  decide

private theorem sNoM_matches : MatchesChipCensus gb10 sNoM.regs := by
  refine ⟨witnessPe, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro bits h
    have eq : some ⟨0xffffffffffffffff#64, 0x410fd871#64⟩ = some bits := h
    cases eq
    change (⟨0xffffffffffffffff#64, 0x410fd871#64⟩ : RegisterBits 64).holds 0x410fd871#64
    decide
  · intro bits h
    have eq : some ⟨0xffffffffffffffff#64, 1#64⟩ = some bits := h
    cases eq
    change (⟨0xffffffffffffffff#64, 1#64⟩ : RegisterBits 64).holds 1#64
    decide
  · intro f v h
    change witnessCore.implemented f = some v at h
    change featureAt (vheWitness (-1)).regs f = v
    rw [witnessFeature, h]
    rfl
  · intro n h; have eq : some 128 = some n := h; cases eq; rfl
  · intro n h; have : (none : Option Nat) = some n := h; cases this
  · intro n h; have eq : some 40 = some n := h; cases eq; rfl
  · intro counts h; have eq : some [6, 20] = some counts := h; cases eq; exact ⟨6, by simp, rfl⟩
  · intro counts h; have eq : some ⟨6, 4, 2⟩ = some counts := h; cases eq; exact ⟨Or.inr rfl, Or.inr rfl, Or.inr rfl⟩
  · intro bs h; have eq : some 4#4 = some bs := h; cases eq; rfl

private theorem sNoM_mair : MairEncodingsWellFormed sNoM.regs := by
  intro i hi
  have el1 : Register.MAIR_EL1.get sNoM.regs = 0#64 := rfl
  have el2 : Register.MAIR_EL2.get sNoM.regs = vheMair := rfl
  have el3 : Register.MAIR_EL3.get sNoM.regs = 0#64 := rfl
  rw [el1, el2, el3]
  iterate 8 (rcases i with _ | i; · simp (config := {decide := true}) [MairByteOk])
  omega

private theorem sysReady (value : BitVec 8) :
    UserReady Sys.form (sysEntryState value) := by
  have base : UserReady Sys.form sNoM :=
    (gb10_discharges_L1 sNoM_matches sNoM_mair).userReady
      Sys.form rfl rfl (by decide) (by intro _ f; cases f)
  cases base
  constructor <;> assumption

private theorem sysBtiOnCtx {Fields : Type} {c : Case Fields}
    (hctx : c.ctx = [.feature .FEAT_BTI true]) (value : BitVec 8) :
    c.ctx.Holds (sysEntryState value).regs := by
  intro atom present
  rw [hctx] at present
  have eq : atom = .feature .FEAT_BTI true := List.mem_singleton.mp present
  subst atom
  rfl

private def sysIcIvauFields : Sys.Fields := ⟨3#3, 7#4, 5#4, 1#3, 0#5⟩

private noncomputable def sysCase : Case Sys.Fields :=
  Sys.fullWitness.spec.cases[1]'(by unfold Sys.fullWitness Sys.fullSpec EodCases.spec EodCases.cases; decide)

private theorem sysUndefSafe : ProgUndefSafe (sysCase.prog Rat sysIcIvauFields) := by
  change ProgUndefSafe (BtiStep.decodePrefix Sys.form.seeIndex [] (Sys.fullBody true sysIcIvauFields))
  simp [BtiStep.decodePrefix, BtiStep.bumps, Sys.fullBody, Sys.fullExec, EodCases.eodW,
    EodCases.bteCall, callBody, beforeCall, ProgUndefSafe]

private theorem sysEntry_publicGic :
    PublicGicMmio (sysEntryState 0#8) (sysEntryState 1#8) := by
  intro pa hlo hhi
  have hgb : (GIC_BASE.toNat <<< 16) + 0x1000000 ≤ sysPrivateByte := by decide
  have hne : pa ≠ sysPrivateByte := by omega
  have away : (sysPrivateByte == pa) = false := beq_eq_false_iff_ne.mpr (Ne.symm hne)
  simp only [sysEntryState, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert,
    away, Bool.false_eq_true, ite_false]

private def isSomeEL20 : Option Regime → Bool
  | some .Regime_EL20 => true
  | _ => false

private theorem eq_some_el20 {o : Option Regime} (h : isSomeEL20 o = true) :
    o = some .Regime_EL20 := by
  cases o with
  | none => cases h
  | some r => cases r <;> first | rfl | cases h

/-- Every concrete fact about `sNoMSee` this file needs, as one Bool decided once by the kernel: separate
`decide +kernel` calls each re-reduced the state (about 10 s each in the fresh tree). -/
private noncomputable def seeChecks : Bool :=
  isSomeEL20 (runVal (TranslationRegime EL0) sNoMSee) &&
  ((runVal (AArch64_GenerateDebugExceptions ()) sNoMSee).isSome &&
  (decide (runVal (HaltOnBreakpointOrWatchpoint ()) sNoMSee = some false) &&
  ((runVal (CurrentSecurityState ()) sNoMSee).isSome &&
  (decide (runVal (AArch64_S1Enabled .Regime_EL20 .AccessType_IC) sNoMSee = some false) &&
  ((runVal (AArch64_GetS1TTWParams .Regime_EL20 .SS_NonSecure 0#64) sNoMSee).isSome &&
  ((runVal (AArch64_PAMax ()) sNoMSee).isSome &&
  ((runVal (VMID_read ()) sNoMSee).isSome &&
  (el2At sNoMSee.regs &&
   decide (Register.HCR_EL2.get sNoMSee.regs = vheHcr)))))))))

private theorem seeChecks_ok : seeChecks = true := by decide +kernel

private theorem see_facts :
    isSomeEL20 (runVal (TranslationRegime EL0) sNoMSee) = true ∧
    (runVal (AArch64_GenerateDebugExceptions ()) sNoMSee).isSome = true ∧
    runVal (HaltOnBreakpointOrWatchpoint ()) sNoMSee = some false ∧
    (runVal (CurrentSecurityState ()) sNoMSee).isSome = true ∧
    runVal (AArch64_S1Enabled .Regime_EL20 .AccessType_IC) sNoMSee = some false ∧
    (runVal (AArch64_GetS1TTWParams .Regime_EL20 .SS_NonSecure 0#64) sNoMSee).isSome = true ∧
    (runVal (AArch64_PAMax ()) sNoMSee).isSome = true ∧
    (runVal (VMID_read ()) sNoMSee).isSome = true ∧
    el2At sNoMSee.regs = true ∧
    Register.HCR_EL2.get sNoMSee.regs = vheHcr := by
  have h := seeChecks_ok
  simp only [seeChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

/-- The register facts `icIvau_wrapper_runs` and `sNoMSee_el2Enabled` read off `sNoMSee`, decided once by the
kernel (as `rfl` each one re-reduced the concrete registers in the elaborator). -/
private noncomputable def wrapChecks : Bool :=
  decide ((_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get sNoMSee.regs) +++
      _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get sNoMSee.regs) == 3#2) = true) &&
  (decide ((_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get sNoMSee.regs) +++
      _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get sNoMSee.regs) != 3#2) = false) &&
  (decide ((_get_SCTLR_EL2_Type_UCI (Register.SCTLR_EL2.get sNoMSee.regs) == 0#1) = false) &&
  (decide ((sNoMSee.regs.PSTATE.EL == EL0) = true) &&
  (decide (featureAt sNoMSee.regs .FEAT_AA64EL2 = true) &&
  (decide (featureAt sNoMSee.regs .FEAT_AA64EL3 = true) &&
  (decide (haveAArch64 sNoMSee.regs = true) &&
  ((decide ((_get_SCRType_NS (Mk_SCRType (Register.SCR_EL3.get sNoMSee.regs)) == 1#1) = true) &&
   decide (sNoMSee.regs.bank_Bool .InGuardedPage = false)))))))))

private theorem wrapChecks_ok : wrapChecks = true := by decide +kernel

private theorem wrap_facts :
    (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get sNoMSee.regs) +++
      _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get sNoMSee.regs) == 3#2) = true ∧
    (_get_HCR_EL2_Type_E2H (Register.HCR_EL2.get sNoMSee.regs) +++
      _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get sNoMSee.regs) != 3#2) = false ∧
    (_get_SCTLR_EL2_Type_UCI (Register.SCTLR_EL2.get sNoMSee.regs) == 0#1) = false ∧
    (sNoMSee.regs.PSTATE.EL == EL0) = true ∧
    featureAt sNoMSee.regs .FEAT_AA64EL2 = true ∧
    featureAt sNoMSee.regs .FEAT_AA64EL3 = true ∧
    haveAArch64 sNoMSee.regs = true ∧
    (_get_SCRType_NS (Mk_SCRType (Register.SCR_EL3.get sNoMSee.regs)) == 1#1) = true ∧
    sNoMSee.regs.bank_Bool .InGuardedPage = false := by
  have h := wrapChecks_ok
  simp only [wrapChecks, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h

private theorem sNoM_regime :
    IsaWitness.Std.Translate.runVal (TranslationRegime EL0) sNoM = some .Regime_EL20 :=
  eq_some_el20 (by decide +kernel)

private theorem sNoMSee_regime :
    runVal (TranslationRegime EL0) sNoMSee = some .Regime_EL20 :=
  eq_some_el20 see_facts.1

private theorem sysIcIvau_entry :
    SysEl0Entry sysIcIvauFields (sysEntryState 0#8) (sysEntryState 1#8) := by
  refine ⟨.inl rfl, rfl, rfl, rfl, rfl, ?_, rfl, rfl, sysEntry_publicGic⟩
  have hev := EvalTo.ofDetH (regime0_det sNoM) sNoM_regime rfl
  obtain ⟨u, hrun, _⟩ := hev (sysEntryState 0#8) rfl
  simp only [runVal, hrun]

private theorem sNoMSee_userCtx : Debug.UserCtx sNoMSee := by
  have ur : UserReady Sys.form sNoM :=
    (gb10_discharges_L1 sNoM_matches sNoM_mair).userReady
      Sys.form rfl rfl (by decide) (by intro _ f; cases f)
  have h0 : Debug.UserCtx sNoM := Debug.UserCtx.of_ready ur
  cases h0
  constructor <;> assumption

private theorem sNoMSee_gde_isSome :
    (runVal (AArch64_GenerateDebugExceptions ()) sNoMSee).isSome = true :=
  see_facts.2.1

private theorem sNoMSee_halt_false :
    runVal (HaltOnBreakpointOrWatchpoint ()) sNoMSee = some false :=
  see_facts.2.2.1

private theorem sNoMSee_cssFrame : RegsFrameOk (CurrentSecurityState ()) sNoMSee := by
  intro t same
  have user := userCtx_congr sNoMSee_userCtx same
  have ran := securityStateAtEL_run' _ user.el0 t user.noAArch32Above user.securityEncoding
  have read : (readReg Register.PSTATE : SailM ProcState) t = .ok t.regs.PSTATE t := rfl
  exact ⟨_, _, (bind_okS read).trans ran, IntHookEl0.skip_frame _ _⟩

private theorem sNoMSee_s1off :
    runVal (AArch64_S1Enabled .Regime_EL20 .AccessType_IC) sNoMSee = some false :=
  see_facts.2.2.2.2.1

private theorem sNoMSee_wp_isSome :
    (runVal (AArch64_GetS1TTWParams .Regime_EL20 .SS_NonSecure 0#64) sNoMSee).isSome = true :=
  see_facts.2.2.2.2.2.1

private theorem sNoMSee_pamax_isSome :
    (runVal (AArch64_PAMax ()) sNoMSee).isSome = true :=
  see_facts.2.2.2.2.2.2.1

private theorem sNoMSee_pamax_runs {t : State} (hregs : t.regs = sNoMSee.regs) :
    ∃ m u, AArch64_PAMax () t = .ok m u ∧ u.regs = sNoMSee.regs ∧ 32 ≤ m := by
  have hdet : DetH (AArch64_PAMax ()) (AArch64_PAMax ()) sNoMSee Eq := by
    unfold AArch64_PAMax; det_tac
  have hev := EvalTo.ofDetH hdet (Option.some_get sNoMSee_pamax_isSome).symm rfl
  obtain ⟨u, hrun, hfr⟩ := hev t hregs
  have hge := paMax_okAll t _ u hrun
  exact ⟨_, u, hrun, hfr.1.trans hregs, hge⟩

private theorem sNoMSee_wp_runs {t : State} (hregs : t.regs = sNoMSee.regs) :
    ∃ w u, AArch64_GetS1TTWParams .Regime_EL20 .SS_NonSecure 0#64 t = .ok w u ∧
      u.regs = sNoMSee.regs := by
  have htg : EvalTo (AArch64_HaveS1TG .TGx_4KB) sNoMSee true := by
    have hdet : DetH (AArch64_HaveS1TG .TGx_4KB) (AArch64_HaveS1TG .TGx_4KB) sNoMSee Eq := by
      unfold AArch64_HaveS1TG; det_tac
    -- hostGranule holds at every state; deciding it on sNoMSee cost 25 s of kernel time (IMPDEF string lookup)
    exact EvalTo.ofDetH hdet (hostGranule .TGx_4KB sNoMSee) rfl
  have hdet := WpEL20Lo_det 0#64 sNoMSee .TGx_4KB (by decide) rfl htg
  obtain ⟨w0, hw0⟩ : ∃ w0, runVal (AArch64_GetS1TTWParams .Regime_EL20 .SS_NonSecure 0#64) sNoMSee = some w0 :=
    ⟨_, (Option.some_get sNoMSee_wp_isSome).symm⟩
  obtain ⟨u0, hrun0⟩ : ∃ u0, AArch64_GetS1TTWParams .Regime_EL20 .SS_NonSecure 0#64 sNoMSee = .ok w0 u0 := by
    unfold runVal at hw0
    cases h : AArch64_GetS1TTWParams .Regime_EL20 .SS_NonSecure 0#64 sNoMSee with
    | ok v st => simp [h] at hw0; subst hw0; exact ⟨st, rfl⟩
    | error _ _ => simp [h] at hw0
  rcases hdet sNoMSee t rfl hregs with ⟨v, u, v', u', h1, h2, _, hfr, _⟩ | ⟨e, u, _, _, h1, _⟩
  · exact ⟨v', u', h2, hfr.1.trans hregs⟩
  · rw [hrun0] at h1; cases h1

private theorem setInGuardedPage_noop {t : State} (hregs : t.regs = sNoMSee.regs) :
    SetInGuardedPage false t = .ok () t := by
  unfold SetInGuardedPage writeReg PreSail.writeReg
  have hset : Register.InGuardedPage.set false sNoMSee.regs = sNoMSee.regs := by
    show { sNoMSee.regs with bank_Bool := RegMap.set sNoMSee.regs.bank_Bool .InGuardedPage false } = sNoMSee.regs
    rw [← wrap_facts.2.2.2.2.2.2.2.2, IsaWitness.Std.rset_self]
  change EStateM.Result.ok () { t with regs := Register.InGuardedPage.set false t.regs } = .ok () t
  rw [hregs, hset, ← hregs]

private theorem is_zero_subrange_zero (top bot : Int) :
    is_zero_subrange 0#64 top bot = true := by
  unfold is_zero_subrange
  simp only [BitVec.zero_and]
  decide

private theorem frameOk_undefFullAddr (l : ChoiceLabel) : FrameOk (undefined_FullAddress l ()) := by
  unfold undefined_FullAddress; frame2_tac

private theorem frameOk_undefMemAttr (l : ChoiceLabel) : FrameOk (undefined_MemoryAttributes l ()) := by
  unfold undefined_MemoryAttributes; frame2_tac

private theorem frameOk_undefCacheRec (l : ChoiceLabel) : FrameOk (undefined_CacheRecord l ()) := by
  unfold undefined_CacheRecord; frame2_tac

private theorem zero_upd1 :
    Sail.BitVec.updateSubrange 0#64 59 56
      (Sail.BitVec.replicateBits (BitVec.setWidth 1 (Sail.BitVec.join1 [Sail.BitVec.access 0#64 55])) 4) = 0#64 := by
  decide

private theorem zero_upd0 :
    Sail.BitVec.updateSubrange 0#64 59 56 0#4 = 0#64 := by
  decide

private theorem s1Disabled_runs {f : FaultRecord} {acc : AccessDescriptor} {t : State}
    (hf : f.statuscode = .Fault_None)
    (hacctype : acc.acctype = .AccessType_IC)
    (hss : acc.ss = .SS_NonSecure)
    (htag : acc.tagaccess = false)
    (ha32 : acc.a32lsmd = false)
    (hregs : t.regs = sNoMSee.regs) :
    Runs (AArch64_S1DisabledOutput f .Regime_EL20 0#64 acc true) t
      (fun res u => res.1.statuscode = .Fault_None ∧ IsFault res.2 = false ∧ u.regs = sNoMSee.regs) := by
  have halign : ∀ (ntlsmd : BitVec 1) (ma : MemoryAttributes) (u : State),
      AArch64_S1HasAlignmentFault acc true ntlsmd ma u = .ok false u := by
    intro ntlsmd ma u
    unfold AArch64_S1HasAlignmentFault HaveMTEExt
    simp only [hacctype, htag, ha32, show (AccessType.AccessType_IC == .AccessType_IFETCH) = false from rfl,
      show (AccessType.AccessType_IC == .AccessType_DCZero) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_and, Bool.not_true,
      Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, Exception.isFeatureImplemented_run]
  have hmecid : ∀ (w : S1TTWParams) (u : State),
      AArch64_S1DisabledOutputMECID w .Regime_EL20 .PAS_NonSecure u = .ok DEFAULT_MECID u := by
    intro w u
    unfold AArch64_S1DisabledOutputMECID
    by_cases h1 : (w.emec == 0#1) = true <;>
      simp only [h1, ↓reduceIte, Bool.false_eq_true,
        show (Regime.Regime_EL20 == .Regime_EL2) = false from rfl,
        show (Regime.Regime_EL20 == .Regime_EL20) = true from rfl,
        show (PASpace.PAS_NonSecure != .PAS_Realm) = true from rfl] <;> rfl
  unfold AArch64_S1DisabledOutput
  refine Runs.bind (Runs.frameOk (FrameOk.bind (FrameOk.occ _) fun _ => FrameOk.undefAD _) fun _ t1 g1 => ?_)
  have hr1 : t1.regs = sNoMSee.regs := g1.1.trans hregs
  obtain ⟨w, t2, hwp, hr2⟩ := sNoMSee_wp_runs hr1
  rw [hss]
  refine Runs.bind ⟨w, t2, hwp, ?_⟩
  refine Runs.bind ⟨(), t2, setInGuardedPage_noop hr2, ?_⟩
  refine Runs.bind (Runs.frameOk (FrameOk.bind (FrameOk.occ _) fun _ => frameOk_undefFullAddr _) fun oa0 t3 g3 => ?_)
  refine Runs.bind (Runs.frameOk (FrameOk.bind (FrameOk.occ _) fun _ => frameOk_undefMemAttr _) fun ma0 t4 g4 => ?_)
  have hr4 : t4.regs = sNoMSee.regs := g4.1.trans (g3.1.trans hr2)
  have hw2 : (have __do_jp := fun __do_lift => pure (__do_lift && w.dc == 1#1);
      if (Regime.Regime_EL20 == Regime.Regime_EL10) = true then do
        let __do_lift ← EL2Enabled ()
        __do_jp __do_lift
      else do
        let __do_lift ← pure false
        __do_jp __do_lift) t4 = .ok false t4 := rfl
  refine Runs.bind ⟨false, t4, hw2, ?_⟩
  refine Runs.bind (Runs.mono (P := fun (p : MemoryAttributes × BitVec 64) u => p.2 = 0#64 ∧ u = t4) ?_ fun p u hp => ?_)
  · simp only [hacctype, show (AccessType.AccessType_IC == .AccessType_IFETCH) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    by_cases hmtx : (w.mtx == 1#1) = true
    · simp only [hmtx, ↓reduceIte]
      by_cases htbi : (w.tbi == 0#1) = true
      · simp only [htbi, ↓reduceIte, show HasUnprivileged .Regime_EL20 = true from rfl]
        refine ⟨_, t4, rfl, ?_, rfl⟩; exact zero_upd1
      · simp only [htbi, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, t4, rfl, ?_, rfl⟩; rfl
    · simp only [hmtx, Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, t4, rfl, ?_, rfl⟩; rfl
  rcases p with ⟨ma, va⟩
  rcases hp with ⟨hva, rfl⟩
  subst hva
  dsimp only
  obtain ⟨m, t5, hpm, hr5, _⟩ := sNoMSee_pamax_runs hr4
  refine Runs.bind ⟨m, t5, hpm, ?_⟩
  simp only [is_zero_subrange_zero, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.mono (P := fun (flt : FaultRecord) u => flt.statuscode = Fault.Fault_None ∧ u = t5) ?_ fun flt u hflt => ?_)
  · refine Runs.bind ⟨false, t5, halign w.ntlsmd _ t5, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Runs.pure (P := fun (flt : FaultRecord) u => flt.statuscode = Fault.Fault_None ∧ u = t5) ⟨hf, rfl⟩
  rcases hflt with ⟨hflt, htu⟩
  subst htu
  simp only [hflt, show (Fault.Fault_None != Fault.Fault_None) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.mono (createAddress_run 0#64 _ _ u) fun ad t6 hcd => ?_)
  have hr6 : t6.regs = sNoMSee.regs := hcd.1.1.trans hr5
  have hpas : ad.paddress.paspace = .PAS_NonSecure := congrArg FullAddress.paspace hcd.2.2.1
  refine Runs.bind ⟨DEFAULT_MECID, t6, by rw [hpas]; exact hmecid w t6, ?_⟩
  refine Runs.pure ⟨hflt, ?_, hr6⟩
  unfold IsFault
  simp only [hcd.2.2.2.2]
  rfl

private theorem s1Translate_off_runs {f : FaultRecord} {acc : AccessDescriptor} {t : State}
    (hf : f.statuscode = .Fault_None)
    (hacctype : acc.acctype = .AccessType_IC)
    (hss : acc.ss = .SS_NonSecure)
    (htag : acc.tagaccess = false)
    (ha32 : acc.a32lsmd = false)
    (hregs : t.regs = sNoMSee.regs) :
    Runs (AArch64_S1Translate f .Regime_EL20 0#64 true acc) t
      (fun res u => res.1.statuscode = .Fault_None ∧ IsFault res.2 = false ∧ u.regs = sNoMSee.regs) := by
  rw [funext (s1_source f .Regime_EL20 0#64 true acc)]
  refine Runs.run ?_
  simp only []
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t1 g1 =>
    RunsE.liftFrame (FrameOk.undefAccD _) fun _ t2 g2 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t3 g3 =>
    RunsE.liftFrame (FrameOk.undefBool _) fun _ t4 g4 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t5 g5 =>
    RunsE.liftFrame (FrameOk.undefBool _) fun _ t6 g6 => ?_))
  refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ t7 g7 =>
    RunsE.liftFrame (FrameOk.undefTLBL _) fun _ t8 g8 => ?_))
  have hr8 : t8.regs = sNoMSee.regs :=
    g8.1.trans (g7.1.trans (g6.1.trans (g5.1.trans (g4.1.trans (g3.1.trans (g2.1.trans (g1.1.trans hregs)))))))
  have hen : EvalTo (AArch64_S1Enabled .Regime_EL20 .AccessType_IC) sNoMSee false := by
    have hdet : DetH (AArch64_S1Enabled .Regime_EL20 .AccessType_IC)
        (AArch64_S1Enabled .Regime_EL20 .AccessType_IC) sNoMSee Eq := by
      unfold AArch64_S1Enabled; det_tac
    exact EvalTo.ofDetH hdet sNoMSee_s1off rfl
  rw [hacctype]
  refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hen hr8 fun t9 g9 => ?_))
  simp only [Bool.not_false, ↓reduceIte]
  have hr9 : t9.regs = sNoMSee.regs := g9.1.trans hr8
  exact RunsE.lift (Runs.mono (s1Disabled_runs hf hacctype hss htag ha32 hr9)
    fun res t10 hres => hres)

private theorem fullTranslate_off_runs {acc : AccessDescriptor} {t : State}
    (hel : acc.el = EL0) (hss : acc.ss = .SS_NonSecure)
    (hacctype : acc.acctype = .AccessType_IC)
    (htag : acc.tagaccess = false) (ha32 : acc.a32lsmd = false)
    (hregs : t.regs = sNoMSee.regs) :
    Runs (AArch64_FullTranslate 0#64 acc true) t
      (fun ad u => IsFault ad = false ∧ u.regs = sNoMSee.regs) := by
  have hreg : EvalTo (TranslationRegime acc.el) sNoMSee .Regime_EL20 := by
    rw [hel]
    exact EvalTo.ofDetH (regime0_det sNoMSee) sNoMSee_regime rfl
  unfold AArch64_FullTranslate
  refine Runs.bind (Runs.frameOk (FrameOk.bind (FrameOk.occ _) fun _ => FrameOk.undefBool _) fun _ t1 g1 => ?_)
  have hr1 : t1.regs = sNoMSee.regs := g1.1.trans hregs
  refine Runs.bind (Runs.evalTo hreg hr1 fun t2 g2 => ?_)
  refine Runs.bind (Runs.regsQ (noFault1_fields_q acc sNoMSee) (g2.1.trans hr1) fun f t3 g3 fields => ?_)
  refine Runs.bind (Runs.frameOk (FrameOk.bind (FrameOk.occ _) fun _ => FrameOk.undefAD _) fun _ t4 g4 => ?_)
  have hr4 : t4.regs = sNoMSee.regs := g4.1.trans (g3.1.trans (g2.1.trans hr1))
  refine Runs.bind (Runs.mono (s1Translate_off_runs fields.1 hacctype hss htag ha32 hr4)
    fun res t5 hres => ?_)
  obtain ⟨fault, ipa⟩ := res
  obtain ⟨hfn, hnf, hr5⟩ := hres
  dsimp only at hfn hnf ⊢
  rw [hfn]
  simp only [show (Fault.Fault_None != Fault.Fault_None) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.frameOk FrameOk.el2En fun _ t6 g6 => ?_)
  refine Runs.bind (Runs.assert (by rw [hss]; rfl) ?_)
  simp only [show (Regime.Regime_EL20 == .Regime_EL10) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  exact Runs.pure ⟨hnf, g6.1.trans hr5⟩

private theorem translateAddress_off_runs {acc : AccessDescriptor} {t : State}
    (hel : acc.el = EL0) (hss : acc.ss = .SS_NonSecure)
    (hacctype : acc.acctype = .AccessType_IC)
    (htag : acc.tagaccess = false) (ha32 : acc.a32lsmd = false)
    (hregs : t.regs = sNoMSee.regs) :
    Runs (AArch64_TranslateAddress 0#64 acc true 0) t
      (fun ad u => IsFault ad = false ∧ u.regs = sNoMSee.regs) := by
  have hreg : EvalTo (TranslationRegime acc.el) sNoMSee .Regime_EL20 := by
    rw [hel]
    exact EvalTo.ofDetH (regime0_det sNoMSee) sNoMSee_regime rfl
  have idle : Register.SPESampleInFlight.get sNoMSee.regs = false := rfl
  have nv : (acc.acctype == .AccessType_NV2) = false := by rw [hacctype]; rfl
  have noFetch : (acc.acctype == .AccessType_IFETCH) = false := by rw [hacctype]; rfl
  have genEval := EvalTo.ofDetH (gde_det sNoMSee) (Option.some_get sNoMSee_gde_isSome).symm rfl
  have haltEval := EvalTo.ofDetH (halt_det sNoMSee) sNoMSee_halt_false rfl
  have mask : (Option.get _ sNoMSee_gde_isSome) = false ∨
      _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get sNoMSee.regs) = 0#1 := Or.inr rfl
  unfold AArch64_TranslateAddress
  refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) hregs fun t1 f1 => ?_)
  simp only [idle, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  refine Runs.bind (Runs.evalTo hreg (f1.1.trans hregs) fun t2 f2 => ?_)
  refine Runs.bind (Runs.regsFrameOk (startInfo_ok sNoMSee sNoMSee_cssFrame .Regime_EL20 rfl _ _ _ _)
    (f2.1.trans (f1.1.trans hregs)) fun tsi t3 f3 => ?_)
  refine Runs.bind (Runs.startT tsi fun t4 e4 => ?_)
  have hr4 : t4.regs = sNoMSee.regs := e4.1.trans (f3.1.trans (f2.1.trans (f1.1.trans hregs)))
  refine Runs.bind (Runs.mono (fullTranslate_off_runs hel hss hacctype htag ha32 hr4)
    fun ad t5 had => ?_)
  obtain ⟨hnf, hr5⟩ := had
  have hnotIf : (acc.acctype != AccessType.AccessType_IFETCH) = true := by rw [hacctype]; rfl
  simp only [hnf, Bool.not_false, hnotIf, Bool.true_and, ↓reduceIte]
  have hdbg : Runs (AArch64_CheckDebug 0#64 acc 0) t5
      (fun df u => Frame t5 u ∧ df.statuscode = .Fault_None) :=
    Runs.regsQ (checkDebug_q 0#64 acc 0 nv genEval mask haltEval) hr5
      (fun _ _ frame q => ⟨frame, q.1⟩)
  have hdbg2 : Runs (do let w__2 ← AArch64_CheckDebug 0#64 acc 0; pure { ad with fault := w__2 }) t5
      (fun res u => Frame t5 u ∧ IsFault res = false) :=
    Runs.bind (Runs.mono hdbg fun df u hdf =>
      ⟨{ ad with fault := df }, u, rfl, hdf.1, by unfold IsFault; simp only [hdf.2]; rfl⟩)
  refine Runs.bind (Runs.mono hdbg2 fun res t6 hdf => ?_)
  obtain ⟨g6, hnf6⟩ := hdf
  have hr6 : t6.regs = sNoMSee.regs := g6.1.trans hr5
  have rme : HaveRME () t6 = .ok false t6 := by
    rw [HaveRME, isFeatureImplemented_run, hr6]
    rfl
  refine Runs.bind (Runs.mono (P := fun b u => b = false ∧ u = t6) ?_ ?_)
  · refine ⟨false, t6, ?_, rfl, rfl⟩
    simp only [Bind.bind, EStateM.bind, rme, pure, EStateM.pure, Bool.false_and,
      Bool.false_eq_true, ↓reduceIte]
  · rintro _ next ⟨rfl, eq⟩
    subst next
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind, noFetch, Bool.and_false]
    refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) hr6 fun t7 f7 => ?_)
    simp only [idle, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact Runs.bind (Runs.endT _ fun t8 e8 => Runs.pure ⟨hnf6, e8.1.trans (f7.1.trans hr6)⟩)

private theorem icDesc_off (c : CacheRecord) (s : State) (hregs : s.regs = sNoMSee.regs) :
    Runs (CreateAccDescIC c) s (fun acc t => t.regs = sNoMSee.regs ∧
      acc.acctype = .AccessType_IC ∧ acc.el = EL0 ∧ acc.ss = .SS_NonSecure ∧
      acc.tagaccess = false ∧ acc.a32lsmd = false) := by
  have user : Debug.UserCtx s := by
    have h0 := sNoMSee_userCtx
    cases h0
    constructor <;> (rw [hregs]; assumption)
  have noRme : featureAt s.regs .FEAT_RME = false := by rw [hregs]; rfl
  have el3 : haveEL s.regs EL3 = true := by rw [hregs]; rfl
  have ns : _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 := by rw [hregs]; rfl
  let t1 := bumpState 769 s
  let t2 := skipState (security0Sites s.regs) t1
  let t3 := skipState (mpamIFetch0Sites s.regs) t2
  have frame2 : t2.regs = s.regs := (skipState_regs _ _).trans (bump_regs _ _)
  have frame3 : t3.regs = s.regs := (skipState_regs _ _).trans frame2
  have sameMPAM : GenMPAMcurEL .AccessType_IC t2 = GenMPAMcurEL .AccessType_IFETCH t2 := rfl
  have mpam : GenMPAMcurEL .AccessType_IFETCH t2 = .ok (mpamIFetch0 s.regs) t3 := by
    unfold GenMPAMcurEL
    refine (bind_okS (x := readReg Register.PSTATE) (a := t2.regs.PSTATE) (s' := t2) rfl).trans ?_
    have atEL : t2.regs.PSTATE.EL = EL0 := frame2.symm ▸ user.el0
    change GenMPAMatEL .AccessType_IFETCH t2.regs.PSTATE.EL t2 = _
    rw [atEL]
    exact genMpamIFetch_run _ user.noAArch32Above user.aa64el0 t2 frame2 user.securityEncoding user.aarch64
  let seed := {newAccDescGPR0 (adDraw s) s.regs with
    acctype := AccessType.AccessType_IC
    mpam := mpamIFetch0 s.regs}
  have init : NewAccDesc .AccessType_IC s = .ok seed t3 := by
    unfold NewAccDesc
    simp only [bind_assoc]
    refine (bind_okS (occLabel_run 769 s)).trans ?_
    refine (bind_okS (adDraw_eq s)).trans ?_
    refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := t1) rfl).trans ?_
    refine (bind_okS (x := readReg Register.PSTATE) (a := s.regs.PSTATE) (s' := t1) rfl).trans ?_
    refine (bind_okS (securityStateAtEL_run' _ user.el0 t1 user.noAArch32Above user.securityEncoding)).trans ?_
    refine (bind_okS (sameMPAM.trans mpam)).trans ?_
    rfl
  let out := {seed with cacheop := c.cacheop, cachetype := c.cachetype, opscope := c.opscope}
  refine ⟨out, t3, ?_, frame3.trans hregs, rfl, user.el0, ?_, rfl, rfl⟩
  · unfold CreateAccDescIC
    exact (bind_okS init).trans rfl
  · change security0 s.regs = .SS_NonSecure
    simp [security0, noRme, el3]
    exact ns

end IsaWitness.Chip.GB10
