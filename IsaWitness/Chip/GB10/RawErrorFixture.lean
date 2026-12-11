/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Chip.GB10.RawErrorFixtureFat
import all IsaWitness.Chip.GB10.RawErrorFixtureFat
public import IsaWitness.Chip.GB10.ReleaseDischargeFixture
import all IsaWitness.Chip.GB10.ReleaseDischargeFixture
import all IsaWitness.Chip.GB10.ReleaseDischargeAccess
public import IsaWitness.Std.UserView.Cycle.Internal.SvcCycle
public import IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePrefix
public import IsaWitness.Std.UserView.Fetch.Internal.CycleAddress
public import IsaWitness.Std.UserView.Fetch.Internal.CycleFetchScope
public import IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
public import IsaWitness.Std.UserView.Cycle.Internal.CyclePending
public import IsaWitness.Std.Forms.LoadStore.Exclusive.LDXP
import all IsaWitness.Std.Forms.LoadStore.Exclusive.LDXP
public import IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
import all IsaWitness.Std.UserView.Decode.Memory.Internal.ExclusiveMonitorNoME
public import IsaWitness.Std.UserView.Decode.Outcome.Internal.ScalarCycleReady
public import IsaWitness.Std.Arch.Choice.Internal.Kept
public import IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
import all IsaWitness.Std.UserView.Leak.Internal.Leak.MaintenanceEvents
public import IsaWitness.Std.UserView.Leak.Internal.Leak.CycleSkeleton
public import IsaWitness.Std.Base.Memory.Call
import all IsaWitness.Std.Kit.Memory.Internal.ExclPairLoad
import all IsaWitness.Std.UserView.Cycle.Internal.CycleFrameBase
public import IsaWitness.Std.Release.Setup.Internal.SeeResetPerInstruction
import all IsaWitness.Std.Arch.Translate.Internal.PropsWalk
import all IsaWitness.Chip.GB10.RamBackingWitness
import all IsaWitness.Chip.GB10.TranslateScope
import all IsaWitness.Std.Arch.Fetch.FetchWord
import all IsaWitness.Std.UserView.Cycle.Internal.SvcCycle
import all IsaWitness.Std.UserView.Cycle.Internal.CycleExecuteFrames
public import IsaWitness.Std.Arch.Debug.Internal.Off.SpePre
public import IsaWitness.Std.Arch.Debug.Internal.Off.Pmu

/-!
# GB10 raw-error fixture: the LDXP overlap seed ends `__TopLevel` in a model Assertion

The fetched-`fat` facts are in `RawErrorFixtureFat`; this module builds the decoded state through the
exclusive-monitor set and proves `rawError_seed`, `rawErrorFixture` and `rawError_seed_corrected`.
-/

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions IsaWitness.Std
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView
open IsaWitness.Std.Kit.Closure.UserOnly IsaWitness.Chip
namespace IsaWitness.Chip.GB10
open TranslateScope IsaWitness.Std.Exception IsaWitness.Std.Forms.LoadStore.Exclusive
open IsaWitness.Std.Exception.SvcDecode
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1000000
namespace RawErrorFixture
open IsaWitness.Std.UserView.CycleExecuteFrames
open IsaWitness.Std.Kit.Closure.WKeep IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg

theorem fetched_facts : fetchedS.regs = fetchRegs fat 0#64 ∧ fetchedS.mem = fat.mem ∧ StepReady fetchedS := by
  obtain ⟨step, scope, _⟩ := fat_ready
  have fw : fetchWord? fat fat.regs._PC = some word := by rw [fat_pc]; exact fat_word
  obtain ⟨t, c, pa, u, res, conf, tr, regs, mem⟩ := fetchProducer fat scope word fw
  rw [decoder_named.1] at res
  obtain ⟨-, rfl⟩ := EStateM.Result.ok.inj res
  obtain ⟨t2, res2, ready2, _⟩ := fetch_success_ready_config fat step scope word fw
  rw [decoder_named.1] at res2
  obtain ⟨-, rfl⟩ := EStateM.Result.ok.inj res2
  rw [fat_pc] at conf tr regs
  have cm : c = mappedCfg := Option.some.inj (conf.symm.trans fat_cfg)
  subst cm
  have pa0 : okResult (translate mappedCfg (memOf fat) fetchAccess 0#64) = some (ramStart, none) := by
    rw [fat_memOf]
    change okResult (translate mappedCfg (memOf (ReleaseFixture.MappedInstruction.state word)) fetchAccess 0#64) = _
    exact ReleaseFixture.MappedInstruction.fetchPa word
  rw [pa0] at tr
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj tr)
  exact ⟨regs, mem, ready2⟩

theorem book_total : BookEq (Register.SEE.set LDXP.form.seeIndex fat.regs) MR := by
  obtain ⟨regs, _, ready⟩ := fetched_facts
  have h1 : BookEq fat.regs fetchedS.regs := by rw [regs]; exact book_fetch fat 0#64
  obtain ⟨t, m, h2, _, _, _⟩ := book_userMid fetchedS .__A64 word ready
  rw [decoder_named.2.1] at m
  obtain ⟨-, rfl⟩ := EStateM.Result.ok.inj m
  exact (book_see _ (h1.trans h2)).trans (book_exmon _)

theorem baseB_regs : baseB.regs = MR := book_total

/-- The configuration at `baseB` checked in one kernel evaluation of `cfgAt baseB`. -/
private theorem baseB_cfg_all :
    (cfgAt baseB 0#64).isSome = true ∧
    regIdx ((cfgAt baseB 0#64).getD mappedCfg).regime = regIdx mappedCfg.regime ∧
    tgIdx ((cfgAt baseB 0#64).getD mappedCfg).tgx = tgIdx mappedCfg.tgx ∧
    ((cfgAt baseB 0#64).getD mappedCfg).txsz = mappedCfg.txsz ∧
    ((cfgAt baseB 0#64).getD mappedCfg).tbi = mappedCfg.tbi ∧
    ((cfgAt baseB 0#64).getD mappedCfg).tbid = mappedCfg.tbid ∧
    ((cfgAt baseB 0#64).getD mappedCfg).epd = mappedCfg.epd ∧
    ((cfgAt baseB 0#64).getD mappedCfg).e0pd = mappedCfg.e0pd ∧
    ((cfgAt baseB 0#64).getD mappedCfg).hpd = mappedCfg.hpd ∧
    ((cfgAt baseB 0#64).getD mappedCfg).ha = mappedCfg.ha ∧
    ((cfgAt baseB 0#64).getD mappedCfg).hd = mappedCfg.hd ∧
    ((cfgAt baseB 0#64).getD mappedCfg).wxn = mappedCfg.wxn ∧
    ((cfgAt baseB 0#64).getD mappedCfg).ee = mappedCfg.ee ∧
    ((cfgAt baseB 0#64).getD mappedCfg).oaBits = mappedCfg.oaBits ∧
    ((cfgAt baseB 0#64).getD mappedCfg).lpa = mappedCfg.lpa ∧
    ((cfgAt baseB 0#64).getD mappedCfg).ps52 = mappedCfg.ps52 ∧
    ((cfgAt baseB 0#64).getD mappedCfg).paMax52 = mappedCfg.paMax52 ∧
    ((cfgAt baseB 0#64).getD mappedCfg).mair = mappedCfg.mair ∧
    ((cfgAt baseB 0#64).getD mappedCfg).ttbr = mappedCfg.ttbr ∧
    ((cfgAt baseB 0#64).getD mappedCfg).dcache = mappedCfg.dcache ∧
    ((cfgAt baseB 0#64).getD mappedCfg).icache = mappedCfg.icache ∧
    ((cfgAt baseB 0#64).getD mappedCfg).contigFault = mappedCfg.contigFault ∧
    ((cfgAt baseB 0#64).getD mappedCfg).nTFault = mappedCfg.nTFault := by
  decide +kernel

theorem baseB_cfg : cfgAt baseB 0#64 = some mappedCfg := by
  obtain ⟨some_, k0, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21⟩ := baseB_cfg_all
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp some_
  have hd : (cfgAt baseB 0#64).getD mappedCfg = c := by rw [hc]; rfl
  have e : (cfgAt baseB 0#64).getD mappedCfg = mappedCfg := cfg_ext (regIdx_inj k0) (tgIdx_inj k1) k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 k15 k16 k17 k18 k19 k20 k21
  rw [hc, ← hd, e]

/-- All control-register agreements at once: one kernel evaluation of `baseB`. -/
private theorem baseB_ctrl_all :
    baseB.regs.FeatureImpl = st.regs.FeatureImpl ∧
    Register.MIDR_EL1.get baseB.regs = Register.MIDR_EL1.get st.regs ∧
    Register.REVIDR_EL1.get baseB.regs = Register.REVIDR_EL1.get st.regs ∧
    Register.__max_implemented_sveveclen.get baseB.regs = Register.__max_implemented_sveveclen.get st.regs ∧
    Register.__max_implemented_smeveclen.get baseB.regs = Register.__max_implemented_smeveclen.get st.regs ∧
    Register.__supported_pa_size.get baseB.regs = Register.__supported_pa_size.get st.regs ∧
    Register.NUM_PMU_COUNTERS.get baseB.regs = Register.NUM_PMU_COUNTERS.get st.regs ∧
    Register.NUM_BREAKPOINTS.get baseB.regs = Register.NUM_BREAKPOINTS.get st.regs ∧
    Register.NUM_WATCHPOINTS.get baseB.regs = Register.NUM_WATCHPOINTS.get st.regs ∧
    Register.__num_ctx_breakpoints.get baseB.regs = Register.__num_ctx_breakpoints.get st.regs ∧
    Register.DCZID_EL0.get baseB.regs = Register.DCZID_EL0.get st.regs ∧
    Register.HCR_EL2.get baseB.regs = Register.HCR_EL2.get st.regs ∧
    Register.TCR_EL2.get baseB.regs = Register.TCR_EL2.get st.regs ∧
    Register.SCTLR_EL2.get baseB.regs = Register.SCTLR_EL2.get st.regs ∧
    Register.MAIR_EL1.get baseB.regs = Register.MAIR_EL1.get st.regs ∧
    Register.MAIR_EL2.get baseB.regs = Register.MAIR_EL2.get st.regs ∧
    Register.MAIR_EL3.get baseB.regs = Register.MAIR_EL3.get st.regs ∧
    Register.SCR_EL3.get baseB.regs = Register.SCR_EL3.get st.regs ∧
    Register.__tlb_enabled.get baseB.regs = Register.__tlb_enabled.get st.regs ∧
    baseB.regs.gpr[1]? = st.regs.gpr[1]? ∧
    baseB.regs.PSTATE.BTYPE = st.regs.PSTATE.BTYPE := by
  decide +kernel

private theorem baseB_ctrl : ReleaseCtrlEq st.regs baseB.regs :=
  let ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := baseB_ctrl_all
  ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩

private theorem secNS {x : SecurityState} (h : (match x with | .SS_NonSecure => true | _ => false) = true) :
    x = .SS_NonSecure := by
  cases x <;> simp_all

theorem baseB_misc : baseB.regs.PSTATE.BTYPE = 0#2 ∧ baseB.regs.gpr[1]? = some 0#64 ∧
    Mem.tmeFlag baseB.regs = false ∧ Mem.security0 baseB.regs = SecurityState.SS_NonSecure ∧ baseB.regs.PSTATE.EL = 0#2 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, secNS (by decide +kernel), by decide +kernel⟩


/-! The states of the LDXP program up to the monitor set. -/

open IsaWitness.Std.Kit.Closure IsaWitness.Std.Kit.Closure.CS in
theorem decS_facts : decS.mem = st.mem ∧ decS.choiceState = st.choiceState := by
  obtain ⟨d, v, inputs⟩ := st_inputs
  have entry := (cyclePreFetchReady_iff st).1 (d.prefetch inputs)
  have pendSt : pend = st := cycleDraws_state (cycleDraws_of_reachesPending reaches)
  rw [← pendSt] at entry
  have same := takePending_false_same entry.1.user.aarch64 pending_eq
  obtain ⟨r1, _⟩ := takePending_false_ready entry.1 entry.2 pending_eq
  have csChecked : checked.choiceState = pend.choiceState := by
    have k := (csKeep_iff _).1 (CsAuto.ArmFull.Functions.TakePendingInterrupts (allPendingClasses request)) pend
    rw [pending_eq] at k
    exact k
  have preEq := CyclePrefix.userPrefix_state r1.cycle.edesrZero prefix_eq
  obtain ⟨r2, _⟩ := CyclePrefix.userPrefix_ready r1 (takePending_false_ready entry.1 entry.2 pending_eq).2 prefix_eq
  have fatEq := addr_eq
  rw [userFetchAddr_run pre r2.user.aarch64] at fatEq
  have fatSt := (EStateM.Result.ok.inj fatEq).2
  have csFetch : fetchedS.choiceState = fat.choiceState := by
    have k := (csKeep_iff _).1 (CsAuto.ArmFull.Functions.__FetchInstr fat.regs._PC) fat
    rw [decoder_named.1] at k
    exact k
  obtain ⟨_, memF, readyF⟩ := fetched_facts
  obtain ⟨t, m, _, memT, csT, _⟩ := book_userMid fetchedS .__A64 word readyF
  rw [decoder_named.2.1] at m
  obtain ⟨-, rfl⟩ := EStateM.Result.ok.inj m
  refine ⟨by rw [memT, memF]; exact fat_ready.2.2, ?_⟩
  rw [csT, csFetch, ← fatSt, preEq]
  change checked.choiceState = st.choiceState
  rw [csChecked, pendSt]

theorem skip_fields (ks : List Nat) (s : State) : (skipState ks s).regs = s.regs ∧ (skipState ks s).mem = s.mem ∧
    (skipState ks s).tags = s.tags ∧ (skipState ks s).events = s.events ∧
    (skipState ks s).choiceState = s.choiceState := by
  induction ks generalizing s with
  | nil => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | cons k ks ih => exact ih (bumpState k s)

noncomputable def D1 : State := {decS with regs := Register.SEE.set LDXP.form.seeIndex decS.regs}
noncomputable def Ys : State := bumpState 4434 (bumpState 4433 (bumpState 1197 D1))
noncomputable def Xs : State := skipState (Mem.accSites Ys.regs) (bumpState 769 Ys)
noncomputable def Ms : State := Mem.ExclusiveMonitor.monitorSetState Xs

theorem Xs_regs : Xs.regs = D1.regs := (skip_fields _ _).1
theorem Ms_regs : Ms.regs = MR := by
  show Register.__ExclusiveMonitorSet.set true Xs.regs = MR
  rw [Xs_regs]; rfl
theorem Ms_mem : Ms.mem = st.mem :=
  ((skip_fields _ _).2.1 : Xs.mem = D1.mem).trans decS_facts.1

theorem Ms_ready : StepReady Ms := by
  have r1 : CycleExecReady D1 := cycleExecReady_see decS _ decoder_named.2.2.1
  have same : IsaWitness.Std.Exception.Drive.Same D1 Xs := ⟨Xs_regs, (skip_fields _ _).2.1, (skip_fields _ _).2.2.1, (skip_fields _ _).2.2.2.1⟩
  have r2 : StepReady Xs := stepReady_of_same same r1.1
  have w : W bookkeepingReg Ms.regs Xs = Ms := by
    unfold W
    rw [show bookkeepingReg.set Ms.regs Xs.regs = Ms.regs from book_exmon Xs.regs]
    rfl
  rw [← w]
  exact stepReady_bookkeeping _ _ r2

theorem Ms_scope : InScope Ms 0#64 (Mem.ExclusiveMonitor.monitorAccess .MemOp_LOAD Ms) mappedCfg := by
  have ctrl : ReleaseCtrlEq st.regs Ms.regs := by rw [Ms_regs, ← baseB_regs]; exact baseB_ctrl
  obtain ⟨matched, sample, host, _⟩ := gb10_vhe_state_inputs (s := st) st_regs
  have gcs : Gb10ScrGcsEnRes0 st := (gb10ScrGcsEnRes0_iff _).2
    (st_regs.symm ▸ (gb10ScrGcsEnRes0_iff _).1 (gb10ScrGcsEnRes0_vheWitness (-1)))
  obtain ⟨m', s', h', c', g'⟩ := ReleaseCtrlEq.inputs ctrl Ms_ready matched sample host gcs
  have d := gb10_discharges_release_L1 m' s' h' c' g'
  have tlb : Register.__tlb_enabled.get Ms.regs = false := by rw [ctrl.tlb]; decide +kernel
  obtain ⟨v, walk, derived⟩ := d.lowerWalk 0#64 tlb rfl
  have cfgM : cfgAt Ms 0#64 = some mappedCfg := by
    rw [cfgAt_regs_only baseB Ms 0#64 (by rw [Ms_regs, baseB_regs])]; exact baseB_cfg
  have config := Option.some.inj (derived.symm.trans cfgM)
  have misc := baseB_misc
  rw [baseB_regs, ← Ms_regs] at misc
  obtain ⟨_, _, tme, sec, el⟩ := misc
  have user : ReleaseUserDescriptor (Mem.ExclusiveMonitor.monitorAccess .MemOp_LOAD Ms) :=
    ⟨el, sec, .inl rfl, ⟨tme, rfl, rfl, rfl, rfl, rfl⟩⟩
  have memOfM : memOf Ms = memOf st := by
    funext a; change Ms.mem.getD a 0#8 = st.mem.getD a 0#8; rw [Ms_mem]
  have reads : (translate mappedCfg (memOf Ms) (accessOf (Mem.ExclusiveMonitor.monitorAccess .MemOp_LOAD Ms) true)
      0#64).reads = [0, 0x1000] := by
    rw [memOfM]
    change (translate mappedCfg (memOf (ReleaseFixture.MappedInstruction.state word)) (accessOf scopeAcc true)
      0#64).reads = _
    exact ReleaseFixture.MappedInstruction.dataReads word
  have bytes : ReleaseDescriptorBytes Ms 0#64 mappedCfg (accessOf (Mem.ExclusiveMonitor.monitorAccess .MemOp_LOAD Ms) true) := by
    intro a hmem i hi
    rw [reads, ← mapped_reads] at hmem
    obtain ⟨old, win⟩ := gb10_inScope_mapped.descMem a hmem i hi
    rw [Ms_mem]
    exact ⟨Mem.Store.foldl_insert_isSome (ReleaseFixture.MappedInstruction.cells word) Prod.fst Prod.snd mappedState.mem _ old, win⟩
  have bytes' : ReleaseDescriptorBytes Ms 0#64 (v.config Ms)
      (accessOf (Mem.ExclusiveMonitor.monitorAccess .MemOp_LOAD Ms) true) := by rw [config]; exact bytes
  have scope := d.access walk user bytes'
  rw [config] at scope
  exact scope


/-! The LDXP run at the decoder state, and the cycle. -/

theorem overlap_draw : (Undef.range 0 2).run (nextLabel 1197 D1) (bumpState 1197 D1) = .ok 2 (bumpState 1197 D1) := by
  have cs : (bumpState 1197 D1).choiceState = st.choiceState := decS_facts.2
  show (Undef.range 0 2).run (.occ 1197 (D1.choiceOcc.getD 1197 0)) (bumpState 1197 D1) = _
  generalize D1.choiceOcc.getD 1197 0 = n
  generalize bumpState 1197 D1 = t at cs ⊢
  cases t
  simp only at cs
  subst cs
  rfl

theorem setx_Xs : ∃ t evs, AArch64_SetExclusiveMonitors 0#64 16 Xs = .ok () t ∧
    t.events.toList = Xs.events.toList ++ evs ∧ evs ≠ [] := by
  apply setExclusive_ok Xs 0#64 mappedCfg Ms_scope Ms_ready.user.securityEncoding (by decide)
  have memOfM : memOf Ms = memOf st := by
    funext a; change Ms.mem.getD a 0#8 = st.mem.getD a 0#8; rw [Ms_mem]
  show (translate mappedCfg (memOf Ms) (accessOf (Mem.ExclusiveMonitor.monitorAccess .MemOp_LOAD Ms) true) 0#64).reads ≠ []
  rw [memOfM]
  change (translate mappedCfg (memOf (ReleaseFixture.MappedInstruction.state word)) (accessOf scopeAcc true)
    0#64).reads ≠ []
  rw [ReleaseFixture.MappedInstruction.dataReads word]
  simp

theorem decode_assert {real : Type} [SailReal real] :
    ∃ T, (__DecodeExecute (real := real) .__A64 word : SailM Unit) decS =
      .error (.Assertion ModelDefect.ldxpOverlap128.msg) T ∧ Leak.EventsPrefix Xs T ∧ Leak.eventDelta Xs T ≠ [] := by
  obtain ⟨t, evs, ht, hev, hne⟩ := setx_Xs
  have bti : featureAt decS.regs .FEAT_BTI = true → btiFault (bumpState 1197 D1) = false := by
    intro _
    have h : (bumpState 1197 D1).regs.PSTATE.BTYPE = 0#2 := by
      have := baseB_misc.1; rw [baseB_regs] at this; exact this
    simp [btiFault, h]
  have x1 : Forms.AddSubShift.rd64 1#5 D1.regs = 0#64 := by
    have := baseB_misc.2.1; rw [baseB_regs] at this
    have h : D1.regs.gpr[1]? = some 0#64 := this
    simp only [Forms.AddSubShift.rd64]
    rw [if_neg (by decide), show (1#5 : BitVec 5).toNat = 1 from rfl, h]
    rfl
  have hrun := ldxp_overlap_run (featureAt decS.regs .FEAT_BTI) D1 overlap_draw bti x1 t ht
  have dec : (__DecodeA64 (real := real) (BitVec.toNat decS.regs._PC) word : SailM Unit) decS =
      .error (.Assertion ModelDefect.ldxpOverlap128.msg) t := by
    rw [show word = LDXP.encode ⟨1#1, 0#5, 1#5, 0#5⟩ from rfl]
    rw [LDXP.decode_eq (featureAt decS.regs .FEAT_BTI) real ⟨1#1, 0#5, 1#5, 0#5⟩ _ decS decoder_named.2.2.2.2 rfl]
    simp only [BtiStep.decodePrefix, Prog.run_setRegs, BtiStep.run_bumps]
    exact hrun
  refine ⟨t, ?_, ⟨evs, hev⟩, ?_⟩
  · rw [Decode.decodeExecute_eq_of_noSee word decS decoder_named.2.2.1.1.off (by rw [dec]; trivial), dec]
  · rw [Leak.eventDelta_of_append hev]; exact hne

theorem fat_events : fat.events = st.events := by
  obtain ⟨d, v, inputs⟩ := st_inputs
  have entry := (cyclePreFetchReady_iff st).1 (d.prefetch inputs)
  have pendSt : pend = st := cycleDraws_state (cycleDraws_of_reachesPending reaches)
  rw [← pendSt] at entry
  have same := takePending_false_same entry.1.user.aarch64 pending_eq
  obtain ⟨r1, s1⟩ := takePending_false_ready entry.1 entry.2 pending_eq
  have preEq := CyclePrefix.userPrefix_state r1.cycle.edesrZero prefix_eq
  obtain ⟨r2, _⟩ := CyclePrefix.userPrefix_ready r1 s1 prefix_eq
  have fatEq := addr_eq
  rw [userFetchAddr_run pre r2.user.aarch64] at fatEq
  rw [← (EStateM.Result.ok.inj fatEq).2]
  change pre.events = st.events
  rw [preEq, ← pendSt]
  exact same.2.2.2

theorem events_to_Xs : Leak.EventsPrefix st Xs := by
  have k := IsaWitness.Std.Leak.MaintenanceAuto.ArmFull.Functions.__FetchInstr fat.regs._PC
  unfold IsaWitness.Std.Leak.MaintFreeRun at k
  obtain ⟨δ, hδ, _⟩ := k fat
  rw [decoder_named.1] at hδ
  obtain ⟨_, _, readyF⟩ := fetched_facts
  obtain ⟨t, m, _, _, _, evT⟩ := book_userMid fetchedS .__A64 word readyF
  rw [decoder_named.2.1] at m
  obtain ⟨-, rfl⟩ := EStateM.Result.ok.inj m
  refine ⟨δ, ?_⟩
  have xs : Xs.events = decS.events := (skip_fields _ _).2.2.2.1
  rw [xs, evT]
  change fetchedS.events.toList = st.events.toList ++ δ
  rw [← fat_events]
  exact hδ

theorem rawError_seed {real : Type} [SailReal real] :
    ∃ t, (__TopLevel (real := real) () : SailM Unit) st = .error (.Assertion ModelDefect.ldxpOverlap128.msg) t ∧
      Leak.eventDelta st t ≠ [] := by
  obtain ⟨d, v, inputs⟩ := st_inputs
  have entry := (cyclePreFetchReady_iff st).1 (d.prefetch inputs)
  obtain ⟨request', pending', checked', drawn', pre', fetched', hdraw, hpend, hpre, hfetch, htop⟩ :=
    topLevel_of_cycleA64Word (real := real) entry.1.off (cycle_word decoder_named.1)
  have hd := cycleDraws_of_reachesPending reaches
  rw [hd] at hdraw
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj hdraw
  rw [pending_eq] at hpend
  obtain ⟨-, rfl⟩ := EStateM.Result.ok.inj hpend
  rw [prefix_eq] at hpre
  obtain ⟨rfl, rfl⟩ := EStateM.Result.ok.inj hpre
  have hf : ((userFetchAddr >>= __FetchInstr) : SailM (__InstrEnc × BitVec 32)) pre = .ok (.__A64, word) fetchedS := by
    simp only [bind, EStateM.bind, addr_eq]; exact decoder_named.1
  rw [hf] at hfetch
  obtain ⟨-, rfl⟩ := EStateM.Result.ok.inj hfetch
  have pendSt : pend = st := cycleDraws_state hd
  rw [← pendSt] at entry
  obtain ⟨r1, _⟩ := takePending_false_ready entry.1 entry.2 pending_eq
  obtain ⟨T, dec, pfx, delta⟩ := decode_assert (real := real)
  refine ⟨T, ?_, ?_⟩
  · rw [htop r1.btt]; exact topLevel_assert word drawn fetchedS decS T _ decoder_named.2.1 dec
  · rw [Leak.EventsPrefix.eventDelta_append events_to_Xs pfx]
    intro h
    exact delta (List.append_eq_nil_iff.mp h).2

theorem see_set_self (r : Regs) (v : Int) (h : Register.SEE.get r = v) : Register.SEE.set v r = r := by
  subst h
  cases r
  simp only [Register.SEE, Regs.ref_Int]
  congr 1
  funext i
  simp only [RegMap.set]
  split <;> (try subst_vars) <;> rfl

theorem reset_st : resetSeeState st = st := by
  rw [resetSeeState_eq]
  have h : Register.SEE.get st.regs = seeResetValue := by rw [seeResetValue_eq]; decide +kernel
  rw [see_set_self st.regs _ h]

/-- The corrected-edge companion (pipeline): the same seed under the per-instruction SEE reset. -/
theorem rawError_seed_corrected {real : Type} [SailReal real] :
    ∃ t, correctedTopLevel (real := real) st = .error (.Assertion ModelDefect.ldxpOverlap128.msg) t ∧
      Leak.eventDelta st t ≠ [] := by
  rw [correctedTopLevel_eq, reset_st]
  exact rawError_seed

theorem rawErrorFixture {real : Type} [SailReal real] :
    ∃ (s t : State) (e : _), s.regs.PSTATE.EL = 0#2 ∧ s.regs.PSTATE.nRW = 0#1 ∧
      (__TopLevel (real := real) () : SailM Unit) s = .error e t ∧
      (∀ u, e ≠ .User (.Error_ExceptionTaken u)) ∧ Leak.eventDelta s t ≠ [] := by
  obtain ⟨t, top, delta⟩ := rawError_seed (real := real)
  have el : st.regs.PSTATE.EL = 0#2 := by decide +kernel
  have nrw : st.regs.PSTATE.nRW = 0#1 := by decide +kernel
  have notTaken : ∀ u, (Error.Assertion ModelDefect.ldxpOverlap128.msg : Sail.Error exception) ≠
      .User (.Error_ExceptionTaken u) := fun _ h => nomatch h
  exact ⟨st, t, Error.Assertion ModelDefect.ldxpOverlap128.msg, el, nrw, top, notTaken, delta⟩

end RawErrorFixture
end IsaWitness.Chip.GB10
