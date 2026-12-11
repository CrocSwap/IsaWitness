/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Outcome
public import IsaWitness.Std.Cycle.Proof.PilotC3
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Outcome
import all IsaWitness.Std.Cycle.Proof.PilotC3
import all IsaWitness.Std.UserView.Entry.Internal.CycleInterruptNoME
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Arch.Exception.Internal.RdFrames
import all IsaWitness.Std.Arch.Exception.Internal.PcValue
import all IsaWitness.Std.Arch.Exception.Internal.SpsrValues
import all IsaWitness.Std.Arch.Exception.Internal.ReadsExist
import IsaWitness.Std.Arch.Exception.Internal.RestoreAlg

/-!
# S3 Combined Amendment: Exception Branch Satisfiability Witnesses

Proves non-vacuous satisfiability of the signed `CycleExc` / `CycleOutcome` / `S3Conclusion`
exception branches:
1. `s3_exc_async_sat`: pending physical IRQ from a concrete EL0 state (`witStateIrqS3`),
   producing `S3Conclusion` via `CycleOutcome.exc .irq` (async interrupt branch of `CycleExc`).
-/

public section

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Cycle IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.UserView

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

private def witIrqS3Feats : Vector Bool 259 :=
  Vector.ofFn (fun i : Fin 259 =>
    witIrqFeats[i] || i.val == Sail.Int.toNatChecked (num_of_Feature .FEAT_LSE2))

private noncomputable def witRegsIrqS3 : Regs :=
  { witRegsIrq with FeatureImpl := witIrqS3Feats }

private noncomputable def witStateIrqS3 : State :=
  { witStateIrq with regs := witRegsIrqS3, mem := witMemFault }

private theorem witRegsIrqS3_feat_ne (f : Feature)
    (hf : Sail.Int.toNatChecked (num_of_Feature f) < 259)
    (hne : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_LSE2)) :
    featureAt witRegsIrqS3 f = featureAt witRegsIrq f := by
  change witIrqS3Feats[Sail.Int.toNatChecked (num_of_Feature f)]! =
    witIrqFeats[Sail.Int.toNatChecked (num_of_Feature f)]!
  rw [getElem!_pos witIrqS3Feats _ hf, getElem!_pos witIrqFeats _ hf]
  simp only [witIrqS3Feats, Vector.getElem_ofFn]
  have hbeq : (Sail.Int.toNatChecked (num_of_Feature f) == Sail.Int.toNatChecked (num_of_Feature .FEAT_LSE2)) = false :=
    beq_false_of_ne hne
  simp [hbeq]

private theorem witRegsIrqS3_feat_lse2 : featureAt witRegsIrqS3 .FEAT_LSE2 = true := by
  change witIrqS3Feats[Sail.Int.toNatChecked (num_of_Feature .FEAT_LSE2)]! = true
  rw [getElem!_pos witIrqS3Feats _ (by decide)]
  decide

private theorem witRegsIrqS3_feat_ras : featureAt witRegsIrqS3 .FEAT_RAS = true := by
  rw [witRegsIrqS3_feat_ne _ (by decide) (by decide)]
  exact witRegsIrq_feat_ras

private theorem witRegsIrqS3_feat_aa64el0 : featureAt witRegsIrqS3 .FEAT_AA64EL0 = true := by
  rw [witRegsIrqS3_feat_ne _ (by decide) (by decide), witRegsIrq_feat_ne _ (by decide) (by decide)]
  exact witRegs_feat_aa64el0

private theorem witRegsIrqS3_feat_aa64el3 : featureAt witRegsIrqS3 .FEAT_AA64EL3 = true := by
  rw [witRegsIrqS3_feat_ne _ (by decide) (by decide), witRegsIrq_feat_ne _ (by decide) (by decide)]
  exact witRegs_feat_aa64el3

private theorem witRegsIrqS3_haveEL3 : Regime.haveEL witRegsIrqS3 EL3 = true := by
  unfold Regime.haveEL
  simp [EL3, EL0, EL1, EL2, witRegsIrqS3_feat_aa64el3]

private theorem witRegsIrqS3_feat_false (f : Feature)
    (hf : Sail.Int.toNatChecked (num_of_Feature f) < 259)
    (h0 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL0))
    (h1 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL1))
    (h3 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL3))
    (hr : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_RAS))
    (hl : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_LSE2))
    (he : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_E0PD) := by decide) :
    featureAt witRegsIrqS3 f = false := by
  rw [witRegsIrqS3_feat_ne f hf hl, witRegsIrq_feat_ne f hf hr]
  exact witRegs_feat_false f hf h0 h1 h3 hl hr he

private theorem witRegsIrqS3_census : CensusReady witRegsIrqS3 := by
  have hDbg89 : featureAt witRegsIrqS3 .FEAT_Debugv8p9 = false :=
    witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hA32_1 : featureAt witRegsIrqS3 .FEAT_AA32EL1 = false :=
    witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMTE2 : featureAt witRegsIrqS3 .FEAT_MTE2 = false :=
    witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBRBE : featureAt witRegsIrqS3 .FEAT_BRBE = false :=
    witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRME : featureAt witRegsIrqS3 .FEAT_RME = false :=
    witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hD128 : featureAt witRegsIrqS3 .FEAT_D128 = false :=
    witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMTE4 : featureAt witRegsIrqS3 .FEAT_MTE4 = false :=
    witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlim : debugCountLimit witRegsIrqS3 = 16 := by simp [debugCountLimit, hDbg89, hA32_1]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨Or.inr ⟨by decide +kernel, by rw [hlim]; decide +kernel⟩,
            Or.inr ⟨by decide +kernel, by rw [hlim]; decide +kernel⟩,
            Or.inr ⟨by decide +kernel, by decide +kernel⟩⟩
  · decide +kernel
  · decide +kernel
  · refine ⟨by decide +kernel, fun h => by rw [hMTE2] at h; cases h⟩
  · intro h; rw [hBRBE] at h; cases h
  · intro h; rw [hRME] at h; cases h
  · refine ⟨⟨(fun h => by rw [hD128] at h; cases h), (fun h => by rw [hMTE4] at h; cases h)⟩, ?_,
            (fun h => by rw [hRME] at h; cases h), (fun h => by rw [hRME] at h; cases h)⟩
    intro i hi
    have hm1 : Register.MAIR_EL1.get witRegsIrqS3 = 0xFF#64 := by decide +kernel
    have hm2 : Register.MAIR_EL2.get witRegsIrqS3 = 0#64 := by decide +kernel
    have hm3 : Register.MAIR_EL3.get witRegsIrqS3 = 0#64 := by decide +kernel
    rw [hm1, hm2, hm3]
    have hok0 : MairByteOk witRegsIrqS3 0#8 := by unfold MairByteOk; decide +kernel
    have hokFF : MairByteOk witRegsIrqS3 0xFF#8 := by unfold MairByteOk; decide +kernel
    have h0 : ∀ j < 8, mairByte 0#64 j = 0#8 := by
      intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    have hFF : mairByte 0xFF#64 i = if i = 0 then 0xFF#8 else 0#8 := by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    rw [h0 i hi, hFF]
    split <;> exact ⟨‹_›, hok0, hok0⟩

private theorem witRegsIrqS3_kernelCfg : KernelMaintainedCfg witRegsIrqS3 := by
  refine ⟨?_, Or.inr (by decide +kernel), witRegsIrqS3_census.encoding.mairEncodings, by unfold EL0E0pd1 EL0E0pd1Of; decide +kernel⟩
  intro a ha
  simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

private theorem witRegsIrqS3_implParams : ImplementationParametersWellFormed witRegsIrqS3 := by
  have hfa : featureAt witRegsIrqS3 .FEAT_SME_FA64 = false :=
    witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, ValidImplementedVectorLength, hfa]
  decide +kernel

private theorem witRegsIrqS3_secEnc : SecurityEncodingValid witRegsIrqS3 := by
  have hRME : featureAt witRegsIrqS3 .FEAT_RME = false :=
    witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [SecurityEncodingValid, hRME]

private theorem witStateIrqS3_speOff :
    Debug.Answers (StatisticalProfilingEnabled ()) witStateIrqS3 false := by
  intro t same
  have hr : t.regs = witRegsIrqS3 := same.1
  have hSPE : featureAt t.regs .FEAT_SPE = false := by
    rw [hr]; exact witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let start := bumpState 591 (bumpState 590 t)
  have hHsp : HaveStatisticalProfiling () start = .ok false start := by
    unfold HaveStatisticalProfiling
    simp [start, bumpState, hSPE]
  obtain ⟨v, hd⟩ := drawSecurity_ok (nextLabel 591 (bumpState 590 t)) start
  refine ⟨start, ?_, rfl, rfl, rfl, rfl⟩
  unfold StatisticalProfilingEnabled StatisticalProfilingEnabled__1
  simp only [bind, EStateM.bind, occLabel_run, PreSail.readReg_apply,
    PreSail.undefined_bitvector_at, PreSail.chooseAt,
    get, getThe, MonadStateOf.get, EStateM.get, pure, EStateM.pure, sail_ite_apply]
  simp only [start, bumpState] at hd hHsp ⊢
  simp only [hd, hHsp]
  rfl

private theorem witStateIrqS3_debugOff : Debug.Off witStateIrqS3 where
  mdscr := ⟨by decide +kernel, by decide +kernel⟩
  noHalt := {
    edscr := ⟨_, Debug.edscr_answers _, by decide +kernel, by decide +kernel, Or.inr (by decide +kernel)⟩
    edeccr := by
      have h := Debug.edeccr_answers witStateIrqS3
      rwa [show BitVec.slice (Register.OSECCR_EL1.get witStateIrqS3.regs) 0 32 = 0#32 by decide +kernel] at h
    edecr := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ }
  speOff := witStateIrqS3_speOff
  speIdle := rfl
  brbeOff := Debug.branchRecordAllowed_el0 _ rfl
    (witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    witRegsIrqS3_haveEL3
    (by decide +kernel)

private theorem witStateIrqS3_userReadyCycle : UserReadyCycle witStateIrqS3 where
  el0 := rfl
  aarch64 := rfl
  aa64el0 := witRegsIrqS3_feat_aa64el0
  noAArch32Above := ⟨witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                     witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                     witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  implementationParameters := witRegsIrqS3_implParams
  securityEncoding := witRegsIrqS3_secEnc
  census := witRegsIrqS3_census
  seeClean := by decide
  noTx := Or.inl (witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  cfg := {
    software := witRegsIrqS3_kernelCfg
    debugOff := witStateIrqS3_debugOff
    catchQuiet := by
      change (witRegsIrqS3.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
      decide +kernel
    cycleReady := ⟨by decide +kernel, by decide +kernel⟩
  }

private theorem witRegsIrqS3_intCfg : CycleInterruptEntryConfig witRegsIrqS3 :=
  ⟨Exception.EntryLivenessConfig.intro
     witRegsIrqS3_feat_aa64el0
     (witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     witStateIrqS3_userReadyCycle.noAArch32Above
     (witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     witRegsIrqS3_implParams,
   witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   witRegsIrqS3_feat_ras⟩

private theorem witIrqS3_memPremises : Mem.Store.MemPremises witStateIrqS3 where
  lse2 := witRegsIrqS3_feat_lse2
  noMTE2 := witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  noAlignCheck := by decide +kernel

private theorem witIrqS3Acc_isSome : (UserView.ifetchAcc witStateIrqS3).isSome = true := by
  decide +kernel

private noncomputable def witIrqS3Acc : AccessDescriptor :=
  (UserView.ifetchAcc witStateIrqS3).get witIrqS3Acc_isSome

private theorem witIrqS3Acc_eq : UserView.ifetchAcc witStateIrqS3 = some witIrqS3Acc := by
  simp [witIrqS3Acc]

private theorem witIrqS3Cfg_isSome : (Translate.cfgAt witStateIrqS3 0x4000#64).isSome = true := by
  decide +kernel

private noncomputable def witIrqS3Cfg : Translate.Cfg :=
  (Translate.cfgAt witStateIrqS3 0x4000#64).get witIrqS3Cfg_isSome

private theorem witIrqS3Cfg_eq : Translate.cfgAt witStateIrqS3 0x4000#64 = some witIrqS3Cfg :=
  (Option.some_get _).symm

private theorem witIrqS3Access : Translate.accessOf witIrqS3Acc true = UserView.fetchAccess := by
  obtain ⟨_, _, _, rfl, _, access, _, _⟩ := ifetchAcc_run witIrqS3Acc_eq
  exact access

private theorem witIrqS3Reads :
    (Translate.translate witIrqS3Cfg (Translate.memOf witStateIrqS3)
      (Translate.accessOf witIrqS3Acc true) 0x4000#64).reads = [0] := by
  have hmem : Translate.memOf witStateIrqS3 = fun a => (lookupEntries faultEntries a).getD 0#8 :=
    memOf_witFault
  rw [witIrqS3Access, hmem]
  decide +kernel

private theorem witIrqS3_inScope :
    Translate.InScope witStateIrqS3 0x4000#64 witIrqS3Acc witIrqS3Cfg where
  cfg := witIrqS3Cfg_eq
  el0 := by decide +kernel
  nonsecure := Option.some.inj (eq_of_isSomeNS (by decide +kernel))
  kind := by
    have fetch := congrArg Access.fetch witIrqS3Access
    change (witIrqS3Acc.acctype == .AccessType_IFETCH) = true at fetch
    cases kind : witIrqS3Acc.acctype
    all_goals first
      | exact Or.inr (Or.inl rfl)
      | (rw [kind] at fetch; cases fetch)
  plain := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := witRegsIrqS3_feat_aa64el0
  noA32 := witStateIrqS3_userReadyCycle.noAArch32Above
  curSS := by
    have ns : witIrqS3Acc.ss = .SS_NonSecure :=
      Option.some.inj (eq_of_isSomeNS (by decide +kernel))
    rw [ns]
    exact eq_of_isSomeNS (by decide +kernel)
  noSPE := rfl
  debugQuiet := ⟨⟨true, by decide +kernel, Or.inr (by decide +kernel)⟩, by decide +kernel⟩
  descMem := by
    intro a ha i hi
    rw [witIrqS3Reads] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      refine ⟨?_, by decide +kernel, by decide +kernel⟩
      show ((insertEntries faultEntries ∅).get? _).isSome = true
      rw [insertEntries_get?_empty]
      decide

private theorem witIrqS3_allFaults :
    ∀ alt ∈ (Translate.translate witIrqS3Cfg (Translate.memOf witStateIrqS3)
        (Translate.accessOf witIrqS3Acc true) witStateIrqS3.regs._PC).alts,
      alt.outcome = .fault .translation 0 := by
  have hmem : Translate.memOf witStateIrqS3 = fun a => (lookupEntries faultEntries a).getD 0#8 :=
    memOf_witFault
  rw [hmem, witIrqS3Access]
  let isT0 : Translate.Alt → Bool := fun alt => match alt.outcome with
    | .fault .translation 0 => true
    | _ => false
  have hall : (Translate.translate witIrqS3Cfg (fun a => (lookupEntries faultEntries a).getD 0#8)
      UserView.fetchAccess 0x4000#64).alts.all isT0 = true := by
    decide +kernel
  intro alt hmemAlt
  have h := List.all_eq_true.mp hall alt hmemAlt
  cases ho : alt.outcome with
  | ok pa attrs ng gp => simp [isT0, ho] at h
  | fault k l =>
    cases k <;> simp [isT0, ho] at h
    cases l
    · rfl
    · simp at h

private theorem restore_edscr_not_mem (fp : Footprint)
    (hnot : Loc.bBitVec_32 ._EDSCR ∉ fp) (r1 r2 : Regs) :
    (Footprint.restore fp r1 r2).bank_BitVec_32 ._EDSCR = r2.bank_BitVec_32 ._EDSCR := by
  induction fp generalizing r2 with
  | nil => rfl
  | cons l ls ih =>
    have h1 : l ≠ Loc.bBitVec_32 ._EDSCR := fun h => hnot (h ▸ List.mem_cons_self ..)
    have h2 : Loc.bBitVec_32 ._EDSCR ∉ ls := fun h => hnot (List.mem_cons_of_mem _ h)
    change (Footprint.restore ls r1 (l.copy r1 r2)).bank_BitVec_32 ._EDSCR = r2.bank_BitVec_32 ._EDSCR
    rw [ih h2]
    cases l with
    | bBitVec_32 j =>
      have hne : j ≠ ._EDSCR := fun h => h1 (congrArg Loc.bBitVec_32 h)
      simp [Loc.copy, RegMap.set, hne.symm]
    | field f => cases f <;> rfl
    | pstate p => cases p <;> rfl
    | _ => rfl

private theorem entryQ_reads_irq_of_same {q : Exception.EntryQ} {rec : ExceptionRecord}
    {s entry : State}
    (hrec : rec.exceptype = .Exception_IRQ) (ha64 : s.regs.PSTATE.nRW = 0#1)
    (hsame : entry.regs = s.regs)
    (hreads : q.Reads 1#2 rec 0x80 entry) :
    q.Reads 1#2 rec 0x80 s := by
  obtain ⟨hpsr, hbti, hpan, huao, hssbs, hmte, hgcs, hsctlr, hvbar, hnv2, _, hpc, hnva, hlo, hexl, hnmi, hpanSet⟩ := hreads
  have hfeat : ∀ (fn : Unit → SailM Bool) (ft : Feature),
      (∀ st, fn () st = .ok (featureAt st.regs ft) st) →
      ∀ b, Exception.Query (fn ()) entry b → Exception.Query (fn ()) s b := by
    intro fn ft hrun b hq
    unfold Exception.Query at hq ⊢
    rw [hrun] at hq ⊢
    have hfi : s.regs.FeatureImpl = entry.regs.FeatureImpl := by rw [hsame]
    have hval : featureAt entry.regs ft = b := (EStateM.Result.ok.inj hq).1
    rw [show featureAt s.regs ft = featureAt entry.regs ft by simp [featureAt, hfi], hval]
  have hpsrS : Exception.Query (GetPSRFromPSTATE .AArch64_NonDebugState 64) s q.psr :=
    Exception.savedPsr_query_congr entry s (by rw [hsame]) (by rw [hsame]) ha64 hpsr
  have hsctlrS : Exception.QueryD (SCTLR_read 1#2) s q.sctlr := by
    obtain ⟨t, ht, _⟩ := hsctlr
    have h1 := Exception.sctlr_entry_run 1#2 entry (by decide)
    have h2 := Exception.sctlr_entry_run 1#2 s (by decide)
    rw [h1] at ht; injection ht with hval _
    have hval' : Exception.entrySctlr 1#2 s.regs = q.sctlr := by
      rw [← hsame, hval]
    exact ⟨bumpState 667 s, by rw [← hval']; exact h2, rfl, rfl, rfl, rfl⟩
  have hvbarS : Exception.QueryD (VBAR_read 1#2) s q.vbar := by
    obtain ⟨t, ht, _⟩ := hvbar
    have h64 : s.regs.bank_BitVec_64 .VBAR_EL1 = entry.regs.bank_BitVec_64 .VBAR_EL1 := by rw [hsame]
    have hrun : ∀ st : State, VBAR_read 1#2 st = .ok (st.regs.bank_BitVec_64 .VBAR_EL1) (bumpState 706 st) := by
      intro st; unfold VBAR_read
      simp only [EL1, beq_self_eq_true, ite_true, Bind.bind, EStateM.bind, occLabel_run,
        PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get, get, getThe, MonadStateOf.get,
        PreSail.readReg_apply, Register.VBAR_EL1, Regs.ref_BitVec_64, pure, EStateM.pure, bumpState]
    rw [hrun entry] at ht; injection ht with hval _
    exact ⟨bumpState 706 s, by rw [← hval, ← h64]; exact hrun s, rfl, rfl, rfl, rfl⟩
  have hrep : Exception.reports rec = false := by unfold Exception.reports; rw [hrec]; rfl
  have hcfgEq : Exception.cfg entry = Exception.cfg s := by unfold Exception.cfg; rw [hsame]
  have hcfgView : Exception.cfg (Exception.entryView 1#2 entry) = Exception.cfg (Exception.entryView 1#2 s) := by
    unfold Exception.cfg Exception.entryView; rw [hsame]
  have hpcS : Exception.QueryD (AArch64_BranchAddr (Exception.vectorAddr q 1#2 s.regs.PSTATE 0x80) 1#2)
      (Exception.entryView 1#2 s) q.pc := by
    have hp : s.regs.PSTATE = entry.regs.PSTATE := by rw [hsame]
    rw [hp]
    obtain ⟨t, ht, _⟩ := hpc
    have hba : Exception.baR (Exception.entryView 1#2 entry) = Exception.baR (Exception.entryView 1#2 s) := by
      unfold Exception.baR Exception.entryView; rw [hsame]
    exact Exception.queryD_transfer _ (Exception.branchAddr_rmte _ 1#2) (Exception.entryView 1#2 entry)
      (Exception.entryView 1#2 s) q.pc t (Exception.branchAddr_congr _ 1#2 (by decide) _ _ hba) ht
  unfold Exception.EntryQ.Reads
  refine ⟨hpsrS,
    hfeat HaveBTIExt .FEAT_BTI (fun st => by rw [HaveBTIExt, feature_run]) _ hbti,
    hfeat HavePANExt .FEAT_PAN (fun st => by rw [HavePANExt, feature_run]) _ hpan,
    hfeat HaveUAOExt .FEAT_UAO (fun st => by rw [HaveUAOExt, feature_run]) _ huao,
    hfeat HaveSSBSExt .FEAT_SSBS (fun st => by rw [HaveSSBSExt, feature_run]) _ hssbs,
    hfeat HaveMTEExt .FEAT_MTE (fun st => by rw [HaveMTEExt, feature_run]) _ hmte,
    hfeat HaveGCS .FEAT_GCS (fun st => by rw [HaveGCS, feature_run]) _ hgcs,
    hsctlrS, hvbarS,
    hfeat HaveNV2Ext .FEAT_NV2 (fun st => by rw [HaveNV2Ext, feature_run]) _ hnv2,
    (fun hr => by rw [hrep] at hr; cases hr),
    hpcS,
    (by obtain ⟨t, ht, _⟩ := hnva; exact Exception.nva_queryD 1#2 entry s hcfgEq q.nvAdj t ht),
    (fun hlt => by obtain ⟨t, ht, _⟩ := hlo (by rw [hsame]; exact hlt); exact Exception.lo32_queryD 1#2 entry s hcfgEq q.lower32 t ht),
    (fun hgc heq => by obtain ⟨t, ht, _⟩ := hexl hgc (by rw [hsame]; exact heq); exact Exception.exl_queryD entry s hcfgEq q.exlocken t ht),
    (by obtain ⟨t, ht, _⟩ := hnmi; exact Exception.nmi_queryD 1#2 _ _ hcfgView q.nmi t ht),
    (by obtain ⟨t, ht, _⟩ := hpanSet; exact Exception.pan_queryD _ _ hcfgView q.panSet t ht)⟩


private def edscrProj (s : State) : BitVec 32 := s.regs.bank_BitVec_32 ._EDSCR

private theorem edscrProj_of_restore {α : Type} {fp : Footprint} {act : SailM α}
    (hnot : Loc.bBitVec_32 ._EDSCR ∉ fp)
    (h : IsaWitness.Std.Kit.Core.ObservationFrame.Preserves (fun s : State => fp.restore default s.regs) act) :
    IsaWitness.Std.Kit.Core.ObservationFrame.Preserves edscrProj act := by
  intro s
  have h1 := congrArg (fun r : Regs => r.bank_BitVec_32 ._EDSCR) (h s)
  rw [restore_edscr_not_mem _ hnot, restore_edscr_not_mem _ hnot] at h1
  exact h1


private theorem restore_featureImpl (fp : Footprint) (hnot : Loc.field .FeatureImpl ∉ fp) (D r : Regs) :
    (fp.restore D r).FeatureImpl = r.FeatureImpl := by
  induction fp generalizing r with
  | nil => rfl
  | cons l ls ih =>
    have hne : l ≠ Loc.field .FeatureImpl := fun h => hnot (h ▸ List.mem_cons_self)
    have hnot' : Loc.field .FeatureImpl ∉ ls := fun h => hnot (List.mem_cons_of_mem l h)
    simp only [Footprint.restore, List.foldl_cons]
    change (Footprint.restore ls D (l.copy D r)).FeatureImpl = r.FeatureImpl
    rw [ih hnot']
    cases l with
    | field f => cases f <;> first | rfl | exact absurd rfl hne
    | pstate p => cases p <;> rfl
    | _ => rfl

private theorem sctlr_read_preserves_regs (el : BitVec 2) :
    IsaWitness.Std.Kit.Core.ObservationFrame.Preserves (fun s : State => s.regs) (SCTLR_read el) := by
  intro s; unfold SCTLR_read
  by_cases h1 : el = 1#2
  · subst h1; rfl
  · by_cases h2 : el = 2#2
    · subst h2; rfl
    · by_cases h3 : el = 3#2
      · subst h3; rfl
      · simp [h1, h2, h3, EL1, EL2, EL3, Unreachable, assert, PreSail.assert, Bind.bind, EStateM.bind,
          pure, EStateM.pure, occLabel_run, PreSail.undefined_bitvector_at, PreSail.chooseAt,
          throw, throwThe, MonadExceptOf.throw, EStateM.throw, bumpState,
          EStateM.get, get, getThe, MonadStateOf.get, IsaWitness.Std.Kit.Core.ObservationFrame.stateOf]

private theorem sctlrCurrent_preserves_regs :
    IsaWitness.Std.Kit.Core.ObservationFrame.Preserves (fun s : State => s.regs) (SCTLR_read__1 ()) := by
  unfold SCTLR_read__1 S1TranslationRegime__1
  exact IsaWitness.Std.Kit.Core.ObservationFrame.bind_preserves _ _ _
    (IsaWitness.Std.Kit.Core.ObservationFrame.bind_preserves _ _ _ (fun _ => rfl) fun p =>
      Exception.Iesb.s1Regime_regs p.EL)
    sctlr_read_preserves_regs

private theorem branchTo_exc_edscr_noSpe (target : BitVec 64) {a b : State}
    (hnoSpe : featureAt a.regs .FEAT_SPE = false)
    (hrun : BranchTo target .BranchType_EXCEPTION false a = .ok () b) :
    edscrProj b = edscrProj a := by
  have l32 : (BitVec.length target == 32) = false := rfl
  have l64 : (BitVec.length target == 64) = true := rfl
  have hb : (BranchType.BranchType_EXCEPTION == BranchType.BranchType_DIR ||
      (BranchType.BranchType_EXCEPTION == BranchType.BranchType_INDIR ||
        (BranchType.BranchType_EXCEPTION == BranchType.BranchType_DIRCALL ||
          (BranchType.BranchType_EXCEPTION == BranchType.BranchType_INDCALL ||
            BranchType.BranchType_EXCEPTION == BranchType.BranchType_RET)))) = false := by decide
  unfold BranchTo at hrun
  simp only [Sail.BitVec.length, l32, l64, hb, Bool.and_false, Bool.false_eq_true, ite_false, ite_true,
    pure_bind, bind_assoc] at hrun
  obtain ⟨_, u0, hu0, hrun⟩ := Exception.bind_ok hrun
  have h0 : u0.regs.bank_BitVec_32 ._EDSCR = a.regs.bank_BitVec_32 ._EDSCR ∧ u0.regs.FeatureImpl = a.regs.FeatureImpl := by
    unfold Hint_Branch at hu0; simp only [PreSail.writeReg_apply] at hu0
    injection hu0 with _ h; subst h; exact ⟨rfl, rfl⟩
  obtain ⟨_, u0b, hu0b, hrun⟩ := Exception.bind_ok hrun
  have h0b : u0b.regs = u0.regs := by
    have hr := Exception.usingAArch32_stateOf u0; rw [hu0b] at hr; exact congrArg SequentialState.regs hr
  obtain ⟨_, u1, hu1, hrun⟩ := Exception.bind_ok hrun
  have h1 : u1.regs = u0b.regs := by
    simp only [assert, PreSail.assert] at hu1; split at hu1
    · simp only [pure, EStateM.pure] at hu1; injection hu1 with _ h; rw [← h]
    · simp only [throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hu1; cases hu1
  obtain ⟨p2, u2, hu2, hrun⟩ := Exception.bind_ok hrun
  have h2 : u2.regs = u1.regs := by
    simp only [PreSail.readReg_apply] at hu2; injection hu2 with _ h; rw [← h]
  obtain ⟨_, u3, hu3, hrun⟩ := Exception.bind_ok hrun
  have h3 : u3.regs = u2.regs := by
    have hr := Exception.branchAddr_rmte (Sail.BitVec.extractLsb target 63 0) p2.EL u2
    rw [hu3] at hr; exact congrArg Prod.fst hr
  obtain ⟨_, u4, hu4, hrun⟩ := Exception.bind_ok hrun
  have h4 : u4.regs = u3.regs := by
    rw [HaveBRBExt, Exception.isFeatureImplemented_run] at hu4; injection hu4 with _ h; rw [← h]
  obtain ⟨bSpe, u5, hu5, hrun⟩ := Exception.bind_ok hrun
  have h5 : bSpe = false ∧ u5.regs = u4.regs := by
    rw [HaveStatisticalProfiling, Exception.isFeatureImplemented_run] at hu5
    have hns : featureAt u4.regs .FEAT_SPE = false := by
      unfold featureAt; rw [h4, h3, h2, h1, h0b, h0.2]; exact hnoSpe
    rw [hns] at hu5; injection hu5 with hb hu; exact ⟨hb.symm, congrArg SequentialState.regs hu.symm⟩
  rw [h5.1] at hrun
  simp only [Bool.false_eq_true, ite_false] at hrun
  obtain ⟨_, u6, hu6, hrun⟩ := Exception.bind_ok hrun
  have h6 : u6.regs.bank_BitVec_32 ._EDSCR = u5.regs.bank_BitVec_32 ._EDSCR := by
    simp only [PreSail.writeReg_apply] at hu6; injection hu6 with _ h; subst h; rfl
  simp only [PreSail.writeReg_apply] at hrun
  injection hrun with _ hbEq; subst hbEq
  unfold edscrProj; change u6.regs.bank_BitVec_32 ._EDSCR = _
  rw [h6, h5.2, h4, h3, h2, h1, h0b, h0.1]

private theorem post5_edscr_noSpe (el : BitVec 2) (r : ExceptionRecord) (ret : BitVec 64)
    (off vo : Int) (spsr : BitVec 64) {a b : State}
    (hnoSpe : featureAt a.regs .FEAT_SPE = false)
    (hrun : Exception.post5 el r ret off false false vo spsr a = .ok () b) :
    edscrProj b = edscrProj a := by
  rw [Exception.post5_split, Exception.p5R_split] at hrun
  let P : State → BitVec 32 × Vector Bool 259 := fun s => (s.regs.bank_BitVec_32 ._EDSCR, s.regs.FeatureImpl)
  have hstep : ∀ {α : Type} (act : SailM α) {s1 s2 : State} {v : α},
      IsaWitness.Std.Kit.Core.ObservationFrame.Preserves P act →
      act s1 = .ok v s2 → P s2 = P s1 := by
    intro α act s1 s2 v hp hok; have h := hp s1; rw [hok] at h; exact h
  have hp_p5A : IsaWitness.Std.Kit.Core.ObservationFrame.Preserves P Exception.p5A := by
    intro s; rfl
  have hp_nmi : IsaWitness.Std.Kit.Core.ObservationFrame.Preserves P (Exception.nmiCond el) :=
    fun s => congrArg (fun r : Regs => (r.bank_BitVec_32 ._EDSCR, r.FeatureImpl)) (congrArg Prod.fst (Exception.nmi_rmte el s))
  have hp_p5N : ∀ b, IsaWitness.Std.Kit.Core.ObservationFrame.Preserves P (Exception.p5N b) := by
    intro b; cases b
    · intro s; rfl
    · unfold Exception.p5N; simp only [ite_true]
      refine IsaWitness.Std.Kit.Core.ObservationFrame.bind_preserves P _ _ (fun _ => rfl) fun _ =>
        IsaWitness.Std.Kit.Core.ObservationFrame.bind_preserves P _ _
          (fun s => congrArg (fun r : Regs => (r.bank_BitVec_32 ._EDSCR, r.FeatureImpl)) (sctlrCurrent_preserves_regs s))
          fun _ _ => rfl
  have hp_p5M : IsaWitness.Std.Kit.Core.ObservationFrame.Preserves P (Exception.p5M false) := by
    unfold Exception.p5M
    simp only [Bool.false_eq_true, ite_false, Bind.bind]
    repeat' first
      | with_reducible refine IsaWitness.Std.Kit.Core.ObservationFrame.bind_preserves P _ _ ?_ ?_
      | solve | intro s; with_reducible rfl
      | intro value
    all_goals rfl
  have hp_pan : IsaWitness.Std.Kit.Core.ObservationFrame.Preserves P Exception.panCond :=
    fun s => congrArg (fun r : Regs => (r.bank_BitVec_32 ._EDSCR, r.FeatureImpl)) (congrArg Prod.fst (Exception.pan_rmte s))
  have hp_p5P : ∀ c, IsaWitness.Std.Kit.Core.ObservationFrame.Preserves P (Exception.p5P c) := by
    intro c; cases c <;> intro s <;> rfl
  have hp_tail : IsaWitness.Std.Kit.Core.ObservationFrame.Preserves P Exception.pstateTail := by
    unfold Exception.pstateTail
    simp only [Bind.bind, HaveUAOExt, HaveBTIExt, HaveSSBSExt, HaveMTEExt]
    repeat' first
      | with_reducible refine IsaWitness.Std.Kit.Core.ObservationFrame.bind_preserves P _ _ ?_ ?_
      | with_reducible refine IsaWitness.Std.Kit.Core.ObservationFrame.ite_preserves P _ _ _ ?_ ?_
      | with_reducible exact fun s => by simp [Exception.isFeatureImplemented_run]
      | solve | intro s; exact congrArg (fun r : Regs => (r.bank_BitVec_32 ._EDSCR, r.FeatureImpl)) (sctlrCurrent_preserves_regs s)
      | solve | intro s; with_reducible rfl
      | intro value
    all_goals rfl
  obtain ⟨_, u1, h1, hrun⟩ := Exception.bind_ok hrun
  obtain ⟨b1, u2, h2, hrun⟩ := Exception.bind_ok hrun
  obtain ⟨_, u3, h3, hrun⟩ := Exception.bind_ok hrun
  obtain ⟨_, u4, h4, hrun⟩ := Exception.bind_ok hrun
  obtain ⟨c1, u5, h5, hrun⟩ := Exception.bind_ok hrun
  obtain ⟨_, u6, h6, hrun⟩ := Exception.bind_ok hrun
  obtain ⟨_, u7, h7, hrun⟩ := Exception.bind_ok hrun
  have hP7 : P u7 = P a :=
    (hstep _ hp_tail h7).trans ((hstep _ (hp_p5P c1) h6).trans ((hstep _ hp_pan h5).trans
      ((hstep _ hp_p5M h4).trans ((hstep _ (hp_p5N b1) h3).trans ((hstep _ hp_nmi h2).trans (hstep _ hp_p5A h1))))))
  have hP7' := Prod.mk.inj hP7
  unfold Exception.vecTail at hrun
  obtain ⟨vbar, u8, h8, h9⟩ := Exception.bind_ok hrun
  have hu8 : u8.regs = u7.regs := by
    have hr := Exception.Iesb.vbarCurrent_regs u7; rw [h8] at hr; exact hr
  have hbr := branchTo_exc_edscr_noSpe _ (by unfold featureAt; rw [hu8, hP7'.2]; exact hnoSpe) h9
  rw [hbr]; unfold edscrProj; rw [hu8, hP7'.1]

private theorem takeException_irq_edscr_noBrbeSpe
    (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (rec : ExceptionRecord) (hirq : rec.exceptype = .Exception_IRQ)
    (ret : BitVec 64) (off : Int) (s t : State)
    (hc : Exception.Iesb.EntryCtx el s) (hq : Exception.CatchQuiet s)
    (hnoBrbe : featureAt s.regs .FEAT_BRBE = false)
    (hnoSpe : featureAt s.regs .FEAT_SPE = false)
    (hrun : AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t) :
    edscrProj t = edscrProj s := by
  have hne0 : el ≠ 0#2 := by rcases hel with rfl | rfl <;> decide
  have hnot_sve : Loc.bBitVec_32 ._EDSCR ∉ Exception.sveFp := by decide
  have hnot_save : Loc.bBitVec_32 ._EDSCR ∉ Exception.saveFootprint el := by rcases hel with rfl | rfl <;> decide
  obtain ⟨s2, u, w, hr, hm, hs, same⟩ :=
    Exception.Iesb.takeException_segment el rec ret off s t hc hq (.Error_ExceptionTaken ()) hrun
  have path : Exception.EntrySeg2 el rec ret off s (.Error_ExceptionTaken ()) w := ⟨s2, u, hr, hm, hs⟩
  obtain ⟨s2', u', vo, u3, spsr, u3', rec', u4, u5, u6, hs2', hu', hu3, hu3', hrec', h4, h5, h6, hw6, -, -⟩ :=
    Exception.takeException_cuts_of_segment el rec ret off s hc hq (.Error_ExceptionTaken ()) w path
  have hrecEq : rec' = rec := by
    rw [hrec']; unfold Exception.entryExc
    have hne3 : (el == 3#2) = false := by rcases hel with rfl | rfl <;> rfl
    simp only [hne3, Bool.and_false, Bool.false_eq_true, ite_false]
  rw [hrecEq] at h4 h5 h6
  have htregs : t.regs = u6.regs := (congrArg Prod.fst same).trans hw6
  have hed3 : u3'.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR ∧ u3'.regs.FeatureImpl = s.regs.FeatureImpl := by
    have h1 := edscrProj_of_restore hnot_sve (Exception.mz_sve el) s2'
    rw [hu'] at h1
    have hfeat : u'.regs.FeatureImpl = s2'.regs.FeatureImpl := by
      have hf := congrArg (fun r : Regs => r.FeatureImpl) (Exception.mz_sve el s2')
      rw [hu'] at hf
      have hf' := hf; simp only [IsaWitness.Std.Kit.Core.ObservationFrame.stateOf] at hf'; rwa [restore_featureImpl _ (by first | decide | (rcases hel with rfl | rfl <;> decide)), restore_featureImpl _ (by first | decide | (rcases hel with rfl | rfl <;> decide))] at hf'
    have h1' : u'.regs.bank_BitVec_32 ._EDSCR = s2'.regs.bank_BitVec_32 ._EDSCR := h1
    have h2 : s2'.regs = s.regs := hs2'
    have h3 : u3.regs = u'.regs := by
      have hv := Exception.voBlock_regs el off u'; rw [hu3] at hv; exact hv
    have h4' : u3'.regs = u3.regs := by
      have hs := Exception.spsrBlock_regs el rec u3; rw [hu3'] at hs; exact hs
    exact ⟨by rw [h4', h3, h1', h2], by rw [h4', h3, hfeat, h2]⟩
  rw [Exception.seg4pre_split] at h4
  obtain ⟨_, u4a, hrp, hbr⟩ := Exception.bind_ok h4
  have hu4a : u4a = u3' := by
    unfold Exception.seg4rep at hrp
    have hcond : (!((rec.exceptype == .Exception_IRQ) || (rec.exceptype == .Exception_FIQ))) = false := by
      rw [hirq]; rfl
    rw [hcond] at hrp
    simp only [Bool.false_eq_true, ite_false, pure, EStateM.pure] at hrp
    injection hrp with _ h; exact h.symm
  rw [hu4a] at hbr
  have hu4 : u4 = u3' := by
    unfold Exception.seg4brbe at hbr
    simp only [Bind.bind, EStateM.bind, HaveBRBExt, Exception.isFeatureImplemented_run] at hbr
    have hnb : featureAt u3'.regs .FEAT_BRBE = false := by
      unfold featureAt; rw [hed3.2]; exact hnoBrbe
    rw [hnb] at hbr
    simp only [Bool.false_eq_true, ite_false, pure, EStateM.pure] at hbr
    injection hbr with _ h; exact h.symm
  rw [hu4] at h5
  have h5ed : edscrProj u5 = edscrProj u3' := by
    have hp := edscrProj_of_restore hnot_save (Exception.head5_save el hne0 rec ret off false vo spsr) u3'
    rw [h5] at hp; exact hp
  have h5feat : u5.regs.FeatureImpl = u3'.regs.FeatureImpl := by
    have hf := congrArg (fun r : Regs => r.FeatureImpl) (Exception.head5_save el hne0 rec ret off false vo spsr u3')
    rw [h5] at hf
    have hf' := hf; simp only [IsaWitness.Std.Kit.Core.ObservationFrame.stateOf] at hf'; rwa [restore_featureImpl _ (by first | decide | (rcases hel with rfl | rfl <;> decide)), restore_featureImpl _ (by first | decide | (rcases hel with rfl | rfl <;> decide))] at hf'
  have h6ed := post5_edscr_noSpe el rec ret off vo spsr
    (by unfold featureAt; rw [h5feat, hed3.2]; exact hnoSpe) h6
  change t.regs.bank_BitVec_32 ._EDSCR = s.regs.bank_BitVec_32 ._EDSCR
  rw [htregs]
  exact h6ed.trans (h5ed.trans hed3.1)

/-- Satisfiability witness for the async-interrupt branch of signed S3 (`CycleExc` / `CycleOutcome` /
`S3Conclusion`) on a concrete EL0 state (`witStateIrqS3`) for every `InventoryWitnesses`. -/
theorem s3_exc_async_sat (real : Type) [SailReal real] [SailReal.Laws real]
    (inv : InventoryWitnesses) :
    ∃ (s : State) (c : Translate.Cfg) (acc : AccessDescriptor),
      UserReadyCycle s ∧
      s.regs.PSTATE.SS = 0#1 ∧
      UserView.ifetchAcc s = some acc ∧
      FetchTranslationOutcome s s.regs._PC c acc ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          ∀ f, classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) = some f →
            (inv f).isSome) ∧
      (∀ alt ∈ (Translate.translate c (Translate.memOf s) (Translate.accessOf acc true) s.regs._PC).alts,
        ∀ pa a g p, alt.outcome = .ok pa a g p →
          classifyForm (readWordLE (Translate.applyUpdate c.ee s.mem alt.update) pa) ≠ none) ∧
      S3Conclusion real inv s c acc ∧
      ∃ t, (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
        CycleExc real inv s t .irq := by
  have htr : FetchTranslationOutcome witStateIrqS3 witStateIrqS3.regs._PC witIrqS3Cfg witIrqS3Acc :=
    .fault .translation 0 witIrqS3_inScope witIrqS3_memPremises witIrqS3_allFaults
  have hvac1 : ∀ alt ∈ (Translate.translate witIrqS3Cfg (Translate.memOf witStateIrqS3)
      (Translate.accessOf witIrqS3Acc true) witStateIrqS3.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        ∀ f, classifyForm (readWordLE (Translate.applyUpdate witIrqS3Cfg.ee witStateIrqS3.mem alt.update) pa) = some f →
          (inv f).isSome := by
    intro alt halt pa a g p hok
    have hf := witIrqS3_allFaults alt halt
    rw [hf] at hok; cases hok
  have hvac2 : ∀ alt ∈ (Translate.translate witIrqS3Cfg (Translate.memOf witStateIrqS3)
      (Translate.accessOf witIrqS3Acc true) witStateIrqS3.regs._PC).alts,
      ∀ pa a g p, alt.outcome = .ok pa a g p →
        classifyForm (readWordLE (Translate.applyUpdate witIrqS3Cfg.ee witStateIrqS3.mem alt.update) pa) ≠ none := by
    intro alt halt pa a g p hok
    have hf := witIrqS3_allFaults alt halt
    rw [hf] at hok; cases hok
  let s := witStateIrqS3
  have hready := witStateIrqS3_userReadyCycle
  have hintCfg := witRegsIrqS3_intCfg
  have hUser : Debug.UserCtx s := {
    el0 := hready.el0, aarch64 := hready.aarch64, aa64el0 := hready.aa64el0,
    noAArch32Above := hready.noAArch32Above, securityEncoding := hready.securityEncoding,
    pmuCounters := hready.census.pmuCounters
  }
  have hGicIsSome : (Register.__GIC_Pending.get s.regs).isSome = true := rfl
  obtain ⟨entryCfg, noNmi, noTme, _⟩ := hintCfg
  have noRme : featureAt s.regs .FEAT_RME = false := entryCfg.2.2.2.2.1
  have hDrawsEx : ∃ req s0, cycleDraws s = .ok req s0 ∧ req.take_IRQ = true ∧ Exception.Drive.Same s s0 := by
    unfold cycleDraws undefined_InterruptReq
    simp only [bind, EStateM.bind, PreSail.undefined_bool_at, PreSail.chooseAt,
      EStateM.get, get, getThe, MonadStateOf.get, halted_run, pure, EStateM.pure]
    exact ⟨_, _, rfl, rfl, ⟨rfl, rfl, rfl, rfl⟩⟩
  obtain ⟨req, s0, hDraws, hReqIrq, hSame0⟩ := hDrawsEx
  have hSameB0 : ∃ before, Exception.Drive.Same s0 before ∧
      TakePendingInterrupts req s0 =
        (Exception.ordinaryInterruptCaller .Exception_IRQ false req.iesb_req >>= fun _ => pure true) before := by
    have hUser0 := Exception.userCtx_congr hUser hSame0.1
    have hA64 : ∀ t, Exception.Drive.Same s0 t → Exception.Drive.Keeps (UsingAArch32 ()) t false := fun t same =>
      ⟨t, Exception.usingAArch32_false t (same.1 ▸ hUser0.aarch64) (by rw [same.1, hUser0.aa64el0]; rfl),
        rfl, rfl, rfl, rfl⟩
    have hTme : ∀ t, Exception.Drive.Same s0 t → Exception.Drive.Keeps (HaveTME ()) t false := fun t same => by
      have q : HaveTME () t = .ok (featureAt t.regs .FEAT_TME) t := by rw [HaveTME, feature_run]
      rw [show featureAt t.regs .FEAT_TME = false from same.1 ▸ hSame0.1 ▸ noTme] at q
      exact ⟨t, q, rfl, rfl, rfl, rfl⟩
    have hVirt : ∀ t mask, Exception.Drive.Same s0 t → Exception.Drive.Keeps (AArch64_PendingUnmaskedVirtualInterrupts mask) t (false, false, false) := by
      intro t mask same
      obtain ⟨v, out, hrun, frame, se, irq, fiq⟩ :=
        Exception.virtualSurveyGuards t mask (same.1 ▸ hUser0.el0) (same.1 ▸ hUser0.noAArch32Above.2.2)
          (same.1 ▸ hSame0.1 ▸ noNmi)
      have hv1 : v.1 = false := by
        cases h : v.1
        · rfl
        · have hg := (se h).2.2; rw [same.1, hSame0.1] at hg; exact absurd hg (by decide)
      have hv2 : v.2.1 = false := by
        cases h : v.2.1
        · rfl
        · have hg := (irq h).2.2; rw [same.1, hSame0.1] at hg; exact absurd hg (by decide)
      have hv3 : v.2.2 = false := by
        cases h : v.2.2
        · rfl
        · have hg := (fiq h).2.2; rw [same.1, hSame0.1] at hg; exact absurd hg (by decide)
      have hveq : v = (false, false, false) := Prod.ext hv1 (Prod.ext hv2 hv3)
      rw [hveq] at hrun
      exact ⟨out, hrun, frame.1, frame.2.1, frame.2.2.1, frame.2.2.2⟩
    have hPhys : ∀ t, Exception.Drive.Same s0 t →
        Exception.Drive.Keeps (AArch64_PendingUnmaskedPhysicalInterrupts
          (t.regs.PSTATE.A +++ (t.regs.PSTATE.I +++ t.regs.PSTATE.F))) t (false, true, false) := by
      intro t same
      obtain ⟨out, hrun, hsame⟩ := pendPhys_irq_true t (t.regs.PSTATE.A +++ (t.regs.PSTATE.I +++ t.regs.PSTATE.F))
        (same.1 ▸ hUser0.el0) (same.1 ▸ hSame0.1 ▸ noNmi) (by rw [same.1, hSame0.1]; decide) (by rw [same.1, hSame0.1]; exact hGicIsSome)
      exact ⟨out, hrun, hsame.1, hsame.2.1, hsame.2.2.1, hsame.2.2.2⟩
    suffices H : Exception.LeadFrom s0 (TakePendingInterrupts req) s0
        (fun x => x = (Exception.ordinaryInterruptCaller .Exception_IRQ false req.iesb_req >>= fun _ => pure true)) by
      obtain ⟨sel, before, hsel, hsb, heq⟩ := H (Exception.same_refl' s0)
      subst hsel; exact ⟨before, hsb, heq⟩
    unfold TakePendingInterrupts
    repeat (refine Exception.leadFrom_bind (fun _ => Exception.draw_keeps _ _) fun _ _ => ?_)
    refine Exception.leadFrom_bindv (fun e => hA64 _ e) fun _ => ?_
    simp only [Bool.false_eq_true, ↓reduceIte]
    repeat (refine Exception.leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
    refine Exception.leadFrom_bindv (fun e => hVirt _ _ e) fun _ => ?_
    refine Exception.leadFrom_bindv (v := s0.regs.PSTATE) (fun e => ⟨_, e.1 ▸ rfl, rfl, rfl, rfl, rfl⟩) fun _ => ?_
    refine Exception.leadFrom_bindv (v := s0.regs.PSTATE) (fun e => ⟨_, e.1 ▸ rfl, rfl, rfl, rfl, rfl⟩) fun _ => ?_
    refine Exception.leadFrom_bindv (v := s0.regs.PSTATE) (fun e => ⟨_, e.1 ▸ rfl, rfl, rfl, rfl, rfl⟩) fun _ => ?_
    refine Exception.leadFrom_bindv (fun e => by
      simpa only [e.1] using hPhys _ e) fun _ => ?_
    simp only [hReqIrq, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_or, Bool.or_false, ite_self, bind_assoc]
    refine Exception.leadFrom_bindv (fun e => hTme _ e) fun _ => ?_
    simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
    exact Exception.leadFrom_refl rfl
  obtain ⟨before, hSameB0, hTakeEq⟩ := hSameB0
  have hSameB : Exception.Drive.Same s before := Exception.same_trans' hSame0 hSameB0
  have hUserB := Exception.userCtx_congr hUser hSameB.1
  obtain ⟨entry, el, rec, hSameEB, hTarget, hEl12, hRecKind, hPaL, hRoute⟩ :=
    physicalIRQCut_el12 before hUserB.el0 hUserB.noAArch32Above.2.2 (by rw [hSameB.1]; decide)
  have hSameE : Exception.Drive.Same s entry := Exception.same_trans' hSameB hSameEB
  have hEl1 : el = 1#2 := by
    rcases hEl12 with rfl | rfl
    · rfl
    · have h2 := hTarget.2.2 rfl
      have hno2 : featureAt entry.regs .FEAT_AA64EL2 = false := by
        rw [hSameE.1]; exact witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hno2a : featureAt entry.regs .FEAT_AA32EL2 = false := by
        rw [hSameE.1]; exact witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      unfold Regime.el2Enabled Regime.haveEL at h2
      simp [EL2, EL0, EL1, hno2, hno2a] at h2
  subst hEl1
  have hHaltedE : haltedAt entry.regs = false := hSameE.1 ▸ haltedAt_of_off hready.cfg.debugOff
  have hCtxE : Exception.Iesb.EntryCtx 1#2 entry :=
    IsaWitness.Std.UserView.Decode.exceptionEntry_ctx_of_available entry entry (Exception.same_refl' entry)
      (Exception.userCtx_congr hUser hSameE.1) hHaltedE (hSameE.1 ▸ noRme) (hSameE.1 ▸ noTme)
      1#2 hTarget.1 hTarget.2.1 hTarget.2.2
  have hQuietE : Exception.CatchQuiet entry := by
    unfold Exception.CatchQuiet; rw [hSameE.1]; exact hready.cfg.catchQuiet
  have hCfgE : Exception.EntryLivenessConfig entry.regs := hSameE.1 ▸ entryCfg
  have hKindL : Exception.EntryLivenessKind rec.exceptype := by
    rw [hRecKind]; exact (Exception.entryLivenessKind_iff _).2 (by simp)
  have hLenL : Exception.EntryReportReadsLength rec.exceptype → entry.regs.__ThisInstrEnc ≠ .__T16 := by
    rw [hRecKind, Exception.entryReportReadsLength_iff]; simp
  obtain ⟨t, hTaken⟩ := Exception.takeException_el0_taken 1#2 rec before.regs._PC 0x80 entry hCtxE hQuietE
    (by rw [hSameE.1]; exact hready.el0) hCfgE ⟨hKindL, hLenL, hPaL⟩
  have hObs := (Exception.Iesb.takeException_observed 1#2 rec before.regs._PC 0x80 entry hCtxE hQuietE).2
    (.Error_ExceptionTaken ()) t hTaken
  have hPcB : before.regs._PC = s.regs._PC := congrArg Regs._PC hSameB.1
  have hReceiptE : Exception.Iesb.Receipt Exception.Iesb.entrySub 1#2 rec s.regs._PC 0x80 entry t := by
    have hr := hObs.2; rwa [hPcB] at hr
  have hReceiptS : Exception.Iesb.Receipt Exception.Iesb.entrySub 1#2 rec s.regs._PC 0x80 s t := by
    obtain ⟨q, d, hq, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hReceiptE
    exact ⟨q, d, entryQ_reads_irq_of_same hRecKind hready.aarch64 hSameE.1 hq, h1, h2,
      (by rw [← hSameE.1]; exact h3), h4, h5,
      (by rw [← hSameE.1]; exact h6),
      (h7.trans hSameE.2.1),
      (h8.trans hSameE.2.2.1)⟩
  have hTakeTaken : TakePendingInterrupts req s0 = .error (.User (.Error_ExceptionTaken ())) t := by
    rw [hTakeEq]
    have hOrd : Exception.ordinaryInterruptCaller .Exception_IRQ false req.iesb_req before =
        AArch64_TakeException 1#2 rec before.regs._PC 0x80 entry := hRoute AArch64_TakeException
    simp only [bind, EStateM.bind, hOrd, hTaken]
  have hTop : (__TopLevel (real := real) () : SailM Unit) s = .ok () t := by
    have hEq := UserView.topLevel_userBody (real := real) UserView.cycleSplit UserView.userStep s hready.cfg.debugOff
    rw [hEq]
    simp only [bind, EStateM.bind, hDraws, PreSail.sailTryCatch, sailTryCatch, EStateM.tryCatch, hTakeTaken]
    rfl
  have hElT : t.regs.PSTATE.EL = 1#2 := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := hReceiptS
    simp only [hps, Exception.entryPState, apply_ite ProcState.EL, ite_self]
  have hCls : ExceptionClass.ofException rec.exceptype = .irq := by rw [hRecKind]; rfl
  have hReceiptInt : Exception.Iesb.Receipt
      { Exception.Iesb.entrySub with spe := Exception.Iesb.entrySub.spe ++ interruptEntryFp }
      1#2 rec s.regs._PC 0x80 s t := by
    obtain ⟨q, d, hq, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hReceiptS
    refine ⟨q, d, hq, h1, h2, h3, h4, h5, ?_, h7, h8⟩
    have hfp : Exception.entryFootprint 1#2
        (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++
          (Exception.Iesb.entrySub.spe ++ interruptEntryFp)) =
        Exception.entryFootprint 1#2
          (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++ Exception.Iesb.entrySub.spe) ++
        interruptEntryFp := by
      simp [Exception.entryFootprint, List.append_assoc]
    rw [hfp, Footprint.restore, List.foldl_append]
    change Footprint.restore interruptEntryFp s.regs
      (Footprint.restore (Exception.entryFootprint 1#2
        (Exception.Iesb.entrySub.sve ++ Exception.Iesb.entrySub.brbe ++ Exception.Iesb.entrySub.spe))
        s.regs t.regs) = s.regs
    rw [h6]
    exact Exception.restore_self _ _
  have hExcOut : InterruptOutcome .irq s t := by
    rw [interruptOutcome_iff]
    exact ⟨1#2, rec, s.regs._PC, 0x80, Or.inl rfl, hCls.symm, hElT, hReceiptInt,
      fun hf => by rw [hRecKind] at hf; cases hf⟩
  have hCycleExc : CycleExc real inv s t .irq := by
    rw [cycleExc_iff]; exact Or.inl ⟨Or.inl rfl, hExcOut⟩
  have hEdscr : (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
    have hnoBrbe : featureAt entry.regs .FEAT_BRBE = false :=
      hSameE.1 ▸ witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hnoSpe : featureAt entry.regs .FEAT_SPE = false :=
      hSameE.1 ▸ witRegsIrqS3_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have h1 : t.regs.bank_BitVec_32 ._EDSCR = entry.regs.bank_BitVec_32 ._EDSCR :=
      takeException_irq_edscr_noBrbeSpe 1#2 (Or.inl rfl) rec hRecKind before.regs._PC 0x80 entry t
        hCtxE hQuietE hnoBrbe hnoSpe hTaken
    change (t.regs.bank_BitVec_32 ._EDSCR).extractLsb' 0 6 ∈ _
    rw [h1, hSameE.1]
    decide +kernel
  refine ⟨s, witIrqS3Cfg, witIrqS3Acc,
    witStateIrqS3_userReadyCycle, rfl, witIrqS3Acc_eq, htr, hvac1, hvac2, ?_, t, hTop, hCycleExc⟩
  rw [s3Conclusion_iff]
  exact ⟨(fun err u h => by rw [hTop] at h; cases h),
    ⟨t, hTop, CycleOutcome.exc .irq hCycleExc,
    fun _ => ⟨.irq, hCycleExc, Or.inr (Or.inr (Or.inl rfl))⟩,
    hEdscr⟩⟩


end IsaWitness.Std.Cycle.Proof
end
