/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Proof.S4Fetch
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm

/-!
# Satisfiability witnesses for the S4 fetch branches

Two variants of the pilot reference state of `PilotAddImmSat`: `witStateMis`, with its PC moved
to `0x4002` (not a multiple of four), for `s4_fetchInstr_pcAlignment`; and `witStateIL`, with
`PSTATE.IL = 1`, for `s4_fetchInstr_illegalState`. Readiness facts are the pilot's, read through the
unchanged fields; the IL variant's fetch-scope and word-view facts are recomputed by the kernel.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Forms.AddSubImm

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

@[expose] public section

private noncomputable def witRegsMis : Regs := { witRegs with _PC := 0x4002#64 }

private noncomputable def witStateMis : State := { witState witMemMapped with regs := witRegsMis }

private theorem witStateMis_speOff :
    Debug.Answers (StatisticalProfilingEnabled ()) witStateMis false := by
  intro t same
  have hr : t.regs = witRegsMis := same.1
  have hSPE : featureAt t.regs .FEAT_SPE = false := by
    rw [hr]; exact witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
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

private theorem witStateMis_debugOff : Debug.Off witStateMis where
  mdscr := ⟨witRegs_mdscr_ss, witRegs_mdscr_mde⟩
  noHalt := {
    edscr := ⟨_, Debug.edscr_answers _, witRegs_edscr_hde, witRegs_edscr_tda, Or.inr witRegs_edscr_status⟩
    edeccr := by
      have h := Debug.edeccr_answers witStateMis
      rwa [show BitVec.slice (Register.OSECCR_EL1.get witStateMis.regs) 0 32 = 0#32 from witRegs_oseccr_slice] at h
    edecr := ⟨witRegs_edecr_rce, witRegs_edecr_osuce, witRegs_edecr_ss, witRegs_edecr_pme⟩ }
  speOff := witStateMis_speOff
  speIdle := rfl
  brbeOff := Debug.branchRecordAllowed_el0 _ rfl
    (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    witRegs_haveEL3
    witRegs_mdcr_sbrbe

private theorem witStateMis_cfg : Cycle.Cfg witStateMis where
  software := by
    refine ⟨fun a ha => ?_, witRegs_kernelCfg.edscrNonDebug, witRegs_kernelCfg.mair, witRegs_kernelCfg.e0pd1⟩
    have hold := witRegs_kernelCfg.atoms a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hold
  debugOff := witStateMis_debugOff
  catchQuiet := witRegs_catchQuiet
  cycleReady := ⟨rfl, rfl⟩

private theorem witRegsMis_census : CensusReady witRegsMis where
  debugResources := witRegs_census.debugResources
  pmuCounters := witRegs_census.pmuCounters
  paMax := witRegs_census.paMax
  zeroBlock := witRegs_census.zeroBlock
  brbeRecords := witRegs_census.brbeRecords
  rmeDependencies := witRegs_census.rmeDependencies
  encoding := {
    res0Walk := witRegs_census.encoding.res0Walk
    mairEncodings := witRegs_census.encoding.mairEncodings
    gptConfig := witRegs_census.encoding.gptConfig
    realmEL2 := witRegs_census.encoding.realmEL2 }

private theorem witStateMis_userReadyCycle : UserReadyCycle witStateMis where
  el0 := rfl
  aarch64 := rfl
  aa64el0 := witRegs_feat_aa64el0
  noAArch32Above := ⟨witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                     witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                     witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  implementationParameters := witRegs_implParams
  securityEncoding := witRegs_secEnc
  census := witRegsMis_census
  seeClean := witRegs_seeClean
  noTx := Or.inr rfl
  cfg := witStateMis_cfg

/-- Satisfiability of the full hypothesis set of `s4_fetchInstr_pcAlignment`: a user-ready cycle
state whose PC (`0x4002`) is not a multiple of four, with the synchronous-entry configuration. -/
theorem s4_fetchInstr_pcAlignment_sat :
    ∃ s : State, UserReadyCycle s ∧ s.regs._PC.toNat % 4 ≠ 0 ∧
      UserView.CycleSynchronousEntryConfig s.regs :=
  ⟨witStateMis, witStateMis_userReadyCycle, by decide +kernel, witRegs_syncCfg⟩

/-- The witness state is a genuine instance: the theorem applies to it. -/
example : ∃ (t evState : State) (el : BitVec 2) (rec : ExceptionRecord),
      (__FetchInstr witStateMis.regs._PC : SailM (__InstrEnc × BitVec 32)) witStateMis =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      evState.regs._PC = witStateMis.regs._PC ∧
      evState.regs.PSTATE.EL = 0#2 ∧
      (el = 1#2 ∨ el = 2#2) ∧
      ExceptionClass.ofException rec.exceptype = .alignment ∧
      t.regs.PSTATE.EL = el ∧
      Exception.Iesb.Receipt Exception.Iesb.entrySub el rec witStateMis.regs._PC 0 evState t ∧
      ExceptionReceiptOutcome .alignment evState t :=
  s4_fetchInstr_pcAlignment witStateMis witStateMis_userReadyCycle (by decide +kernel) witRegs_syncCfg

private noncomputable def witRegsIL : Regs :=
  { witRegs with PSTATE := { witRegs.PSTATE with IL := 1#1 } }

private noncomputable def witStateIL : State := { witState witMemMapped with regs := witRegsIL }

private theorem witStateIL_speOff :
    Debug.Answers (StatisticalProfilingEnabled ()) witStateIL false := by
  intro t same
  have hr : t.regs = witRegsIL := same.1
  have hSPE : featureAt t.regs .FEAT_SPE = false := by
    rw [hr]; exact witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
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

private theorem witStateIL_debugOff : Debug.Off witStateIL where
  mdscr := ⟨witRegs_mdscr_ss, witRegs_mdscr_mde⟩
  noHalt := {
    edscr := ⟨_, Debug.edscr_answers _, witRegs_edscr_hde, witRegs_edscr_tda, Or.inr witRegs_edscr_status⟩
    edeccr := by
      have h := Debug.edeccr_answers witStateIL
      rwa [show BitVec.slice (Register.OSECCR_EL1.get witStateIL.regs) 0 32 = 0#32 from witRegs_oseccr_slice] at h
    edecr := ⟨witRegs_edecr_rce, witRegs_edecr_osuce, witRegs_edecr_ss, witRegs_edecr_pme⟩ }
  speOff := witStateIL_speOff
  speIdle := rfl
  brbeOff := Debug.branchRecordAllowed_el0 _ rfl
    (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    witRegs_haveEL3
    witRegs_mdcr_sbrbe

private theorem witStateIL_cfg : Cycle.Cfg witStateIL where
  software := by
    refine ⟨fun a ha => ?_, witRegs_kernelCfg.edscrNonDebug, witRegs_kernelCfg.mair, witRegs_kernelCfg.e0pd1⟩
    have hold := witRegs_kernelCfg.atoms a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hold
  debugOff := witStateIL_debugOff
  catchQuiet := witRegs_catchQuiet
  cycleReady := ⟨rfl, rfl⟩

private theorem witRegsIL_census : CensusReady witRegsIL where
  debugResources := witRegs_census.debugResources
  pmuCounters := witRegs_census.pmuCounters
  paMax := witRegs_census.paMax
  zeroBlock := witRegs_census.zeroBlock
  brbeRecords := witRegs_census.brbeRecords
  rmeDependencies := witRegs_census.rmeDependencies
  encoding := {
    res0Walk := witRegs_census.encoding.res0Walk
    mairEncodings := witRegs_census.encoding.mairEncodings
    gptConfig := witRegs_census.encoding.gptConfig
    realmEL2 := witRegs_census.encoding.realmEL2 }

private theorem witStateIL_userReadyCycle : UserReadyCycle witStateIL where
  el0 := rfl
  aarch64 := rfl
  aa64el0 := witRegs_feat_aa64el0
  noAArch32Above := ⟨witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                     witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                     witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  implementationParameters := witRegs_implParams
  securityEncoding := witRegs_secEnc
  census := witRegsIL_census
  seeClean := witRegs_seeClean
  noTx := Or.inr rfl
  cfg := witStateIL_cfg

private theorem memOf_witIL :
    Translate.memOf witStateIL = fun a => (lookupEntries mappedEntries a).getD 0#8 := by
  funext a
  exact insertEntries_getD mappedEntries a

private theorem witILCfg_isSome : (cfgAt witStateIL 0x4000#64).isSome = true := by
  decide +kernel

private noncomputable def witILCfg : Translate.Cfg :=
  (cfgAt witStateIL 0x4000#64).get witILCfg_isSome

private theorem witILCfg_eq : cfgAt witStateIL 0x4000#64 = some witILCfg :=
  (Option.some_get _).symm

private theorem witILAcc_isSome : (ifetchAcc witStateIL).isSome = true := by
  decide +kernel

private noncomputable def witILAcc : AccessDescriptor :=
  (ifetchAcc witStateIL).get witILAcc_isSome

private theorem witILAcc_eq : ifetchAcc witStateIL = some witILAcc :=
  (Option.some_get _).symm

private theorem witILAccess : accessOf witILAcc true = fetchAccess := by
  obtain ⟨a, _, _, rfl, _, access, _, _⟩ := ifetchAcc_run witILAcc_eq
  exact access

private theorem witILReads :
    (translate witILCfg (memOf witStateIL) (accessOf witILAcc true) 0x4000#64).reads =
      [0, 0x2000] := by
  rw [witILAccess, memOf_witIL]
  decide +kernel

private theorem witIL_inScope :
    InScope witStateIL 0x4000#64 witILAcc witILCfg where
  cfg := witILCfg_eq
  el0 := by decide +kernel
  nonsecure := Option.some.inj (eq_of_isSomeNS (by decide +kernel))
  kind := by
    have fetch := congrArg Access.fetch witILAccess
    change (witILAcc.acctype == .AccessType_IFETCH) = true at fetch
    cases kind : witILAcc.acctype
    all_goals first
      | exact Or.inr (Or.inl rfl)
      | (rw [kind] at fetch; cases fetch)
  plain := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := witRegs_feat_aa64el0
  noA32 := ⟨witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  curSS := by
    have ns : witILAcc.ss = .SS_NonSecure :=
      Option.some.inj (eq_of_isSomeNS (by decide +kernel))
    rw [ns]
    exact eq_of_isSomeNS (by decide +kernel)
  noSPE := rfl
  debugQuiet := ⟨⟨true, by decide +kernel, Or.inr witRegs_mdscr_mde⟩, by decide +kernel⟩
  descMem := by
    intro a ha i hi
    rw [witILReads] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
    · match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        refine ⟨?_, by decide +kernel, by decide +kernel⟩
        show ((insertEntries mappedEntries ∅).get? _).isSome = true
        rw [insertEntries_get?_empty]
        decide

private theorem witIL_fetchByte (k : Nat)
    (hcfg : (cfgAt witStateIL (0x4000#64 + BitVec.ofNat 64 k)).isSome = true)
    (htr : isOkPaNone (0x4000 + k) (okResult (translate
      ((cfgAt witStateIL (0x4000#64 + BitVec.ofNat 64 k)).get hcfg)
      (fun a => (lookupEntries mappedEntries a).getD 0#8)
      fetchAccess (0x4000#64 + BitVec.ofNat 64 k))) = true)
    (hmmio : (!isMMIO (0x4000 + k)) = true) :
    el0FetchByte? witStateIL (0x4000#64 + BitVec.ofNat 64 k) =
      lookupEntries mappedEntries (0x4000 + k) := by
  unfold el0FetchByte?
  rw [(Option.some_get hcfg).symm, memOf_witIL]
  simp only [Bind.bind, Option.bind, eq_of_isOkPaNone htr, Translate.need, hmmio, ite_true, applyUpdate]
  exact insertEntries_get?_empty mappedEntries (0x4000 + k)

private theorem witIL_wordAtPC :
    UserView.fetchWord? witStateIL witStateIL.regs._PC =
      some (Add.encode witAddFields) := by
  have hb0 : el0FetchByte? witStateIL 0x4000#64 = lookupEntries mappedEntries 0x4000 :=
    witIL_fetchByte 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hb1 : el0FetchByte? witStateIL (0x4000#64 + 1) = lookupEntries mappedEntries 0x4001 :=
    witIL_fetchByte 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hb2 : el0FetchByte? witStateIL (0x4000#64 + 2) = lookupEntries mappedEntries 0x4002 :=
    witIL_fetchByte 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hb3 : el0FetchByte? witStateIL (0x4000#64 + 3) = lookupEntries mappedEntries 0x4003 :=
    witIL_fetchByte 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change fetchWord? witStateIL 0x4000#64 = some (Add.encode witAddFields)
  unfold fetchWord?
  simp only [hb0, hb1, hb2, hb3]
  decide

/-- Satisfiability of the full hypothesis set of `s4_fetchInstr_illegalState`: the pilot's mapped
reference state with `PSTATE.IL = 1`; its aligned fetch at `0x4000` is in scope and reads the pilot's
`ADD (immediate)` word. -/
theorem s4_fetchInstr_illegalState_sat :
    ∃ (s : State) (word : BitVec 32),
      UserReadyCycle s ∧ s.regs._PC.toNat % 4 = 0 ∧ s.regs.PSTATE.IL = 1#1 ∧
      (∃ (acc : AccessDescriptor) (c : Translate.Cfg),
        UserView.ifetchAcc s = some acc ∧ Translate.InScope s s.regs._PC acc c) ∧
      UserView.fetchWord? s s.regs._PC = some word ∧
      UserView.CycleSynchronousEntryConfig s.regs :=
  ⟨witStateIL, Add.encode witAddFields, witStateIL_userReadyCycle, by decide +kernel, rfl,
    ⟨witILAcc, witILCfg, witILAcc_eq, witIL_inScope⟩, witIL_wordAtPC, witRegs_syncCfg⟩

/-- The IL witness is a genuine instance: the theorem applies to it. -/
example : ∃ (t evState : State) (el : BitVec 2) (rec : ExceptionRecord),
      (__FetchInstr witStateIL.regs._PC : SailM (__InstrEnc × BitVec 32)) witStateIL =
        .error (.User (.Error_ExceptionTaken ())) t ∧
      evState.regs._PC = witStateIL.regs._PC ∧
      evState.regs.PSTATE.EL = 0#2 ∧
      (el = 1#2 ∨ el = 2#2) ∧
      ExceptionClass.ofException rec.exceptype = .otherSync ∧
      t.regs.PSTATE.EL = el ∧
      Exception.Iesb.Receipt Exception.Iesb.entrySub el rec witStateIL.regs._PC 0 evState t ∧
      ExceptionReceiptOutcome .otherSync evState t :=
  s4_fetchInstr_illegalState witStateIL witStateIL_userReadyCycle (by decide +kernel) rfl
    ⟨witILAcc, witILCfg, witILAcc_eq, witIL_inScope⟩ _ witIL_wordAtPC witRegs_syncCfg

end


end IsaWitness.Std.Cycle.Proof
