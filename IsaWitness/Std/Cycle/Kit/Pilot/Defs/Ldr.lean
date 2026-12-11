/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Cycle.Proof.PilotAddImm
public import IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
public import IsaWitness.Std.Forms.LoadStore.Unsigned.Ldr
public import IsaWitness.Std.Arch.Exception.Internal.EntryIesbObserved
import all IsaWitness.Std.Cycle.Proof.PilotAddImm
import all IsaWitness.Std.Cycle.Kit.Pilot.Internal.AddImm
import all IsaWitness.Std.UserView.Decode.Memory.Internal.MemoryLoadTerminal
import all IsaWitness.Std.Arch.Exception.Internal.DataAbortRecord
import all IsaWitness.Std.Arch.Exception.Internal.Entry
import all IsaWitness.Std.Arch.Exception.Internal.EntryCuts
import all IsaWitness.Std.Arch.Exception.Internal.EntrySveFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntryVectorOffsetFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntrySpsrFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntryBrbeFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntrySaveFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntryPostFrame
import all IsaWitness.Std.Arch.Exception.Internal.EntryBranchReads
import all IsaWitness.Std.Arch.Exception.Internal.EntrySecurityState
import all IsaWitness.Std.Arch.Exception.Internal.RepSplit
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopAddr
import all IsaWitness.Std.Arch.Translate.Internal.L2.TopFull
import all IsaWitness.Std.UserView.Cycle.Internal.CyclePmuFrame
import all IsaWitness.Std.UserView.UserView.El0ReleaseQueries
import all IsaWitness.Std.Arch.Fetch.FetchTransport
import all IsaWitness.Std.UserView.Fetch.Internal.FetchCongr
import all IsaWitness.Std.UserView.Frame.Internal.BookScope
import all IsaWitness.Std.UserView.Frame.Internal.SeeScope
import all IsaWitness.Std.Kit.Memory.Internal.AccDescEL0
import all IsaWitness.Std.UserView.Cycle.Internal.CycleEpilogue

@[expose] public section

/-!
# Pilot C1: 64-bit `LDR` Immediate Mid-Instruction Data Abort Through `__TopLevel ()`

Proves end-to-end through `__TopLevel ()` that a 64-bit unsigned-offset `LDR` (`LdrImmU.encode x`,
`x.v = 1#1`, `x.Rn ≠ 31#5`) whose aligned data read at `va = rd64 x.Rn s.regs + LdrImmU.offset x`
hits a stage-1 walk/translation fault mid-instruction is classified to `.dataAbort` at EL1 or EL2
with:
* `ExceptionReceiptOutcome .dataAbort evState t`
* `t.regs.bank_BitVec_64 (Exception.farOf el) = va` (`FAR_EL1`/`FAR_EL2` = faulting data VA)
* `rec.syndrome.getLsbD 6 = false` (`ESR` ISS WnR bit = 0, read).

Includes `pilotC1_ldrImm_dataAbort_sat` (full hypothesis-set satisfiability witness) and
`pilotC1_ldrImm_dataAbort`. Zero new public definitions.
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Cycle IsaWitness.Std.Translate
open IsaWitness.Std.Translate.Proof IsaWitness.Std.UserView IsaWitness.Std.UserView.Decode
open IsaWitness.Std.Exception IsaWitness.Std.Exception.Drive
open IsaWitness.Std.Forms.LoadStore IsaWitness.Std.Forms.AddSubShift
open IsaWitness.Std.Kit.Core.ObservationFrame IsaWitness.Std.UserView.LocAlg
open IsaWitness.Std.Mem IsaWitness.Std.Mem.Store IsaWitness.Std.LdstKit IsaWitness.Std.Debug IsaWitness.Std.Debug.Off IsaWitness.Std.Kit.Closure.WKeep IsaWitness.Std.UserView.CycleExecuteFrames IsaWitness.Std.BtiStep

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

/-! ## Concrete Satisfiability Witness (Witness First) -/

private def witLdrFields : LdrImmU.Fields :=
  { v := 1#1, imm12 := 0#12, Rn := 1#5, Rt := 0#5 }

private def witLdrWord : BitVec 32 := LdrImmU.encode witLdrFields

private def witLdrFeats : Vector Bool 259 :=
  Vector.ofFn fun i : Fin 259 =>
    witFeats[i] || i.val == Sail.Int.toNatChecked (num_of_Feature .FEAT_LSE2)

private def witLdrGpr : Vector (BitVec 64) 31 :=
  Vector.ofFn fun i : Fin 31 => if i.val == 1 then 0x40000000#64 else 0#64

private noncomputable def witRegsLdr : Regs :=
  let r0 : Regs := default
  { r0 with
    FeatureImpl := witLdrFeats
    PSTATE := { r0.PSTATE with EL := 0#2, nRW := 0#1, IL := 0#1, SS := 0#1, BTYPE := 0#2 }
    _PC := 0x4000#64
    TSTATE := { r0.TSTATE with depth := 0 }
    __emulator_termination_opcode := none
    Branchtypetaken := BranchType.BranchType_UNKNOWN
    gpr := witLdrGpr
    bank_BitVec_32 := witBank32
    bank_BitVec_64 := witBank64
    bank_Bool := witBankBool
    bank_Int := witBankInt
  }

private def witLdrEntries : List (Nat × BitVec 8) :=
  (List.range 8).map (fun i => (i, byteOf64 0x0000000000002003#64 i)) ++
  (List.range 8).map (fun i => (0x2000 + i, byteOf64 0x0000000000000741#64 i)) ++
  (List.range 8).map (fun i => (0x2008 + i, 0#8)) ++
  (List.range 4).map (fun i => (0x4000 + i, byteOf32 witLdrWord i))

private def witMemLdr : Std.ExtHashMap Nat (BitVec 8) := insertEntries witLdrEntries ∅

private noncomputable def witStateLdr : State :=
  { (default : State) with regs := witRegsLdr, mem := witMemLdr }

private theorem memOf_witLdr :
    memOf witStateLdr = fun a => (lookupEntries witLdrEntries a).getD 0#8 := by
  funext a
  exact insertEntries_getD witLdrEntries a

private theorem witRegsLdr_feat_ne (f : Feature)
    (hf : Sail.Int.toNatChecked (num_of_Feature f) < 259)
    (hne : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_LSE2)) :
    featureAt witRegsLdr f = featureAt witRegs f := by
  change witLdrFeats[Sail.Int.toNatChecked (num_of_Feature f)]! =
    witFeats[Sail.Int.toNatChecked (num_of_Feature f)]!
  rw [getElem!_pos witLdrFeats _ hf, getElem!_pos witFeats _ hf]
  simp [witLdrFeats, Vector.getElem_ofFn, hne]

private theorem witRegsLdr_feat_lse2 : featureAt witRegsLdr .FEAT_LSE2 = true := by
  have hf : Sail.Int.toNatChecked (num_of_Feature .FEAT_LSE2) < 259 := by decide
  change witLdrFeats[Sail.Int.toNatChecked (num_of_Feature .FEAT_LSE2)]! = true
  rw [getElem!_pos witLdrFeats _ hf]
  simp only [witLdrFeats, Vector.getElem_ofFn, beq_self_eq_true, Bool.or_true]

private theorem witRegsLdr_feat_false (f : Feature)
    (hf : Sail.Int.toNatChecked (num_of_Feature f) < 259)
    (h0 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL0))
    (h1 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL1))
    (h3 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL3))
    (hl : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_LSE2))
    (hr : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_RAS))
    (he : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_E0PD) := by decide) :
    featureAt witRegsLdr f = false := by
  rw [witRegsLdr_feat_ne f hf hl]
  exact witRegs_feat_false f hf h0 h1 h3 hl hr he

private theorem witRegsLdr_feat_aa64el0 : featureAt witRegsLdr .FEAT_AA64EL0 = true := by
  rw [witRegsLdr_feat_ne .FEAT_AA64EL0 (by decide) (by decide)]; exact witRegs_feat_aa64el0

private theorem witRegsLdr_feat_aa64el3 : featureAt witRegsLdr .FEAT_AA64EL3 = true := by
  rw [witRegsLdr_feat_ne .FEAT_AA64EL3 (by decide) (by decide)]; exact witRegs_feat_aa64el3

private theorem witRegsLdr_haveEL3 : haveEL witRegsLdr EL3 = true := by
  unfold haveEL
  simp [EL3, EL0, EL1, EL2, witRegsLdr_feat_aa64el3]

private theorem witRegsLdr_census : CensusReady witRegsLdr := by
  have hDbg89 : featureAt witRegsLdr .FEAT_Debugv8p9 = false := witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hA32_1 : featureAt witRegsLdr .FEAT_AA32EL1 = false := witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMTE2 : featureAt witRegsLdr .FEAT_MTE2 = false := witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBRBE : featureAt witRegsLdr .FEAT_BRBE = false := witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRME : featureAt witRegsLdr .FEAT_RME = false := witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hD128 : featureAt witRegsLdr .FEAT_D128 = false := witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMTE4 : featureAt witRegsLdr .FEAT_MTE4 = false := witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlim : debugCountLimit witRegsLdr = 16 := by simp [debugCountLimit, hDbg89, hA32_1]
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
    have hm1 : Register.MAIR_EL1.get witRegsLdr = 0xFF#64 := by decide +kernel
    have hm2 : Register.MAIR_EL2.get witRegsLdr = 0#64 := by decide +kernel
    have hm3 : Register.MAIR_EL3.get witRegsLdr = 0#64 := by decide +kernel
    rw [hm1, hm2, hm3]
    have hok0 : MairByteOk witRegsLdr 0#8 := by unfold MairByteOk; decide +kernel
    have hokFF : MairByteOk witRegsLdr 0xFF#8 := by unfold MairByteOk; decide +kernel
    have h0 : ∀ j < 8, mairByte 0#64 j = 0#8 := by
      intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    have hFF : mairByte 0xFF#64 i = if i = 0 then 0xFF#8 else 0#8 := by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    rw [h0 i hi, hFF]
    split <;> exact ⟨‹_›, hok0, hok0⟩

private theorem witRegsLdr_kernelCfg : KernelMaintainedCfg witRegsLdr := by
  refine ⟨?_, Or.inr (by decide +kernel), witRegsLdr_census.encoding.mairEncodings, by unfold EL0E0pd1 EL0E0pd1Of; decide +kernel⟩
  intro a ha
  simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

private theorem witRegsLdr_implParams : ImplementationParametersWellFormed witRegsLdr := by
  have hfa : featureAt witRegsLdr .FEAT_SME_FA64 = false :=
    witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, ValidImplementedVectorLength, hfa]
  decide +kernel

private theorem witRegsLdr_secEnc : SecurityEncodingValid witRegsLdr := by
  have hRME : featureAt witRegsLdr .FEAT_RME = false :=
    witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [SecurityEncodingValid, hRME]

private theorem witStateLdr_speOff :
    Debug.Answers (StatisticalProfilingEnabled ()) witStateLdr false := by
  intro t same
  have hr : t.regs = witRegsLdr := same.1
  have hSPE : featureAt t.regs .FEAT_SPE = false := by
    rw [hr]; exact witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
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

private theorem witStateLdr_debugOff : Debug.Off witStateLdr where
  mdscr := ⟨by decide +kernel, by decide +kernel⟩
  noHalt := {
    edscr := ⟨_, Debug.edscr_answers _, by decide +kernel, by decide +kernel, Or.inr (by decide +kernel)⟩
    edeccr := by
      have h := Debug.edeccr_answers witStateLdr
      rwa [show BitVec.slice (Register.OSECCR_EL1.get witStateLdr.regs) 0 32 = 0#32 by decide +kernel] at h
    edecr := ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ }
  speOff := witStateLdr_speOff
  speIdle := rfl
  brbeOff := Debug.branchRecordAllowed_el0 _ rfl
    (witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    witRegsLdr_haveEL3
    (by decide +kernel)

private theorem witStateLdr_userReadyCycle : UserReadyCycle witStateLdr where
  el0 := rfl
  aarch64 := rfl
  aa64el0 := witRegsLdr_feat_aa64el0
  noAArch32Above := ⟨witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                     witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                     witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  implementationParameters := witRegsLdr_implParams
  securityEncoding := witRegsLdr_secEnc
  census := witRegsLdr_census
  seeClean := by decide +kernel
  noTx := Or.inr rfl
  cfg := {
    software := witRegsLdr_kernelCfg
    debugOff := witStateLdr_debugOff
    catchQuiet := by unfold IsaWitness.Std.Exception.CatchQuiet; decide +kernel
    cycleReady := ⟨rfl, rfl⟩
  }

private theorem witRegsLdr_syncCfg : UserView.CycleSynchronousEntryConfig witRegsLdr :=
  ⟨IsaWitness.Std.Exception.EntryLivenessConfig.intro
     witRegsLdr_feat_aa64el0
     (witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     ⟨witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
     (witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     witRegsLdr_implParams,
   witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem witRegsLdr_nonSecure : UserView.NonSecureCycle witRegsLdr :=
  ⟨witRegsLdr_feat_false .FEAT_RME (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   witRegsLdr_haveEL3, by decide +kernel⟩

private theorem witLdrCfg_isSome : (cfgAt witStateLdr 0x4000#64).isSome = true := by
  decide +kernel

private noncomputable def witLdrCfg : Translate.Cfg :=
  (cfgAt witStateLdr 0x4000#64).get witLdrCfg_isSome

private theorem witLdrCfg_eq : cfgAt witStateLdr 0x4000#64 = some witLdrCfg :=
  (Option.some_get _).symm

private theorem witLdrCfg_data_isSome : (cfgAt witStateLdr 0x40000000#64).isSome = true := by
  decide +kernel

private noncomputable def witLdrDataCfg : Translate.Cfg :=
  (cfgAt witStateLdr 0x40000000#64).get witLdrCfg_data_isSome

private theorem witLdrCfg_data_eq : cfgAt witStateLdr 0x40000000#64 = some witLdrDataCfg :=
  (Option.some_get _).symm

private theorem witLdrAcc_isSome : (ifetchAcc witStateLdr).isSome = true := by
  decide +kernel

private noncomputable def witLdrAcc : AccessDescriptor :=
  (ifetchAcc witStateLdr).get witLdrAcc_isSome

private theorem witLdrAcc_eq : ifetchAcc witStateLdr = some witLdrAcc :=
  (Option.some_get _).symm

private theorem witLdrAccess : accessOf witLdrAcc true = fetchAccess := by
  obtain ⟨a, _, _, rfl, _, access, _, _⟩ := ifetchAcc_run witLdrAcc_eq
  exact access

private theorem witLdrReads :
    (translate witLdrCfg (memOf witStateLdr) (accessOf witLdrAcc true) 0x4000#64).reads =
      [0, 0x2000] := by
  rw [witLdrAccess, memOf_witLdr]
  decide +kernel

private theorem witLdr_inScope :
    InScope witStateLdr 0x4000#64 witLdrAcc witLdrCfg where
  cfg := witLdrCfg_eq
  el0 := by decide +kernel
  nonsecure := Option.some.inj (eq_of_isSomeNS (by decide +kernel))
  kind := by
    have fetch := congrArg Access.fetch witLdrAccess
    change (witLdrAcc.acctype == .AccessType_IFETCH) = true at fetch
    cases kind : witLdrAcc.acctype
    all_goals first
      | exact Or.inr (Or.inl rfl)
      | (rw [kind] at fetch; cases fetch)
  plain := by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
  s1on := by decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := witRegsLdr_feat_aa64el0
  noA32 := ⟨witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  curSS := by
    have ns : witLdrAcc.ss = .SS_NonSecure :=
      Option.some.inj (eq_of_isSomeNS (by decide +kernel))
    rw [ns]
    exact eq_of_isSomeNS (by decide +kernel)
  noSPE := rfl
  debugQuiet := ⟨⟨true, by decide +kernel, Or.inr (by decide +kernel)⟩, by decide +kernel⟩
  descMem := by
    intro a ha i hi
    rw [witLdrReads] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
    · match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        refine ⟨?_, by decide +kernel, by decide +kernel⟩
        show ((insertEntries witLdrEntries ∅).get? _).isSome = true
        rw [insertEntries_get?_empty]
        decide

private theorem witLdr_fetchScope : UserView.FetchScope witStateLdr where
  ready := ⟨rfl, rfl, rfl, by decide, rfl⟩
  softwareStepOff := by decide +kernel
  scope := ⟨witLdrAcc, witLdrCfg, witLdrAcc_eq, witLdr_inScope⟩

private theorem witLdr_fetchByte (k : Nat)
    (hcfg : (cfgAt witStateLdr (0x4000#64 + BitVec.ofNat 64 k)).isSome = true)
    (htr : isOkPaNone (0x4000 + k) (okResult (translate
      ((cfgAt witStateLdr (0x4000#64 + BitVec.ofNat 64 k)).get hcfg)
      (fun a => (lookupEntries witLdrEntries a).getD 0#8)
      fetchAccess (0x4000#64 + BitVec.ofNat 64 k))) = true)
    (hmmio : (!isMMIO (0x4000 + k)) = true) :
    el0FetchByte? witStateLdr (0x4000#64 + BitVec.ofNat 64 k) =
      lookupEntries witLdrEntries (0x4000 + k) := by
  unfold el0FetchByte?
  rw [(Option.some_get hcfg).symm, memOf_witLdr]
  simp only [Bind.bind, Option.bind, eq_of_isOkPaNone htr, Translate.need, hmmio, ite_true, applyUpdate]
  exact insertEntries_get?_empty witLdrEntries (0x4000 + k)

private theorem witLdr_fetchWord :
    UserView.fetchWord? witStateLdr witStateLdr.regs._PC = some witLdrWord := by
  have hb0 : el0FetchByte? witStateLdr 0x4000#64 = lookupEntries witLdrEntries 0x4000 :=
    witLdr_fetchByte 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hb1 : el0FetchByte? witStateLdr (0x4000#64 + 1) = lookupEntries witLdrEntries 0x4001 :=
    witLdr_fetchByte 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hb2 : el0FetchByte? witStateLdr (0x4000#64 + 2) = lookupEntries witLdrEntries 0x4002 :=
    witLdr_fetchByte 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hb3 : el0FetchByte? witStateLdr (0x4000#64 + 3) = lookupEntries witLdrEntries 0x4003 :=
    witLdr_fetchByte 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change fetchWord? witStateLdr 0x4000#64 = some witLdrWord
  unfold fetchWord?
  simp only [hb0, hb1, hb2, hb3]
  decide

private noncomputable def witLdrNoPendingIntCheck : Bool :=
  match UserView.cycleDraws witStateLdr with
  | .ok req s0 =>
    match TakePendingInterrupts req s0 with
    | .ok false _ => true
    | _ => false
  | _ => false

private theorem witLdr_noPendingInt :
    ∃ req s0 s1,
      UserView.cycleDraws witStateLdr = .ok req s0 ∧
      TakePendingInterrupts req s0 = .ok false s1 := by
  have h : witLdrNoPendingIntCheck = true := by decide +kernel
  unfold witLdrNoPendingIntCheck at h
  split at h
  · rename_i req s0 h0
    split at h
    · rename_i s1 h1
      exact ⟨req, s0, s1, h0, h1⟩
    · cases h
  · cases h

private def isTranslationErr1 : Except (FaultKind × Nat) (Nat × Nat × BitVec 64 × TablePerms) → Bool
  | .error (.translation, 1) => true
  | _ => false

private theorem witLdr_walkFault :
    (witLdrDataCfg.walkFrom (memOf witStateLdr) 0x40000000#64 4 witLdrDataCfg.startLevel witLdrDataCfg.tableBase0 {}).2 =
      .error (.translation, 1) := by
  rw [memOf_witLdr]
  have h : isTranslationErr1
      (witLdrDataCfg.walkFrom (fun a => (lookupEntries witLdrEntries a).getD 0#8)
        0x40000000#64 4 witLdrDataCfg.startLevel witLdrDataCfg.tableBase0 {}).2 = true := by
    decide +kernel
  cases he : (witLdrDataCfg.walkFrom (fun a => (lookupEntries witLdrEntries a).getD 0#8)
      0x40000000#64 4 witLdrDataCfg.startLevel witLdrDataCfg.tableBase0 {}).2 with
  | ok _ => rw [he] at h; cases h
  | error kl =>
    rcases kl with ⟨k, l⟩
    rw [he] at h
    cases k <;> try (simp [isTranslationErr1] at h; done)
    cases l with
    | zero => simp [isTranslationErr1] at h
    | succ l' =>
      cases l' with
      | zero => rfl
      | succ _ => simp [isTranslationErr1] at h

/-- Satisfiability witness for the full hypothesis set of `pilotC1_ldrImm_dataAbort`. -/
private theorem c1_midFlags_book (a : State) :
    W bookkeepingReg (CycleExecuteFrames.midFlags a).regs a = CycleExecuteFrames.midFlags a := by
  simp [W, bookkeepingReg, CycleExecuteFrames.midFlags, Register.__ExclusiveMonitorSet,
    Register.__BranchTaken, Regs.ref_Bool, UserView.LocAlg.regmap_set_self]
  all_goals first | rfl | (funext i; simp only [RegMap.set]; repeat' split <;> simp_all)

private theorem c1_userEnd_keeps {s : State} (ready : UserView.CycleEpilogueReady s) :
    ∃ t, UserView.userEnd s = .ok () t ∧
      t.regs.PSTATE.EL = s.regs.PSTATE.EL ∧
      t.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 := by
  have hCore : Runs UserView.userEndCore s (fun _ u =>
      u.regs.PSTATE.EL = s.regs.PSTATE.EL ∧
      u.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 ∧
      u.regs.ShouldAdvanceSS = s.regs.ShouldAdvanceSS ∧
      UserView.CycleEndRouting u = UserView.CycleEndRouting s) := by
    have hIt : ∀ u : State, Runs (AArch32_ITAdvance ()) u (fun _ v =>
        v.regs.PSTATE.EL = u.regs.PSTATE.EL ∧
        v.regs.bank_BitVec_64 = u.regs.bank_BitVec_64 ∧
        v.regs.ShouldAdvanceSS = u.regs.ShouldAdvanceSS ∧
        UserView.CycleEndRouting v = UserView.CycleEndRouting u) := by
      intro u
      unfold AArch32_ITAdvance
      refine Runs.bind ⟨u.regs.PSTATE, u, rfl, ?_⟩
      apply Runs.ite
      · intro _; exact ⟨(), _, rfl, rfl, rfl, rfl, rfl⟩
      · intro _; exact ⟨(), _, rfl, rfl, rfl, rfl, rfl⟩
    have hAdv : ∀ u : State, Runs UserView.coreAdvance u (fun _ v =>
        v.regs.PSTATE.EL = u.regs.PSTATE.EL ∧
        v.regs.bank_BitVec_64 = u.regs.bank_BitVec_64 ∧
        v.regs.ShouldAdvanceSS = u.regs.ShouldAdvanceSS ∧
        UserView.CycleEndRouting v = UserView.CycleEndRouting u) := by
      intro u
      unfold UserView.coreAdvance
      refine Runs.bind ⟨u.regs.ShouldAdvanceIT, u, rfl, ?_⟩
      apply Runs.ite
      · intro _
        refine Runs.bind ?_
        exact Runs.mono (hIt u) fun _ v frame =>
          Runs.bind ⟨v.regs.ShouldAdvanceSS, v, rfl, Runs.pure frame⟩
      · intro _
        simpa only [pure_bind] using
          (Runs.bind ⟨u.regs.ShouldAdvanceSS, u, rfl,
            Runs.pure (P := fun _ v =>
              v.regs.PSTATE.EL = u.regs.PSTATE.EL ∧
              v.regs.bank_BitVec_64 = u.regs.bank_BitVec_64 ∧
              v.regs.ShouldAdvanceSS = u.regs.ShouldAdvanceSS ∧
              UserView.CycleEndRouting v = UserView.CycleEndRouting u) ⟨rfl, rfl, rfl, rfl⟩⟩ :
            Runs (readReg Register.ShouldAdvanceSS >>= fun _ => pure ()) u _)
    have hPc : ∀ u : State, Runs UserView.corePC u (fun _ v =>
        v.regs.PSTATE.EL = u.regs.PSTATE.EL ∧
        v.regs.bank_BitVec_64 = u.regs.bank_BitVec_64 ∧
        v.regs.ShouldAdvanceSS = u.regs.ShouldAdvanceSS ∧
        UserView.CycleEndRouting v = UserView.CycleEndRouting u) := by
      intro u
      let st0 : State := { u with regs := { u.regs with BTypeNext := 0#2 } }
      unfold UserView.corePC
      refine Runs.bind ⟨(), st0, rfl, ?_⟩
      refine Runs.bind ⟨st0.regs.__BranchTaken, st0, rfl, ?_⟩
      apply Runs.ite
      · intro _
        let bits : Int := if st0.regs.__ThisInstrEnc == __InstrEnc.__T16 then 16 else 32
        let va : BitVec 64 := Sail.BitVec.extractLsb (BitVec.addInt st0.regs._PC (fdiv_int bits 8)) 63 0
        let u1 : State := { st0 with regs := { st0.regs with _PC := va } }
        refine Runs.bind ⟨st0.regs._PC, st0, rfl, ?_⟩
        refine Runs.bind ⟨bits, st0, rfl, ?_⟩
        exact Runs.bind ⟨(), u1, rfl, Runs.mono (hAdv u1) fun _ _ eq => eq⟩
      · intro _
        simpa only [pure_bind] using (Runs.mono (hAdv st0) fun _ v eq =>
          (show v.regs.PSTATE.EL = u.regs.PSTATE.EL ∧
              v.regs.bank_BitVec_64 = u.regs.bank_BitVec_64 ∧
              v.regs.ShouldAdvanceSS = u.regs.ShouldAdvanceSS ∧
              UserView.CycleEndRouting v = UserView.CycleEndRouting u from eq))
    let st1 : State := { s with regs := Register.InGuardedPage.set false s.regs }
    unfold UserView.userEndCore
    refine Runs.bind ⟨(), st1, rfl, ?_⟩
    refine Runs.bind ⟨_, st1, rfl, ?_⟩
    apply Runs.ite
    · intro _
      let st2 : State := { st1 with regs := { st1.regs with PSTATE :=
        { st1.regs.PSTATE with BTYPE := st1.regs.BTypeNext } } }
      exact Runs.bind ⟨(), st2, rfl, Runs.mono (hPc st2) fun _ _ eq => eq⟩
    · intro _
      exact Runs.mono (hPc st1) fun _ _ eq => eq
  obtain ⟨idle, step⟩ := (UserView.cycleEpilogueReady_iff s).1 ready
  obtain ⟨_, u, hCoreRun, hElU, h64U, hSsU, hRouteU⟩ := hCore
  rw [UserView.userEnd_eq_core]
  have readSs : (readReg Register.ShouldAdvanceSS : SailM Bool) u = .ok u.regs.ShouldAdvanceSS u := rfl
  simp only [bind, EStateM.bind, Debug.Off.spePost_idle_run s idle, hCoreRun, readSs]
  split
  · next hss =>
    have hR : UserView.CycleEndRouting u := hRouteU ▸ step (hSsU.symm.trans hss)
    obtain ⟨noRme, has3, ns, h32, h64, allowEL2, disabled⟩ := (UserView.cycleEndRouting_iff u).1 hR
    obtain ⟨_, v, hSsRun, hRegsV⟩ := UserView.CycleEndRoute.ssAdvance_off_at u noRme has3 ns h32 h64 allowEL2 disabled
    exact ⟨v, hSsRun, by rw [hRegsV]; exact hElU, by rw [hRegsV]; exact h64U⟩
  · exact ⟨u, rfl, hElU, h64U⟩

private theorem c1_restore_feat_not_mem (fp : Footprint)
    (hnot : Loc.field .FeatureImpl ∉ fp) (r1 r2 : Regs) :
    (Footprint.restore fp r1 r2).FeatureImpl = r2.FeatureImpl := by
  induction fp generalizing r2 with
  | nil => rfl
  | cons l ls ih =>
    have h1 : l ≠ Loc.field .FeatureImpl := fun h => hnot (h ▸ List.mem_cons_self ..)
    have h2 : Loc.field .FeatureImpl ∉ ls := fun h => hnot (List.mem_cons_of_mem _ h)
    change (Footprint.restore ls r1 (l.copy r1 r2)).FeatureImpl = r2.FeatureImpl
    rw [ih h2]
    cases l with
    | field f => cases f <;> first | rfl | exact absurd rfl h1
    | pstate p => cases p <;> rfl
    | _ => rfl

private theorem c1_restore_bool_not_mem (fp : Footprint) (k : Bank_Bool)
    (hnot : Loc.bBool k ∉ fp) (r1 r2 : Regs) :
    (Footprint.restore fp r1 r2).bank_Bool k = r2.bank_Bool k := by
  induction fp generalizing r2 with
  | nil => rfl
  | cons l ls ih =>
    have h1 : l ≠ Loc.bBool k := fun h => hnot (h ▸ List.mem_cons_self ..)
    have h2 : Loc.bBool k ∉ ls := fun h => hnot (List.mem_cons_of_mem _ h)
    change (Footprint.restore ls r1 (l.copy r1 r2)).bank_Bool k = r2.bank_Bool k
    rw [ih h2]
    cases l with
    | bBool j =>
      have hne : j ≠ k := fun h => h1 (congrArg Loc.bBool h)
      simp [Loc.copy, RegMap.set, hne.symm]
    | field f => cases f <;> rfl
    | pstate p => cases p <;> rfl
    | _ => rfl

theorem pilotC1_ldrImm_dataAbort_sat :
    ∃ (x : LdrImmU.Fields) (s : State) (c : Translate.Cfg),
      x.v = 1#1 ∧
      x.Rn ≠ 31#5 ∧
      UserReadyCycle s ∧
      UserView.BttNotReset s.regs ∧
      UserView.FetchScope s ∧
      UserView.NonSecureCycle s.regs ∧
      s.regs.PSTATE.BTYPE = 0#2 ∧
      UserView.fetchWord? s s.regs._PC = some (LdrImmU.encode x) ∧
      (∃ req s0 s1, UserView.cycleDraws s = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1) ∧
      UserView.CycleSynchronousEntryConfig s.regs ∧
      featureAt s.regs .FEAT_LSE2 = true ∧
      featureAt s.regs .FEAT_MTE2 = false ∧
      featureAt s.regs .FEAT_NV2 = false ∧
      IsAligned__1 (rd64 x.Rn s.regs + LdrImmU.offset x) 8 = true ∧
      Translate.cfgAt s (rd64 x.Rn s.regs + LdrImmU.offset x) = some c ∧
      Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) s = some true ∧
      (∀ pa ∈ (c.walkFrom (Translate.memOf s) (rd64 x.Rn s.regs + LdrImmU.offset x) 4 c.startLevel c.tableBase0 {}).1,
        (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 < 2 ^ 56 ∧ ∀ i < 8, (s.mem[pa + i]?).isSome) ∧
      (∀ c0 pa u, Translate.cfgAt s s.regs._PC = some c0 →
        Translate.okResult (Translate.translate c0 (Translate.memOf s) UserView.fetchAccess s.regs._PC) = some (pa, u) →
        u = none) ∧
      ((c.epd || c.vaOutOfRange { write := false, read := true, fetch := false, aligned := true }
          (rd64 x.Rn s.regs + LdrImmU.offset x) || c.e0pd) = true ∨
       ∃ k l, (c.walkFrom (Translate.memOf s) (rd64 x.Rn s.regs + LdrImmU.offset x) 4 c.startLevel c.tableBase0 {}).2 =
          .error (k, l)) := by
  have hva : rd64 witLdrFields.Rn witRegsLdr + LdrImmU.offset witLdrFields = 0x40000000#64 := by
    unfold rd64 witLdrFields witRegsLdr witLdrGpr LdrImmU.offset
    decide
  refine ⟨witLdrFields, witStateLdr, witLdrDataCfg, rfl, by decide,
    witStateLdr_userReadyCycle, (fun h => by cases h), witLdr_fetchScope,
    witRegsLdr_nonSecure, rfl, witLdr_fetchWord, witLdr_noPendingInt,
    witRegsLdr_syncCfg, witRegsLdr_feat_lse2,
    witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    witRegsLdr_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show rd64 witLdrFields.Rn witStateLdr.regs + LdrImmU.offset witLdrFields = 0x40000000#64 from hva]
    decide
  · rw [show rd64 witLdrFields.Rn witStateLdr.regs + LdrImmU.offset witLdrFields = 0x40000000#64 from hva]
    exact witLdrCfg_data_eq
  · decide +kernel
  · rw [show rd64 witLdrFields.Rn witStateLdr.regs + LdrImmU.offset witLdrFields = 0x40000000#64 from hva]
    rw [memOf_witLdr]
    have hreads : (witLdrDataCfg.walkFrom (fun a => (lookupEntries witLdrEntries a).getD 0#8)
        0x40000000#64 4 witLdrDataCfg.startLevel witLdrDataCfg.tableBase0 {}).1 = [0, 0x2008] := by decide +kernel
    rw [hreads]
    intro pa hpa
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpa
    rcases hpa with rfl | rfl <;>
    · refine ⟨fun i hi => by match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide, by decide, fun i hi => ?_⟩
      show ((insertEntries witLdrEntries ∅)[_ + i]?).isSome = true
      rw [insertEntries_getElem?_empty]
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => decide
  · intro c0 pa u hc0 hok
    have hcEq : c0 = witLdrCfg := Option.some.inj (hc0.symm.trans witLdrCfg_eq)
    subst hcEq
    rw [memOf_witLdr] at hok
    have htr : isOkPaNone 0x4000 (okResult (translate witLdrCfg
        (fun a => (lookupEntries witLdrEntries a).getD 0#8) fetchAccess 0x4000#64)) = true := by decide +kernel
    have hok' := eq_of_isOkPaNone htr
    change okResult (translate witLdrCfg (fun a => (lookupEntries witLdrEntries a).getD 0#8)
      fetchAccess 0x4000#64) = some (pa, u) at hok
    rw [hok'] at hok
    injection hok with hpair
    exact (Prod.mk.inj hpair).2.symm
  · rw [show rd64 witLdrFields.Rn witStateLdr.regs + LdrImmU.offset witLdrFields = 0x40000000#64 from hva]
    exact Or.inr ⟨.translation, 1, witLdr_walkFault⟩

/-! ## Private Helper 1: ISS WnR Bit = 0 on Data Read Fault -/

private theorem bv25_updateSubrange_5_0_bit6 (v : BitVec 25) (w : BitVec 6) :
    (Sail.BitVec.updateSubrange v 5 0 w).getLsbD 6 = v.getLsbD 6 := by
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange']

private theorem bv25_update_ne_bit6 (v : BitVec 25) (idx : Nat) (b : BitVec 1) (hne : idx ≠ 6) :
    (BitVec.update v idx (Bit b)).getLsbD 6 = v.getLsbD 6 := by
  simp [BitVec.update, Bit, BitVec.updateSubrange']
  by_cases hlt : 6 < idx
  · simp [hlt]
  · have hge : 1 ≤ 6 - idx := by omega
    have hne0 : 6 - idx ≠ 0 := by omega
    have hblt : (6 <b idx) = false := by simp [hlt]
    simp [hblt, hne0, BitVec.getLsbD_of_ge _ _ hge]

private theorem bv25_update_bit6_zero (v : BitVec 25) :
    (BitVec.update v 6 (Bit 0#1)).getLsbD 6 = false := by
  simp [BitVec.update, Bit, BitVec.updateSubrange']

private theorem faultSyndrome_wnr_of_ok (s t : State) (fault : FaultRecord) (r : BitVec 25 × BitVec 24)
    (hf : TranslationFaultShape fault)
    (hGpr : fault.access.acctype = .AccessType_GPR)
    (hNoAtomic : fault.access.atomicop = false)
    (hRead : fault.write = false)
    (hrun : AArch64_FaultSyndrome true fault false s = .ok r t) :
    r.1.getLsbD 6 = false := by
  have hNotNone : (bne fault.statuscode .Fault_None) = true := by
    rcases hf.code with h | h | h | h | h <;> rw [h] <;> rfl
  have hNotSyncExt : (BEq.beq fault.statuscode .Fault_SyncExternal) = false := by
    rcases hf.code with h | h | h | h | h <;> rw [h] <;> rfl
  have hNotHWAF : (BEq.beq fault.statuscode .Fault_HWUpdateAccessFlag) = false := by
    rcases hf.code with h | h | h | h | h <;> rw [h] <;> rfl
  have hNotExcl : (BEq.beq fault.statuscode .Fault_Exclusive) = false := by
    rcases hf.code with h | h | h | h | h <;> rw [h] <;> rfl
  have hNotGcs : (BEq.beq fault.access.acctype .AccessType_GCS) = false := by rw [hGpr]; rfl
  have hNotNv2 : (BEq.beq fault.access.acctype .AccessType_NV2) = false := by rw [hGpr]; rfl
  have hNotDc : (BEq.beq fault.access.acctype .AccessType_DC) = false := by rw [hGpr]; rfl
  have hNotIc : (BEq.beq fault.access.acctype .AccessType_IC) = false := by rw [hGpr]; rfl
  have hNotAt : (BEq.beq fault.access.acctype .AccessType_AT) = false := by rw [hGpr]; rfl
  unfold AArch64_FaultSyndrome at hrun
  simp only [hNotNone, ArmFull.assert, PreSail.assert, ite_true, pure_bind] at hrun
  obtain ⟨w1, u1, _, h1⟩ := IsaWitness.Std.Exception.bind_ok hrun
  obtain ⟨iss1, u2, _, h2⟩ := IsaWitness.Std.Exception.bind_ok h1
  obtain ⟨⟨iss2, iss2'⟩, u3, h3a, h3b⟩ := IsaWitness.Std.Exception.bind_ok h2
  -- Extract iss2.getLsbD 6 = false from h3a
  have hiss2_6 : iss2.getLsbD 6 = false := by
    obtain ⟨w4, u2a, _, h3a1⟩ := IsaWitness.Std.Exception.bind_ok h3a
    obtain ⟨⟨iss_a, _⟩, u2b, _, h3a2⟩ := IsaWitness.Std.Exception.bind_ok h3a1
    obtain ⟨w16, u2c, _, h3a3⟩ := IsaWitness.Std.Exception.bind_ok h3a2
    obtain ⟨w18, u2d, _, h3a4⟩ := IsaWitness.Std.Exception.bind_ok h3a3
    obtain ⟨iss_b, u2e, _, h3a5⟩ := IsaWitness.Std.Exception.bind_ok h3a4
    simp only [hNotDc, hNotIc, hNotAt, Bool.or_false, Bool.false_eq_true, ite_false,
      hNotHWAF, hNotExcl, hNoAtomic, hRead, pure_bind] at h3a5
    simp only [Pure.pure, EStateM.pure] at h3a5
    injection h3a5 with hpair _
    injection hpair with hissEq _
    rw [← hissEq]
    split
    · split
      · rw [bv25_update_ne_bit6 _ 21 _ (by decide), bv25_update_bit6_zero]
      · exact bv25_update_bit6_zero _
    · exact bv25_update_bit6_zero _
  obtain ⟨w24, u4, _, h4⟩ := IsaWitness.Std.Exception.bind_ok h3b
  obtain ⟨w25, u5, _, h5⟩ := IsaWitness.Std.Exception.bind_ok h4
  simp only [Pure.pure, EStateM.pure] at h5
  injection h5 with hrEq _
  rw [← hrEq]
  dsimp only
  rw [bv25_updateSubrange_5_0_bit6, bv25_update_ne_bit6 _ 7 _ (by decide)]
  split
  · rw [bv25_update_ne_bit6 _ 9 _ (by decide)]; exact hiss2_6
  · exact hiss2_6

private theorem faultSyndrome_wnr_false (s : State) (fault : FaultRecord) (hf : TranslationFaultShape fault)
    (hGpr : fault.access.acctype = .AccessType_GPR)
    (hNoAtomic : fault.access.atomicop = false)
    (hRead : fault.write = false) :
    ∃ r t, AArch64_FaultSyndrome true fault false s = .ok r t ∧ r.1.getLsbD 6 = false := by
  obtain ⟨r, t, hrun, _⟩ := faultSyndrome_runs s fault false true hf
  exact ⟨r, t, hrun, faultSyndrome_wnr_of_ok s t fault r hf hGpr hNoAtomic hRead hrun⟩

private theorem dataSyndrome_record_wnr (s : State) (fault : FaultRecord) (va : BitVec 64) (target : BitVec 2)
    (shape : TranslationFaultShape fault) (noPfar : featureAt s.regs .FEAT_PFAR = false)
    (hGpr : fault.access.acctype = .AccessType_GPR)
    (hNoAtomic : fault.access.atomicop = false)
    (hRead : fault.write = false) :
    ∃ record final, AArch64_AbortSyndrome .Exception_DataAbort fault va target s = .ok record final ∧
      record.exceptype = .Exception_DataAbort ∧ record.pavalid = false ∧
      record.vaddress = va ∧ record.syndrome.getLsbD 6 = false := by
  obtain ⟨seed, ⟨u, created, same, _, _, _⟩, kind, _⟩ := excSyndrome_keeps .Exception_DataAbort s
  have pfar : HavePFAR () u = .ok false u := by rw [HavePFAR, feature_run, same, noPfar]
  have notTag : (fault.statuscode == .Fault_TagCheck) = false := by
    rcases shape.code with code | code | code | code | code <;> rw [code] <;> rfl
  have notNone : (fault.statuscode != .Fault_None) = true := by
    rcases shape.code with code | code | code | code | code <;> rw [code] <;> rfl
  obtain ⟨⟨syndrome, extended⟩, t, built, hWnr⟩ := faultSyndrome_wnr_false u fault shape hGpr hNoAtomic hRead
  have ipa : ∃ flag, IPAValid fault t = .ok flag t := by
    unfold IPAValid
    simp only [notNone, ArmFull.assert, PreSail.assert, ite_true, pure_bind]
    exact ⟨_, rfl⟩
  obtain ⟨flag, checkedIPA⟩ := ipa
  let record := { seed with
    pavalid := false
    syndrome := syndrome
    syndrome2 := extended
    vaddress := Sail.BitVec.zeroExtend va 64 }
  let result := if flag then
      { record with
        ipavalid := true
        NS := if fault.ipaddress.paspace == .PAS_NonSecure then 1#1 else 0#1
        ipaddress := fault.ipaddress.address }
    else { record with ipavalid := false }
  have dataSide :
      (ArmFull.Exception.Exception_DataAbort == ArmFull.Exception.Exception_DataAbort ||
        (ArmFull.Exception.Exception_DataAbort == ArmFull.Exception.Exception_NV2DataAbort ||
          (ArmFull.Exception.Exception_DataAbort == ArmFull.Exception.Exception_Watchpoint ||
            ArmFull.Exception.Exception_DataAbort == ArmFull.Exception.Exception_NV2Watchpoint))) = true := rfl
  refine ⟨result, t, ?_, ?_, ?_, ?_, ?_⟩
  · unfold AArch64_AbortSyndrome
    simp only [bind, EStateM.bind, created, pfar, Bool.not_false, pure, EStateM.pure, ite_true,
      dataSide, built, notTag, Bool.false_eq_true, ite_false, checkedIPA, result, record]
  · cases flag <;> exact kind
  · cases flag <;> rfl
  · cases flag <;> exact zeroExtend_self va
  · cases flag <;> exact hWnr

/-! ## Private Helper 2: FAR Written to `rec.vaddress` on Data Abort Entry -/

private theorem c1_copy_bank64_ne (l : Loc) (k : Bank_BitVec_64) (hne : l ≠ .bBitVec_64 k)
    (src dst : Regs) :
    (l.copy src dst).bank_BitVec_64 k = dst.bank_BitVec_64 k := by
  cases l with
  | bBitVec_64 j =>
    have hjk : j ≠ k := fun h => hne (congrArg Loc.bBitVec_64 h)
    simp [Loc.copy, hjk.symm]
  | field f => cases f <;> rfl
  | pstate p => cases p <;> rfl
  | _ => rfl

private theorem c1_restore_bank64_not_mem (fp : Footprint) (k : Bank_BitVec_64)
    (hnot : Loc.bBitVec_64 k ∉ fp) (src dst : Regs) :
    (fp.restore src dst).bank_BitVec_64 k = dst.bank_BitVec_64 k := by
  induction fp generalizing dst with
  | nil => rfl
  | cons l ls ih =>
    have hne : l ≠ .bBitVec_64 k := fun h => hnot (by rw [h]; exact List.mem_cons_self ..)
    have hnot' : Loc.bBitVec_64 k ∉ ls := fun h => hnot (List.mem_cons_of_mem l h)
    change (Footprint.restore ls src (l.copy src dst)).bank_BitVec_64 k = dst.bank_BitVec_64 k
    rw [ih hnot' (l.copy src dst), c1_copy_bank64_ne l k hne src dst]

section FarHelper
attribute [local irreducible] Footprint.restore

private theorem c1_far_eq_of_proj {fp : Footprint} {el : BitVec 2}
    (hnot : Loc.bBitVec_64 (IsaWitness.Std.Exception.farOf el) ∉ fp) {a b : State}
    (h : fp.restore default b.regs = fp.restore default a.regs) :
    b.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
      a.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) := by
  have h1 := congrArg (fun r : Regs => r.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el)) h
  rw [c1_restore_bank64_not_mem fp _ hnot, c1_restore_bank64_not_mem fp _ hnot] at h1
  exact h1

private theorem c1_far_eq_of_preserves {α : Type} {fp : Footprint} {el : BitVec 2}
    (hnot : Loc.bBitVec_64 (IsaWitness.Std.Exception.farOf el) ∉ fp) {act : SailM α}
    (hfr : Preserves (fun s : State => fp.restore default s.regs) act)
    {a b : State} {x : α} (h : act a = .ok x b) :
    b.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
      a.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) := by
  have e := hfr a; rw [h] at e; exact c1_far_eq_of_proj hnot e

private noncomputable def c1RepTailPost (except : ExceptionRecord) (target_el : BitVec 2) : SailM Unit := do
  if (except.ipavalid : Bool)
  then
    (do
      let w__2 ← (( do readReg Register.HPFAR_EL2 ) : SailM (BitVec 64) )
      writeReg Register.HPFAR_EL2 (Sail.BitVec.updateSubrange w__2 47 4
        (Sail.BitVec.extractLsb except.ipaddress 55 12))
      let w__5 ← (( do
        if ((← do (IsSecureEL2Enabled ())) : Bool)
        then (do let w__4 ← (( do (CurrentSecurityState ()) ) : SailM SecurityState ); (pure (((BEq.beq w__4 .SS_Secure) : Bool))))
        else (pure false) ) : SailM Bool )
      if (w__5 : Bool)
      then (do let w__6 ← (( do readReg Register.HPFAR_EL2 ) : SailM (BitVec 64) ); writeReg Register.HPFAR_EL2 (Sail.BitVec.updateSubrange w__6 63 63 except.NS))
      else (do let w__7 ← (( do readReg Register.HPFAR_EL2 ) : SailM (BitVec 64) ); writeReg Register.HPFAR_EL2 (Sail.BitVec.updateSubrange w__7 63 63 0#1)))
  else
    (do
      if ((target_el == EL2) : Bool)
      then (do let w__8 ← (( do readReg Register.HPFAR_EL2 ) : SailM (BitVec 64) ); let w__9 ← (( do (__UNKNOWN_bits 44) ) : SailM (BitVec 44) ); writeReg Register.HPFAR_EL2 (Sail.BitVec.updateSubrange w__8 47 4 w__9))
      else (pure (())))
  if (except.pavalid : Bool)
  then
    (do
      let faultaddr : (BitVec 64) := (Sail.BitVec.zeroExtend except.paddress.address 64)
      let w__10 ← (( do (HaveRME ()) ) : SailM Bool )
      let faultaddr : (BitVec 64) :=
        if (w__10 : Bool)
        then
          (let faultaddr : (BitVec 64) :=
            match except.paddress.paspace with
            | .PAS_Secure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b00#2)
            | .PAS_NonSecure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b10#2)
            | .PAS_Root => (Sail.BitVec.updateSubrange faultaddr 63 62 0b01#2)
            | .PAS_Realm => (Sail.BitVec.updateSubrange faultaddr 63 62 0b11#2)
          if ((BEq.beq except.exceptype .Exception_GPC) : Bool)
          then (Sail.BitVec.updateSubrange faultaddr 11 0 (Zeros (n := 12)))
          else faultaddr)
        else
          (BitVec.update faultaddr 63 (Bit (if ((BEq.beq except.paddress.paspace .PAS_NonSecure) : Bool) then 1#1 else 0#1)))
      (PFAR_set target_el faultaddr))
  else
    (do
      let w__14 ← (( do
        if ((← do (HavePFAR ())) : Bool) then (pure true)
        else (do (pure ((← do (HaveRME ())) && ((target_el == EL3) : Bool)))) ) : SailM Bool )
      if (w__14 : Bool)
      then (do let w__15 ← (( do (__UNKNOWN_bits 64) ) : SailM (BitVec 64) ); (PFAR_set target_el w__15))
      else (pure (())))

private def c1FarBank (s : State) :=
  (s.regs.bank_BitVec_64 .FAR_EL1, s.regs.bank_BitVec_64 .FAR_EL2)

private theorem c1FarBank_of_regs {α : Type} {act : SailM α}
    (h : Preserves (fun s : State => s.regs) act) : Preserves c1FarBank act :=
  fun s => congrArg (fun r : Regs => (r.bank_BitVec_64 .FAR_EL1, r.bank_BitVec_64 .FAR_EL2)) (h s)

private theorem c1_isSecureEL2_far : Preserves c1FarBank (IsSecureEL2Enabled ()) := by
  intro s; rw [IsaWitness.Std.Regime.isSecureEL2Enabled_run]; simp only [stateOf, c1FarBank]
  rw [IsaWitness.Std.Regime.isSecureEL2Enabled_regs]

private theorem c1_unknownBits_far (n : Nat) : Preserves c1FarBank (__UNKNOWN_bits n) := by
  intro s; unfold __UNKNOWN_bits
  simp only [Bind.bind, EStateM.bind, Functor.map, EStateM.map, occLabel, PreSail.occLabel,
    PreSail.undefined_bitvector_at, PreSail.chooseAt, EStateM.get, get, getThe,
    MonadStateOf.get, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
    Pure.pure, EStateM.pure, stateOf, c1FarBank]

private theorem c1_assert_far (b : Bool) (msg : String) : Preserves c1FarBank (ArmFull.assert b msg) := by
  intro s; cases b <;> rfl

private theorem c1_pfarSet_far (el : BitVec 2) (v : BitVec 64) : Preserves c1FarBank (PFAR_set el v) := by
  unfold PFAR_set
  refine bind_preserves _ _ _ ?_ (fun w => ?_)
  · refine bind_preserves _ _ _ (fun _ => rfl) (fun b => ?_)
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    exact bind_preserves _ _ _ (fun _ => rfl) (fun _ => fun _ => rfl)
  · refine bind_preserves _ _ _ (c1_assert_far _ _) (fun _ => ?_)
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
    intro s; rfl

private theorem c1_repTailPost_far (except : ExceptionRecord) (target_el : BitVec 2) :
    Preserves c1FarBank (c1RepTailPost except target_el) := by
  unfold c1RepTailPost; dsimp only
  have hjp : Preserves c1FarBank (if except.pavalid = true then
      (do
        let faultaddr : (BitVec 64) := (Sail.BitVec.zeroExtend except.paddress.address 64)
        let w__10 ← (( do (HaveRME ()) ) : SailM Bool )
        let faultaddr : (BitVec 64) :=
          if (w__10 : Bool)
          then
            (let faultaddr : (BitVec 64) :=
              match except.paddress.paspace with
              | .PAS_Secure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b00#2)
              | .PAS_NonSecure => (Sail.BitVec.updateSubrange faultaddr 63 62 0b10#2)
              | .PAS_Root => (Sail.BitVec.updateSubrange faultaddr 63 62 0b01#2)
              | .PAS_Realm => (Sail.BitVec.updateSubrange faultaddr 63 62 0b11#2)
            if ((BEq.beq except.exceptype .Exception_GPC) : Bool)
            then (Sail.BitVec.updateSubrange faultaddr 11 0 (Zeros (n := 12)))
            else faultaddr)
          else
            (BitVec.update faultaddr 63 (Bit (if ((BEq.beq except.paddress.paspace .PAS_NonSecure) : Bool) then 1#1 else 0#1)))
        (PFAR_set target_el faultaddr))
      else
      (do
        let w__14 ← (( do
          if ((← do (HavePFAR ())) : Bool) then (pure true)
          else (do (pure ((← do (HaveRME ())) && ((target_el == EL3) : Bool)))) ) : SailM Bool )
        if (w__14 : Bool)
        then (do let w__15 ← (( do (__UNKNOWN_bits 64) ) : SailM (BitVec 64) ); (PFAR_set target_el w__15))
        else (pure (())))) := by
    refine ite_preserves _ _ _ _ ?_ ?_
    · refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => c1_pfarSet_far target_el _)
    · refine bind_preserves _ _ _ ?_ (fun _ => ?_)
      · refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => ?_)
        refine ite_preserves _ _ _ _ (fun _ => rfl) ?_
        exact bind_preserves _ _ _ (fun _ => rfl) (fun _ => fun _ => rfl)
      · refine ite_preserves _ _ _ _ ?_ (fun _ => rfl)
        exact bind_preserves _ _ _ (c1_unknownBits_far 64) (fun _ => c1_pfarSet_far target_el _)
  refine ite_preserves _ _ _ _ ?_ ?_
  · refine bind_preserves _ _ _ ?_ (fun _ => hjp)
    refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => ?_)
    refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => ?_)
    refine bind_preserves _ _ _ ?_ (fun _ => ?_)
    · refine bind_preserves _ _ _ c1_isSecureEL2_far (fun _ => ?_)
      refine ite_preserves _ _ _ _ ?_ (fun _ => rfl)
      exact bind_preserves _ _ _ (c1FarBank_of_regs Iesb.currentSecurity_regs) (fun _ => fun _ => rfl)
    · refine ite_preserves _ _ _ _ ?_ ?_
      · exact bind_preserves _ _ _ (fun _ => rfl) (fun _ => fun _ => rfl)
      · exact bind_preserves _ _ _ (fun _ => rfl) (fun _ => fun _ => rfl)
  · refine bind_preserves _ _ _ ?_ (fun _ => hjp)
    refine ite_preserves _ _ _ _ ?_ (fun _ => rfl)
    refine bind_preserves _ _ _ (fun _ => rfl) (fun _ => ?_)
    exact bind_preserves _ _ _ (c1_unknownBits_far 44) (fun _ => fun _ => rfl)

private theorem c1_repTail_eq_far_post (except : ExceptionRecord) (target_el : BitVec 2)
    (hdata : except.exceptype = .Exception_DataAbort) :
    IsaWitness.Std.Exception.repTail except target_el =
      (FAR_set target_el except.vaddress >>= fun _ => c1RepTailPost except target_el) := by
  have hcond :
      (((BEq.beq except.exceptype .Exception_InstructionAbort) ||
        ((BEq.beq except.exceptype .Exception_PCAlignment) ||
          ((BEq.beq except.exceptype .Exception_DataAbort) ||
            ((BEq.beq except.exceptype .Exception_NV2DataAbort) ||
              ((BEq.beq except.exceptype .Exception_NV2Watchpoint) ||
                ((BEq.beq except.exceptype .Exception_GPC) ||
                  (BEq.beq except.exceptype .Exception_Watchpoint))))))) : Bool) = true := by
    rw [hdata]; rfl
  funext s
  unfold IsaWitness.Std.Exception.repTail c1RepTailPost
  dsimp only
  rw [hcond]
  simp only [ite_true]
  rfl

attribute [local irreducible] c1RepTailPost

private theorem c1_farSet_writes (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (v : BitVec 64) (s t : State) (h : FAR_set el v s = .ok () t) :
    t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) = v := by
  rcases hel with rfl | rfl
  · unfold FAR_set at h
    have h' : writeReg Register.FAR_EL1 v s = .ok () t := by simpa [EL1, EL2, EL3] using h
    injection h' with _ ht; subst ht; rfl
  · unfold FAR_set at h
    have h' : writeReg Register.FAR_EL2 v s = .ok () t := by simpa [EL1, EL2, EL3] using h
    injection h' with _ ht; subst ht; rfl

private theorem c1_seg4brbe_far (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (rec : ExceptionRecord) (ret : BitVec 64) (vo : Int)
    {a b : State} (h : IsaWitness.Std.Exception.seg4brbe el rec ret vo a = .ok () b) :
    b.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
      a.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) := by
  have hnot : Loc.bBitVec_64 (IsaWitness.Std.Exception.farOf el) ∉ IsaWitness.Std.Exception.brbeFp := by
    rcases hel with rfl | rfl <;> decide
  unfold IsaWitness.Std.Exception.seg4brbe at h
  simp only [Bind.bind, EStateM.bind, HaveBRBExt, IsaWitness.Std.Exception.isFeatureImplemented_run] at h
  cases hbrb : featureAt a.regs .FEAT_BRBE
  · simp only [hbrb, Bool.false_eq_true, ite_false, pure, EStateM.pure] at h
    injection h with _ hab; rw [hab]
  · simp only [hbrb, ite_true] at h
    obtain ⟨_, u0, h0, h1⟩ := IsaWitness.Std.Exception.bind_ok h
    simp only [pure, EStateM.pure] at h1
    injection h1 with _ hu0b; subst hu0b
    obtain ⟨base, u, hv, hbr⟩ := IsaWitness.Std.Exception.bind_ok h0
    have hvregs : u.regs = a.regs := by
      have e := IsaWitness.Std.Exception.Iesb.vbar_regs el a; rw [hv] at e; exact e
    have hbrfar := c1_far_eq_of_preserves hnot
      (IsaWitness.Std.Exception.Iesb.brbeEntry_frame rec ret
        (Sail.BitVec.extractLsb base 63 11 +++ integer_subrange vo 10 0) el rec.trappedsyscallinst) hbr
    rw [hbrfar, hvregs]

private theorem takeException_far_dataAbort
    (el : BitVec 2) (hel : el = 1#2 ∨ el = 2#2)
    (rec : ExceptionRecord) (hdata : rec.exceptype = .Exception_DataAbort)
    (ret : BitVec 64) (off : Int) (s : State)
    (hc : IsaWitness.Std.Exception.Iesb.EntryCtx el s) (hq : IsaWitness.Std.Exception.CatchQuiet s)
    (t : State)
    (hrun : AArch64_TakeException el rec ret off s = .error (.User (.Error_ExceptionTaken ())) t) :
    t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) = rec.vaddress := by
  have hne0 : el ≠ 0#2 := by rcases hel with rfl | rfl <;> decide
  have hnot_save : Loc.bBitVec_64 (IsaWitness.Std.Exception.farOf el) ∉ IsaWitness.Std.Exception.saveFootprint el := by
    rcases hel with rfl | rfl <;> decide
  have hnot_post : Loc.bBitVec_64 (IsaWitness.Std.Exception.farOf el) ∉ IsaWitness.Std.Exception.postFootprint := by
    rcases hel with rfl | rfl <;> decide
  obtain ⟨s2, u, w, hr, hm, hs, same⟩ :=
    IsaWitness.Std.Exception.Iesb.takeException_segment el rec ret off s t hc hq (.Error_ExceptionTaken ()) hrun
  have path : IsaWitness.Std.Exception.EntrySeg2 el rec ret off s (.Error_ExceptionTaken ()) w := ⟨s2, u, hr, hm, hs⟩
  obtain ⟨s2', u', vo, u3, spsr, u3', rec', u4, u5, u6, _, _, _, _, hrec', h4, h5, h6, hw6, -, -⟩ :=
    IsaWitness.Std.Exception.takeException_cuts_of_segment el rec ret off s hc hq (.Error_ExceptionTaken ()) w path
  have hrecEq : rec' = rec := by
    rw [hrec']
    unfold IsaWitness.Std.Exception.entryExc
    have hne3 : (el == 3#2) = false := by rcases hel with rfl | rfl <;> rfl
    simp only [hne3, Bool.and_false, Bool.false_eq_true, ite_false]
  rw [hrecEq] at h4 h5 h6
  have htregs : t.regs = u6.regs := (congrArg Prod.fst same).trans hw6
  have hfar5 : u5.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
      u4.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) :=
    c1_far_eq_of_preserves hnot_save (IsaWitness.Std.Exception.head5_save el hne0 rec ret off false vo spsr) h5
  have hfar6 : u6.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
      u5.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) :=
    c1_far_eq_of_preserves hnot_post (IsaWitness.Std.Exception.Iesb.post5_post el rec ret off vo spsr) h6
  rw [IsaWitness.Std.Exception.seg4pre_split] at h4
  obtain ⟨_, u4a, hrp, hbr⟩ := IsaWitness.Std.Exception.bind_ok h4
  have hfar4 : u4.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
      u4a.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) :=
    c1_seg4brbe_far el hel rec ret vo hbr
  have hrp' : AArch64_ReportException rec el u3' = .ok () u4a := by
    unfold IsaWitness.Std.Exception.seg4rep at hrp
    have hcond : (!((rec.exceptype == .Exception_IRQ) || (rec.exceptype == .Exception_FIQ))) = true := by
      rw [hdata]; rfl
    simp only [hcond, ite_true] at hrp
    exact hrp
  rw [IsaWitness.Std.Exception.report_split] at hrp'
  obtain ⟨_, u4h, _, hrt⟩ := IsaWitness.Std.Exception.bind_ok hrp'
  rw [c1_repTail_eq_far_post rec el hdata] at hrt
  obtain ⟨_, u4f, hfarSet, hpost⟩ := IsaWitness.Std.Exception.bind_ok hrt
  have hfarWritten : u4f.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) = rec.vaddress :=
    c1_farSet_writes el hel rec.vaddress u4h u4f hfarSet
  have hpostKeep : c1FarBank u4a = c1FarBank u4f := by
    have e := c1_repTailPost_far rec el u4f; rw [hpost] at e; exact e
  have hfarKept : u4a.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) =
      u4f.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) := by
    rcases hel with rfl | rfl
    · exact congrArg Prod.fst hpostKeep
    · exact congrArg Prod.snd hpostKeep
  rw [htregs, hfar6, hfar5, hfar4, hfarKept, hfarWritten]

end FarHelper

/-! ## Private Helper 3: `ad.fault.write = false` on Stage-1 Read Walk Fault -/

private theorem translateAddress_walkFault_write
    {s cut u : State} {va : BitVec 64} {acc : AccessDescriptor} {c : Translate.Cfg} {ad : AddressDescriptor}
    (scope : InScope s va acc c) (frame : Frame s cut)
    (hGpr : acc.acctype = .AccessType_GPR)
    (hRead : acc.read = true) (hWrite : acc.write = false)
    (hWalkFault : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = true ∨
      ∃ k l, (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).2 = .error (k, l))
    (hRun : AArch64_TranslateAddress va acc true 8 cut = .ok ad u) :
    ad.fault.write = false := by
  have scopeCut := inScope_same_regs_mem scope frame.1 frame.2.1
  have hMemEq : memOf cut = memOf s := by unfold memOf; rw [frame.2.1]
  have hWF : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = true ∨
      ∃ k l, (c.walkFrom (memOf cut) va 4 c.startLevel c.tableBase0 {}).2 = .error (k, l) := by
    rwa [hMemEq]
  have hk : acc.acctype = .AccessType_GPR ∨ acc.acctype = .AccessType_IFETCH ∨ acc.acctype = .AccessType_ASIMD :=
    Or.inl hGpr
  have hInv : Runs (AArch64_TranslateAddress va acc true 8) cut (fun res _ => res.fault.write = false) := by
    obtain ⟨wp0, F⟩ := cfgAt_facts scopeCut.cfg
    have hcss : RegsFrameOk (CurrentSecurityState ()) cut :=
      RegsFrameOk.ofEvalTo (EvalTo.ofDetH (css_det cut) scopeCut.curSS rfl)
    have hreg : EvalTo (TranslationRegime acc.el) cut c.regime := by
      rw [scopeCut.el0]; exact EvalTo.ofDetH (regime0_det cut) F.regime rfl
    have hrme : EvalTo (HaveRME ()) cut false := EvalTo.ofDetH (rme_det cut) F.rme rfl
    unfold AArch64_TranslateAddress
    refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) rfl fun t1 f1 => ?_)
    simp only [scopeCut.noSPE, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    refine Runs.bind (Runs.evalTo hreg f1.1 fun t2 f2 => ?_)
    refine Runs.bind (Runs.regsFrameOk (startInfo_ok cut hcss c.regime F.v1 _ _ _ _) (f2.1.trans f1.1) fun tsi t3 f3 => ?_)
    refine Runs.bind (Runs.startT tsi fun t4 e4 => ?_)
    have ht4 : t4.regs = cut.regs := e4.1.trans (f1.trans (f2.trans f3)).1
    have hm4_t : t4.mem = cut.mem := e4.2.1.trans (f1.trans (f2.trans f3)).2.1
    have hFull : Runs (AArch64_FullTranslate va acc true) t4
        (fun res st => IsFault res = true ∧ res.fault.write = false ∧ st.regs = cut.regs) := by
      unfold AArch64_FullTranslate
      refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ u1 g1 => ?_)
      refine Runs.bind (Runs.evalTo hreg (g1.1.trans ht4) fun u2 g2 => ?_)
      have hNoF : RegsQ (NoFault__1 acc) cut (fun f => f.statuscode = .Fault_None ∧ f.write = false) := by
        unfold NoFault__1
        refine RegsQ.bindF (RegsFrameOk.ofFrameOk (by frame_tac2)) (fun _ => ?_)
        refine RegsQ.bindQ (gpcNoFault_q cut) (fun _ _ => ?_)
        exact RegsQ.pure ⟨rfl, by simp [hRead, hWrite]⟩
      refine Runs.bind (Runs.regsQ hNoF (g2.1.trans (g1.1.trans ht4)) fun f u3 g3 hf => ?_)
      refine Runs.bind (Runs.frameOk (by frame_tac2) fun _ u4 g4 => ?_)
      have hu4 : u4.regs = cut.regs := (g1.trans (g2.trans (g3.trans g4))).1.trans ht4
      have hm4 : u4.mem = cut.mem := (g1.trans (g2.trans (g3.trans g4))).2.1.trans hm4_t
      have hS1 : Runs (AArch64_S1Translate f c.regime va true acc) u4
          (fun r st => (r.1.statuscode != .Fault_None) = true ∧ r.1.write = false ∧ st.regs = cut.regs) := by
        rw [funext (Loop.StageLoopBodies.s1_source f c.regime va true acc)]
        refine Runs.run ?_
        simp only []
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a1 b1 =>
          RunsE.liftFrame (FrameOk.undefAccD _) fun da a2 b2 => ?_))
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a3 b3 =>
          RunsE.liftFrame (FrameOk.undefBool _) fun bl1 a4 b4 => ?_))
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a5 b5 =>
          RunsE.liftFrame (FrameOk.undefBool _) fun bl2 a6 b6 => ?_))
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a7 b7 =>
          RunsE.liftFrame (FrameOk.undefTLBL _) fun _ a8 b8 => ?_))
        have B8 : Frame u4 a8 := b1.trans (b2.trans (b3.trans (b4.trans (b5.trans (b6.trans (b7.trans b8))))))
        have ha8 : a8.regs = cut.regs := B8.1.trans hu4
        have hen : EvalTo (AArch64_S1Enabled c.regime acc.acctype) cut true :=
          EvalTo.ofDetH (s1en_det _ F.v1 _ cut) scopeCut.s1on rfl
        refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hen ha8 fun a9 b9 => ?_))
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        have ha9 : a9.regs = cut.regs := b9.1.trans ha8
        rw [scopeCut.nonsecure]
        obtain ⟨w, a10, hwpRun, b10, hw⟩ := wp_det F rfl a9 ha9
        refine RunsE.bind (RunsE.lift ⟨w, a10, hwpRun, ?_⟩)
        have hd128 : w.d128 = 0#1 := by
          have hp := hw; simp only [wpProj, Prod.mk.injEq] at hp
          obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, p13, -⟩ := hp
          have zero := F.zero; simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at zero
          rw [p13, zero.1]
        have H : L4Hyp cut cut va c wp0 w := ⟨F, rfl, hw, disch_ok _ F.v1 va a9 w a10 hwpRun hd128,
          ⟨scopeCut.execEL0, scopeCut.aarch64, scopeCut.aa64el0, scopeCut.noA32⟩⟩
        have ha10 : a10.regs = cut.regs := b10.1.trans ha9
        obtain ⟨mn, mx, hmn, hmx, h3, h4⟩ := txsz_eval H
        refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hmn ha10 fun a11 b11 => ?_))
        have ha11 : a11.regs = cut.regs := b11.1.trans ha10
        refine RunsE.bind (RunsE.lift (Runs.ofEvalTo hmx ha11 fun a12 b12 => ?_))
        have ha12 : a12.regs = cut.regs := b12.1.trans ha11
        refine RunsE.bind (RunsE.lift (Runs.ofEvalTo (txszFaults_eval H) ha12 fun a13 b13 => ?_))
        have ha13 : a13.regs = cut.regs := b13.1.trans ha12
        simp only [Bool.false_eq_true, ite_false]
        rw [txsz_clamp w mn mx h3 h4, H.vaOOR acc true, H.e0pd, scopeCut.el0]
        simp only [beq_self_eq_true, Bool.true_and]
        by_cases hv : c.vaOutOfRange (accessOf acc true) va = true
        · simp only [hv, ite_true]
          refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad0 a14 b14 => RunsE.pure ?_)
          exact ⟨rfl, hf.2, b14.1.trans ha13⟩
        simp only [hv, Bool.false_eq_true, ite_false]
        by_cases he : c.e0pd = true
        · simp only [he, ite_true]
          refine RunsE.bind (RunsE.liftFrame FrameOk.unkAD fun ad0 a14 b14 => RunsE.pure ?_)
          exact ⟨rfl, hf.2, b14.1.trans ha13⟩
        simp only [he, Bool.false_eq_true, ite_false]
        have htme : ∀ st : State, HaveTME () st = .ok (featureAt st.regs .FEAT_TME) st := fun st => by
          unfold HaveTME; exact isFeatureImplemented_run _ _
        have hsve : ∀ st : State, HaveSVE () st = .ok (featureAt st.regs .FEAT_SVE) st := fun st => by
          unfold HaveSVE; exact isFeatureImplemented_run _ _
        obtain ⟨htr, hnf, hff, -⟩ := scopeCut.plain
        refine RunsE.bind (RunsE.bind (RunsE.lift ⟨_, a13, htme a13, ?_⟩))
        dsimp only; simp only [pure_bind, htr, Bool.and_false]
        refine RunsE.pure ?_; simp only [Bool.false_eq_true, ite_false]
        refine RunsE.bind (RunsE.bind (RunsE.lift ⟨_, a13, hsve a13, ?_⟩))
        dsimp only; simp only [hnf, hff, Bool.false_and, Bool.and_false, Bool.or_false]
        refine RunsE.pure ?_; simp only [Bool.false_eq_true, ite_false]
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a14 b14 =>
          RunsE.liftFrame (FrameOk.undefAD _) fun dip a15 b15 => ?_))
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a16 b16 =>
          RunsE.liftFrame (FrameOk.undefTTWS _) fun ws a17 b17 => ?_))
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a18 b18 =>
          RunsE.liftFrame (FrameOk.undefBvAt _ _) fun desc a19 b19 => ?_))
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a20 b20 =>
          RunsE.liftFrame (FrameOk.undefBvAt _ _) fun nd a21 b21 => ?_))
        refine RunsE.bind (RunsE.bind (RunsE.liftFrame (FrameOk.occ _) fun _ a22 b22 =>
          RunsE.liftFrame (FrameOk.undefBvAt _ _) fun md a23 b23 => ?_))
        have B23 : Frame u4 a23 := B8.trans (b9.trans (b10.trans (b11.trans (b12.trans (b13.trans
          (b14.trans (b15.trans (b16.trans (b17.trans (b18.trans (b19.trans (b20.trans (b21.trans (b22.trans b23))))))))))))))
        have ha23 : a23.regs = cut.regs := B23.1.trans hu4
        have hm23 : a23.mem = cut.mem := B23.2.1.trans hm4
        rw [s1_body_clamp c.regime va true acc w mn mx h3 h4]
        have hvf : c.vaOutOfRange (accessOf acc true) va = false := Bool.eq_false_iff.mpr hv
        have hef : c.e0pd = false := Bool.eq_false_iff.mpr he
        by_cases hepd : c.epd = true
        · refine RunsE.bind (s1loop_epd H scopeCut ⟨_, hvf⟩ true hepd _ _ _ _ _ _ _ _ _ a23 ha23 fun _ _ hfr => ?_)
          exact ⟨rfl, hf.2, hfr.1.trans ha23⟩
        · have hepf : c.epd = false := Bool.eq_false_iff.mpr hepd
          have hpre : (c.epd || c.vaOutOfRange (accessOf acc true) va || c.e0pd) = false := by
            simp [hepf, hvf, hef]
          rcases hWF with hpreT | ⟨k0, l0, hErr⟩
          · rw [hpre] at hpreT; cases hpreT
          · refine RunsE.bind (RunsE.mono
              (s1loop H scopeCut hk true hpre _ _ _ _ _ _ _ _ _ (by exact hf.1) a23 ha23 hm23
                (Pok := fun _ _ => False)
                (Pth := fun r st => (r.1.statuscode != .Fault_None) = true ∧ r.1.write = false ∧ st.regs = cut.regs)
                (fun k _ _ _ _ _ hfr _ => ⟨by cases k <;> rfl, hf.2, hfr.1.trans ha23⟩)
                (fun H' => accTTE_ok H' acc)
                (fun _ _ hx => by
                  obtain ⟨_, _, _, _, _, _, _, _, _, _, hw, _⟩ := hx
                  have hma : memOf a23 = memOf cut := by unfold memOf; rw [hm23]
                  rw [hma, hErr] at hw; cases hw))
              (fun _ _ h => False.elim h) (fun _ _ h => h))
      refine Runs.bind (Runs.mono hS1 fun r u5 hr => ?_)
      simp only [hr.1, ite_true]
      obtain ⟨res, u6, hcf, g6, hres⟩ := createFaulty_q va r.1 cut u5 hr.2.2
      exact ⟨res, u6, hcf, by rw [IsFault, hres]; exact hr.1, by rw [hres]; exact hr.2.1, g6.1.trans hr.2.2⟩
    refine Runs.bind (Runs.mono hFull fun res u5 hres => ?_)
    have hnotF : (!IsFault res) = false := by rw [hres.1]; rfl
    simp only [hnotF, Bool.false_and, Bool.false_eq_true, ite_false, pure_bind]
    refine Runs.bind (Runs.bind (Runs.evalTo hrme hres.2.2 fun u6 g6 => ?_))
    simp only [Bool.false_and, Bool.false_eq_true, ite_false]
    refine Runs.pure ?_
    simp only [Bool.false_eq_true, ite_false, pure_bind, hnotF, Bool.false_and]
    have hu6 : u6.regs = cut.regs := g6.1.trans hres.2.2
    refine Runs.bind (Runs.evalTo (EvalTo.readPure _ _) hu6 fun u7 g7 => ?_)
    simp only [scopeCut.noSPE, Bool.false_and, Bool.false_eq_true, ite_false]
    refine Runs.bind (Runs.endT _ fun u8 _ => ?_)
    exact Runs.pure hres.2.1
  obtain ⟨ad', u', hRun', hW⟩ := hInv
  rw [hRun] at hRun'
  injection hRun' with hAdEq _
  subst hAdEq
  exact hW

/-! ## Private Helper 4: Data Abort Handoff with `FAR = va` and `WnR = 0` -/

private theorem dataAbort_handoff_wnr (va : BitVec 64) (fault : FaultRecord) (s : State)
    (user : Debug.UserCtx s) (shape : TranslationFaultShape fault)
    (hGpr : fault.access.acctype = .AccessType_GPR)
    (hNoAtomic : fault.access.atomicop = false)
    (hRead : fault.write = false)
    (noNv2 : featureAt s.regs .FEAT_NV2 = false) (noPfar : featureAt s.regs .FEAT_PFAR = false) :
    Lead (AArch64_Abort va fault) s (fun action => ∃ record : ExceptionRecord,
      record.exceptype = .Exception_DataAbort ∧ record.pavalid = false ∧
      record.vaddress = va ∧ record.syndrome.getLsbD 6 = false ∧
      action = (take_exception (some fault) >>= fun _ =>
        AArch64_TakeException (abortTarget (el2Enabled s).1
          ((Register.HCR_EL2.get s.regs).getLsbD 27) false) record s.regs._PC 0)) := by
  have data : (fault.access.acctype == .AccessType_IFETCH) = false := by rw [hGpr]; rfl
  unfold AArch64_Abort
  refine lr (same_refl' s) (rq_isDebugException s fault shape) fun t same => ?_
  have hg : (fault.gpcf.gpf != GPCF.GPCF_None) = false := by rw [shape.noGpc]; rfl
  simp only [Bool.false_eq_true, ite_false, hg, pure_bind, data]
  have atUser : Debug.UserCtx t := userCtx_congr user same.1
  have pc : t.regs._PC = s.regs._PC := by rw [same.1]
  have el2 : (el2Enabled t).1 = (el2Enabled s).1 :=
    el2Enabled_congr s t same.1 user.noAArch32Above.2.2
  have route : Register.HCR_EL2.get t.regs = Register.HCR_EL2.get s.regs := by rw [same.1]
  have nv2 : RQ t (HaveNV2Ext ()) false := by
    have exactRun := rq_nv2 t
    rwa [same.1, noNv2] at exactRun
  refine lead_mono (dataAbortEntryV21 va fault t _ false _ shape.noGpc (Or.inl atUser.el0)
    (rq_isExternalAbort t fault shape) nv2 (rq_rme t)
    (rq_el2Enabled t atUser.noAArch32Above.2.2) (rq_isSecondStage t fault shape)
    (fun u before => keeps_absyn _ _ _ _ u (userCtx_congr atUser before.1) shape)) ?_
  rintro _ ⟨actual, u, frame, ⟨returned, ran, _, _, _, _⟩, rfl⟩
  obtain ⟨record, final, sourceEq, kind, valid, hva, hwnr⟩ := dataSyndrome_record_wnr u fault va _ shape
    (by rw [frame.1, same.1]; exact noPfar) hGpr hNoAtomic hRead
  have equal := (EStateM.Result.ok.inj (sourceEq.symm.trans ran)).1
  subst actual
  exact ⟨record, kind, valid, hva, hwnr, by rw [pc, el2, route]⟩

private theorem c1_eod_ok_of_noBti (s : State) (nrw : s.regs.PSTATE.nRW = 0#1)
    (aa64 : featureAt s.regs .FEAT_AA64EL0 = true) (noBti : s.regs.PSTATE.BTYPE = 0#2) :
    __ArmCertEndOfDecode () s = .ok () s := by
  cases hbti : featureAt s.regs .FEAT_BTI
  · exact eod_off s hbti
  · rw [eod_on_btc s hbti nrw aa64, btc_run s hbti nrw aa64]
    have hbf : btiFault s = false := by unfold btiFault; simp [noBti]
    simp [hbf]

/-! ## Main Theorem: Pilot C1 (`LDR` Mid-Instruction Data Abort Through `__TopLevel ()`) -/

/-- **Pilot C1:** A 64-bit unsigned-offset `LDR` (`LdrImmU.encode x`, `x.v = 1#1`, `x.Rn ≠ 31#5`)
whose aligned data read at `va = rd64 x.Rn s.regs + LdrImmU.offset x` hits a stage-1 walk fault
mid-instruction traps to `.dataAbort` at EL1 or EL2 through `__TopLevel ()`, with
`FAR_EL1`/`FAR_EL2 = va` and `ESR` ISS WnR bit 6 = `false` (read). -/
theorem pilotC1_ldrImm_dataAbort {real : Type} [SailReal real] [SailReal.Laws real]
    (x : LdrImmU.Fields) (hx64 : x.v = 1#1) (hxRn : x.Rn ≠ 31#5)
    (s : State) (c : Translate.Cfg)
    (hready : UserReadyCycle s)
    (hbtt : UserView.BttNotReset s.regs)
    (hscope : UserView.FetchScope s)
    (hns : UserView.NonSecureCycle s.regs)
    (hnoBti : s.regs.PSTATE.BTYPE = 0#2)
    (hword : UserView.fetchWord? s s.regs._PC = some (LdrImmU.encode x))
    (hnoInt : ∃ req s0 s1, UserView.cycleDraws s = .ok req s0 ∧ TakePendingInterrupts req s0 = .ok false s1)
    (hsyncCfg : UserView.CycleSynchronousEntryConfig s.regs)
    (hLse2 : featureAt s.regs .FEAT_LSE2 = true)
    (hNoMte2 : featureAt s.regs .FEAT_MTE2 = false)
    (hNoNv2 : featureAt s.regs .FEAT_NV2 = false)
    (hAligned : IsAligned__1 (rd64 x.Rn s.regs + LdrImmU.offset x) 8 = true)
    (hDataCfg : Translate.cfgAt s (rd64 x.Rn s.regs + LdrImmU.offset x) = some c)
    (hDataS1 : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) s = some true)
    (hDataWalkMem : ∀ pa ∈ (c.walkFrom (Translate.memOf s) (rd64 x.Rn s.regs + LdrImmU.offset x) 4 c.startLevel c.tableBase0 {}).1,
      (∀ i < 8, Translate.isMMIO (pa + i) = false) ∧ pa + 8 < 2 ^ 56 ∧ ∀ i < 8, (s.mem[pa + i]?).isSome)
    (hFetchNoUpd : ∀ c0 pa u, Translate.cfgAt s s.regs._PC = some c0 →
      Translate.okResult (Translate.translate c0 (Translate.memOf s) UserView.fetchAccess s.regs._PC) = some (pa, u) →
      u = none)
    (hWalkFault : (c.epd || c.vaOutOfRange { write := false, read := true, fetch := false, aligned := true }
        (rd64 x.Rn s.regs + LdrImmU.offset x) || c.e0pd) = true ∨
      ∃ k l, (c.walkFrom (Translate.memOf s) (rd64 x.Rn s.regs + LdrImmU.offset x) 4 c.startLevel c.tableBase0 {}).2 =
        .error (k, l)) :
    let va := rd64 x.Rn s.regs + LdrImmU.offset x
    ∃ (t tEntry evState : State) (el : BitVec 2) (rec : ExceptionRecord),
      (__TopLevel (real := real) () : SailM Unit) s = .ok () t ∧
      UserView.userEnd tEntry = .ok () t ∧
      (el = 1#2 ∨ el = 2#2) ∧
      ExceptionClass.ofException rec.exceptype = .dataAbort ∧
      rec.syndrome.getLsbD 6 = false ∧
      t.regs.PSTATE.EL = el ∧
      t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) = va ∧
      IsaWitness.Std.Exception.Iesb.Receipt IsaWitness.Std.Exception.Iesb.entrySub el rec s.regs._PC 0 evState tEntry ∧
      ExceptionReceiptOutcome .dataAbort evState tEntry := by
  dsimp only
  let va := rd64 x.Rn s.regs + LdrImmU.offset x
  -- 1. Prefix: s → s0 → s1 → sPref → sAddr
  have hStepInit : UserView.StepReady s := userReadyCycle_to_stepReady hready hbtt
  obtain ⟨req, drawn, s0, s1, sPref, sAddr, hDraws, hPend, hPref, hAddr,
    hStepAddr, hScopeAddr, hReadyAddr, hPcAddr, hPsAddr, hFiAddr, hScrAddr,
    hItAddr, hSsAddr, hMemAddr, hCfgAddr, hWordAddr⟩ :=
    prefix_chain s hready hbtt hscope hnoInt
  have hSame1 : Same s s1 := takePending_false_same hStepInit.user.aarch64 (cycleDraws_state hDraws ▸ hPend)
  have hStep1 := (takePending_false_ready hStepInit hscope (cycleDraws_state hDraws ▸ hPend)).1
  have hScope1 := (takePending_false_ready hStepInit hscope (cycleDraws_state hDraws ▸ hPend)).2
  have hPrefEq := CyclePrefix.userPrefix_state hStep1.cycle.edesrZero hPref
  have hAddrEq : sAddr = { sPref with regs := { sPref.regs with ShouldAdvanceIT := false, ShouldAdvanceSS := true } } := by
    have hr := userFetchAddr_run sPref (CyclePrefix.userPrefix_ready hStep1 hScope1 hPref).1.user.aarch64
    rw [hAddr] at hr; exact (EStateM.Result.ok.inj hr).2
  have hGprAddr : sAddr.regs.gpr = s.regs.gpr := by
    rw [hAddrEq, hPrefEq]; change s1.regs.gpr = s.regs.gpr; exact congrArg Regs.gpr hSame1.1
  have h64Addr : sAddr.regs.bank_BitVec_64 = s.regs.bank_BitVec_64 := by
    rw [hAddrEq, hPrefEq]; change s1.regs.bank_BitVec_64 = s.regs.bank_BitVec_64; exact congrArg Regs.bank_BitVec_64 hSame1.1
  have hIntAddr : sAddr.regs.bank_Int = s.regs.bank_Int := by
    rw [hAddrEq, hPrefEq]; change s1.regs.bank_Int = s.regs.bank_Int; exact congrArg Regs.bank_Int hSame1.1
  -- 2. S4 mapped fetch: sAddr → sFetch
  have hWordAtAddr : UserView.fetchWord? sAddr sAddr.regs._PC = some (LdrImmU.encode x) := by
    rw [hPcAddr, hWordAddr]; exact hword
  obtain ⟨sFetch, cFetch, paFetch, uFetch, hFetch, hCfgFetch, hOkFetch, hFetchRegs, hFetchMemUpd, _⟩ :=
    s4_fetchInstr_mapped sAddr hScopeAddr (LdrImmU.encode x) hWordAtAddr
  have hUFetchNone : uFetch = none := by
    have hcfgS : Translate.cfgAt s s.regs._PC = some cFetch := by rw [← hCfgAddr, ← hPcAddr]; exact hCfgFetch
    have hmemS : Translate.memOf sAddr = Translate.memOf s := by unfold Translate.memOf; rw [hMemAddr]
    rw [hmemS, hPcAddr] at hOkFetch
    exact hFetchNoUpd cFetch paFetch uFetch hcfgS hOkFetch
  have hFetchMem : sFetch.mem = sAddr.mem := by rw [hFetchMemUpd, hUFetchNone]; rfl
  have hStepFetch : UserView.StepReady sFetch := by
    obtain ⟨t', hF', hSt', _⟩ :=
      CycleExecuteFrames.fetch_success_ready_config sAddr hStepAddr hScopeAddr (LdrImmU.encode x) hWordAtAddr
    have hteq : t' = sFetch := (EStateM.Result.ok.inj (hF'.symm.trans hFetch)).2
    rwa [← hteq]
  have hReadyFetch : UserReadyCycle sFetch := by
    have h64 : sFetch.regs.bank_BitVec_64 = sAddr.regs.bank_BitVec_64 := by rw [hFetchRegs]; rfl
    have h32 : sFetch.regs.bank_BitVec_32 = sAddr.regs.bank_BitVec_32 := by rw [hFetchRegs]; rfl
    have hInt : sFetch.regs.bank_Int = sAddr.regs.bank_Int := by rw [hFetchRegs]; rfl
    have hFi : sFetch.regs.FeatureImpl = sAddr.regs.FeatureImpl := by rw [hFetchRegs]; rfl
    have hTs : sFetch.regs.TSTATE = sAddr.regs.TSTATE := by rw [hFetchRegs]; rfl
    have hSpe : sFetch.regs.bank_Bool .SPESampleInFlight = sAddr.regs.bank_Bool .SPESampleInFlight := by
      rw [hFetchRegs]; simp [fetchRegs, Register.InGuardedPage, Register.__InstructionStep,
        Register.BTypeCompatible, Regs.ref_Bool, RegMap.set]
    have hKerFetch : KernelMaintainedCfg sFetch.regs := by
      refine ⟨?_, ?_, mair_congr hFi (by rw [h64]) (by rw [h64]) (by rw [h64]) hReadyAddr.cfg.software.mair,
        EL0E0pd1.congr64 hFi h64 (by rw [h32]) hReadyAddr.cfg.software.e0pd1⟩
      · intro a ha
        have hold := hReadyAddr.cfg.software.atoms a ha
        simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simpa [Atom.holds, h32, h64, hSpe] using hold
      · rcases hReadyAddr.cfg.software.edscrNonDebug with h1 | h2
        · exact Or.inl (by simpa [Atom.holds, h32] using h1)
        · exact Or.inr (by simpa [Atom.holds, h32] using h2)
    exact {
      el0 := hStepFetch.user.el0
      aarch64 := hStepFetch.user.aarch64
      aa64el0 := hStepFetch.user.aa64el0
      noAArch32Above := hStepFetch.user.noAArch32Above
      implementationParameters := by
        have hfeat : ∀ f, featureAt sFetch.regs f = featureAt sAddr.regs f := fun f => by simp [featureAt, hFi]
        have hsve : sFetch.regs.bank_Int .__max_implemented_sveveclen = sAddr.regs.bank_Int .__max_implemented_sveveclen :=
          congrFun hInt .__max_implemented_sveveclen
        have hsme : sFetch.regs.bank_Int .__max_implemented_smeveclen = sAddr.regs.bank_Int .__max_implemented_smeveclen :=
          congrFun hInt .__max_implemented_smeveclen
        simpa [ImplementationParametersWellFormed, maximumNonStreamingVectorLength,
          Register.__max_implemented_sveveclen, Register.__max_implemented_smeveclen,
          Regs.ref_Int, hsve, hsme, hfeat] using hReadyAddr.implementationParameters
      securityEncoding := hStepFetch.user.securityEncoding
      census := censusReady_of_fields hFi hInt (by rw [h64]) (by rw [h64]) (by rw [h64])
        (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64])
        (by rw [h64]) (by rw [h64]) (by rw [h64]) (by rw [h64]) hReadyAddr.census
      seeClean := by rw [show Register.SEE.get sFetch.regs = Register.SEE.get sAddr.regs from by rw [hFetchRegs]; rfl]; exact hReadyAddr.seeClean
      noTx := by
        have hfeat : featureAt sFetch.regs .FEAT_TME = featureAt sAddr.regs .FEAT_TME := by simp [featureAt, hFi]
        rw [hfeat, hTs]; exact hReadyAddr.noTx
      cfg := {
        software := hKerFetch
        debugOff := hStepFetch.off
        catchQuiet := by unfold IsaWitness.Std.Exception.CatchQuiet; rw [h64]; exact hReadyAddr.cfg.catchQuiet
        cycleReady := hStepFetch.cycle
      }
    }
  -- 3. userMid: sFetch → sMid
  have hItFetch : Register.ShouldAdvanceIT.get sFetch.regs = false := by rw [hFetchRegs]; exact hItAddr
  have hSsFetch : Register.ShouldAdvanceSS.get sFetch.regs = true := by rw [hFetchRegs]; exact hSsAddr
  obtain ⟨sMid, hMid, hStepMid, hReadyMid, hPcMid, hPsMid, hFiMid, hScrMid,
    hEncMid, hBtMid, hItMid, hSsMid⟩ :=
    userMid_chain sFetch (LdrImmU.encode x) hStepFetch hReadyFetch hItFetch hSsFetch
  have hV1Data := (Translate.Proof.cfgAt_facts hDataCfg).choose_spec.v1
  have hS1Same : ∀ {u v : State}, v.regs = u.regs →
      Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) v =
      Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) u := fun {u v} hr =>
    Translate.Proof.runVal_same_regs (Translate.Proof.s1en_det c.regime hV1Data .AccessType_GPR u) hr
  have hMidFrame : sMid.mem = s.mem ∧ sMid.regs.gpr = s.regs.gpr ∧
      (∀ k ∈ ([.SCR_EL3, .SCTLR_EL1, .SCTLR_EL2, .SCTLR_EL3, .HCR_EL2] : List Bank_BitVec_64),
        sMid.regs.bank_BitVec_64 k = s.regs.bank_BitVec_64 k) ∧
      sMid.regs.bank_Int .__supported_pa_size = s.regs.bank_Int .__supported_pa_size ∧
      Translate.cfgAt sMid va = Translate.cfgAt sFetch va ∧
      Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) sMid =
        Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) sFetch := by
    have emulator : __CheckForEmulatorTermination .__A64 (LdrImmU.encode x) sFetch = .ok () sFetch := by
      have off : (readReg Register.__emulator_termination_opcode : SailM (Option (BitVec 32))) sFetch = .ok none sFetch := by
        change EStateM.Result.ok (Register.__emulator_termination_opcode.get sFetch.regs) sFetch = _
        rw [show Register.__emulator_termination_opcode.get sFetch.regs = none from hStepFetch.cycle.emulatorOff]
      simp only [__CheckForEmulatorTermination, bind, EStateM.bind, off, pure, EStateM.pure]
    obtain ⟨a, hPmu, hMemA, hTagsA, hEvA, _, hRestA⟩ :=
      Debug.Off.pmu_quiet sFetch hStepFetch.off hStepFetch.user PMU_EVENT_INST_SPEC
    have hDbgA := success_projection CycleExecuteFrames.readinessDebug _
      (pmu_readinessDebug PMU_EVENT_INST_SPEC) sFetch a () hPmu
    have hStepA := stepReady_of_quiet hStepFetch hMemA hTagsA hEvA hRestA hDbgA
    have hPatchA : bookkeepingReg.set a.regs sFetch.regs = a.regs :=
      CycleExecuteFrames.ambientPatch hRestA (congrArg Prod.fst hDbgA)
        (congrArg (fun q => q.2.1) hDbgA) (congrArg (fun q => q.2.2) hDbgA)
    let aFlags : State := CycleExecuteFrames.midFlags a
    have hEqFlags : W bookkeepingReg aFlags.regs a = aFlags := c1_midFlags_book a
    have hPatchAF : bookkeepingReg.set aFlags.regs a.regs = aFlags.regs := congrArg (fun u : State => u.regs) hEqFlags
    have hStepFlags : StepReady aFlags := by rw [← hEqFlags]; exact stepReady_bookkeeping _ _ hStepA
    obtain ⟨cond, hCond⟩ := CycleExecuteFrames.defaultCondition aFlags .__A64
    let b : State := bumpState 7631 aFlags
    have hStepB : StepReady b := stepReady_of_same (s := aFlags) (t := b) ⟨rfl, rfl, rfl, rfl⟩ hStepFlags
    let bRec : State := CycleExecuteFrames.recordInstr b .__A64 (LdrImmU.encode x) cond
    have hEqRec : W bookkeepingReg bRec.regs b = bRec := by
      simp [W, bookkeepingReg, bRec, CycleExecuteFrames.recordInstr,
        Register.__currentCond, Register.__ThisInstr, Register.__ThisInstrEnc,
        Regs.ref_BitVec_4, Regs.ref_BitVec_32, UserView.LocAlg.regmap_set_self]
    have hPatchBR : bookkeepingReg.set bRec.regs b.regs = bRec.regs := congrArg (fun u : State => u.regs) hEqRec
    have hStepRec : StepReady bRec := by rw [← hEqRec]; exact stepReady_bookkeeping _ _ hStepB
    obtain ⟨sMid', hSpe, hMemM, _, _, _, hRestM⟩ := Debug.Off.spePre_quiet bRec hStepRec.off
    have hDbgM := success_projection CycleExecuteFrames.readinessDebug _
      (CycleExecuteFrames.spePre_readinessDebug ()) bRec sMid' () hSpe
    have hPatchM : bookkeepingReg.set sMid'.regs bRec.regs = sMid'.regs :=
      CycleExecuteFrames.ambientPatch hRestM (congrArg Prod.fst hDbgM)
        (congrArg (fun q => q.2.1) hDbgM) (congrArg (fun q => q.2.2) hDbgM)
    have hMid' : userMid .__A64 (LdrImmU.encode x) sFetch = .ok () sMid' := by
      unfold userMid
      simp only [bind, EStateM.bind, emulator, hPmu]
      change ((__DefaultCond .__A64 >>= fun c =>
        __SetThisInstrDetails .__A64 (LdrImmU.encode x) c >>= fun _ => SPEPreExecution ()) aFlags) = _
      simp only [bind, EStateM.bind, hCond]
      have hDet : __SetThisInstrDetails .__A64 (LdrImmU.encode x) cond b = .ok () bRec := rfl
      rw [hDet]
      exact hSpe
    have hEqM : sMid = sMid' := (EStateM.Result.ok.inj (hMid.symm.trans hMid')).2
    subst hEqM
    have hBookStep : ∀ (u v : State), bookkeepingReg.set v.regs u.regs = v.regs →
        v.regs.gpr = u.regs.gpr ∧
        (∀ k ∈ ([.SCR_EL3, .SCTLR_EL1, .SCTLR_EL2, .SCTLR_EL3, .HCR_EL2] : List Bank_BitVec_64),
          v.regs.bank_BitVec_64 k = u.regs.bank_BitVec_64 k) ∧
        v.regs.bank_Int .__supported_pa_size = u.regs.bank_Int .__supported_pa_size ∧
        Translate.cfgAt v va = Translate.cfgAt u va ∧
        Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) v =
          Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) u := by
      intro u v hPatch
      refine ⟨by rw [← hPatch]; rfl, ?_, by rw [← hPatch]; rfl, ?_, ?_⟩
      · intro k hk
        rw [← hPatch]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hk with rfl | rfl | rfl | rfl | rfl <;>
          simp [bookkeepingReg, RegMap.set]
      · rw [cfgAt_regs_only (W bookkeepingReg v.regs u) v va hPatch.symm, BookScope.cfgAt_Book]
      · rw [hS1Same (u := W bookkeepingReg v.regs u) (v := v) hPatch.symm]
        exact FetchCongr.runVal_write ((CycleExecuteFrames.BookKeep.iff _).1
          (_root_.BookScopeAuto.ArmFull.Functions.AArch64_S1Enabled _ _)) v.regs u
    have hA := hBookStep sFetch a hPatchA
    have hAF := hBookStep a aFlags hPatchAF
    have hBR := hBookStep b bRec hPatchBR
    have hM := hBookStep bRec sMid hPatchM
    have hCfgB : Translate.cfgAt b va = Translate.cfgAt aFlags va := cfgAt_regs_only aFlags b va rfl
    have hS1B : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) b =
        Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) aFlags := hS1Same rfl
    refine ⟨hMemM.trans (hMemA.trans (hFetchMem.trans hMemAddr)),
      hM.1.trans (hBR.1.trans (hAF.1.trans (hA.1.trans (by rw [hFetchRegs]; exact hGprAddr)))),
      fun k hk => (hM.2.1 k hk).trans ((hBR.2.1 k hk).trans ((hAF.2.1 k hk).trans
        ((hA.2.1 k hk).trans (by rw [hFetchRegs]; exact congrFun h64Addr k)))),
      hM.2.2.1.trans (hBR.2.2.1.trans (hAF.2.2.1.trans
        (hA.2.2.1.trans (by rw [hFetchRegs]; exact congrFun hIntAddr .__supported_pa_size)))),
      hM.2.2.2.1.trans (hBR.2.2.2.1.trans (hCfgB.trans (hAF.2.2.2.1.trans hA.2.2.2.1))),
      hM.2.2.2.2.trans (hBR.2.2.2.2.trans (hS1B.trans (hAF.2.2.2.2.trans hA.2.2.2.2)))⟩
  have hPcMidS : sMid.regs._PC = s.regs._PC := hPcMid.trans ((by rw [hFetchRegs]; rfl : sFetch.regs._PC = sAddr.regs._PC).trans hPcAddr)
  have hPsMidS : sMid.regs.PSTATE = s.regs.PSTATE := hPsMid.trans ((by rw [hFetchRegs]; rfl : sFetch.regs.PSTATE = sAddr.regs.PSTATE).trans hPsAddr)
  have hFiMidS : sMid.regs.FeatureImpl = s.regs.FeatureImpl := hFiMid.trans ((by rw [hFetchRegs]; rfl : sFetch.regs.FeatureImpl = sAddr.regs.FeatureImpl).trans hFiAddr)
  have hNoBtiMid : sMid.regs.PSTATE.BTYPE = 0#2 := by rw [hPsMidS]; exact hnoBti
  -- 4. __DecodeExecute .__A64 (LdrImmU.encode x) sMid → loadUProg → Mem_read va 8 acc sLoad
  have hLdrReady : UserReady LdrImmU.form sMid := {
    el0 := hReadyMid.el0
    aarch64 := hReadyMid.aarch64
    aa64el0 := hReadyMid.aa64el0
    seeLt := by
      have hsee : Register.SEE.get sMid.regs < 0 := hReadyMid.seeClean
      have hidx : (LdrImmU.form.seeIndex : Int) = 630 := rfl
      omega
    seeGe := fun _ hf => by cases hf
    noAArch32Above := hReadyMid.noAArch32Above
    implementationParameters := hReadyMid.implementationParameters
    securityEncoding := hReadyMid.securityEncoding
    census := hReadyMid.census
  }
  have hSeeLt : (Register.SEE.get sMid.regs <b LdrImmU.form.seeIndex) = true := by
    have hlt : Register.SEE.get sMid.regs < LdrImmU.form.seeIndex := hLdrReady.seeLt
    exact decide_eq_true hlt
  have hDecEq := LdrImmU.decode_eq real x (sMid.regs._PC.toNat : Int) sMid hSeeLt
  let sAfterDec : State := BtiStep.bumpsState [4471, 4472, 4473]
    { sMid with regs := Register.SEE.set LdrImmU.form.seeIndex sMid.regs }
  have hAfterDecRegs : sAfterDec.regs = Register.SEE.set LdrImmU.form.seeIndex sMid.regs := rfl
  have hEod : __ArmCertEndOfDecode () sAfterDec = .ok () sAfterDec :=
    c1_eod_ok_of_noBti sAfterDec
      (by rw [hAfterDecRegs]; exact hStepMid.user.aarch64)
      (by rw [hAfterDecRegs]; exact hStepMid.user.aa64el0)
      (by rw [hAfterDecRegs]; exact hNoBtiMid)
  have hMemReady : MemStep.MemReady sAfterDec := {
    el0 := by rw [hAfterDecRegs]; exact hReadyMid.el0
    nRW := by rw [hAfterDecRegs]; exact hReadyMid.aarch64
    aa64el0 := by rw [hAfterDecRegs]; exact hReadyMid.aa64el0
    noAArch32Above := by rw [hAfterDecRegs]; exact hReadyMid.noAArch32Above
    implementationParameters := by rw [hAfterDecRegs]; exact hReadyMid.implementationParameters
    securityEncoding := by rw [hAfterDecRegs]; exact hReadyMid.securityEncoding
  }
  have hExecEq := LdrImmU.exec_eq x sAfterDec hMemReady
  have hDsz : LdrImmU.dsz x = 64 := by simp [LdrImmU.dsz, hx64]
  have hRegsz : LdrImmU.regsz x = 64 := by simp [LdrImmU.regsz, hx64]
  have hRnNe31 : x.Rn.toNat ≠ 31 := fun h => hxRn (BitVec.eq_of_toNat_eq h)
  let sBump : State := bumpState 4464 (bumpState 4463 sAfterDec)
  let acc : AccessDescriptor := accGPR0 .MemOp_LOAD false false (x.Rn.toNat != 31) (adDraw sBump) sBump.regs
  let sLoad : State := skipState (accSites sBump.regs) (bumpState 769 sBump)
  have hLoadRegs : sLoad.regs = sAfterDec.regs := by
    simp only [sLoad, skipState_regs, bump_regs, sBump]
  have hSkipMem : ∀ (l : List Nat) (u : State), (skipState l u).mem = u.mem := by
    intro l; induction l with | nil => intro _; rfl | cons _ _ ih => intro u; exact ih _
  have hLoadMem : sLoad.mem = s.mem := by
    have hBumpsMem : ∀ (l : List Nat) (u : State), (BtiStep.bumpsState l u).mem = u.mem := by
      intro l; induction l with | nil => intro _; rfl | cons _ _ ih => intro u; exact ih _
    rw [show sLoad.mem = sAfterDec.mem from hSkipMem _ _,
        show sAfterDec.mem = sMid.mem from hBumpsMem _ _]
    exact hMidFrame.1
  have hVaLoad : rd64 x.Rn sLoad.regs + LdrImmU.offset x = va := by
    show rd64 x.Rn sLoad.regs + LdrImmU.offset x = rd64 x.Rn s.regs + LdrImmU.offset x
    unfold rd64; rw [hLoadRegs, hAfterDecRegs]
    change (if x.Rn.toNat = 31 then 0#64 else (sMid.regs.gpr[x.Rn.toNat]?).getD 0) + _ = _
    rw [hMidFrame.2.1]
  have hNsLoad : NonSecureCycle sLoad.regs := by
    have hfeq : sLoad.regs.FeatureImpl = s.regs.FeatureImpl := by rw [hLoadRegs, hAfterDecRegs]; exact hFiMidS
    have hseq : sLoad.regs.bank_BitVec_64 .SCR_EL3 = s.regs.bank_BitVec_64 .SCR_EL3 := by
      rw [hLoadRegs, hAfterDecRegs]; exact hMidFrame.2.2.1 .SCR_EL3 (by decide)
    exact UserView.nonSecure_of_config (Prod.ext hfeq hseq) hns
  have hSec0Load : security0 sLoad.regs = .SS_NonSecure := by
    unfold security0
    simp only [hNsLoad.1, Bool.false_eq_true, ↓reduceIte, hNsLoad.2.1, Bool.not_true,
      hNsLoad.2.2, beq_self_eq_true]
  have hSec0Bump : security0 sBump.regs = .SS_NonSecure := by
    have hbr : sBump.regs = sLoad.regs := by rw [hLoadRegs]; rfl
    rw [hbr]; exact hSec0Load
  have hAccProps : acc.acctype = .AccessType_GPR ∧ acc.el = EL0 ∧ acc.ss = .SS_NonSecure ∧
      acc.read = true ∧ acc.write = false ∧ acc.atomicop = false ∧
      acc.transactional = false ∧ acc.nonfault = false ∧ acc.firstfault = false ∧
      acc.ls64 = false ∧ acc.tagaccess = false ∧ acc.a32lsmd = false := by
    have htme : tmeFlag sBump.regs = false := by
      have hfi : sBump.regs.FeatureImpl = s.regs.FeatureImpl := by
        have hbr : sBump.regs = sLoad.regs := by rw [hLoadRegs]; rfl
        rw [hbr, hLoadRegs, hAfterDecRegs]; exact hFiMidS
      unfold tmeFlag featureAt
      rw [hfi]
      have hno : featureAt s.regs .FEAT_TME = false := hsyncCfg.2.1
      unfold featureAt at hno
      simp [hno]
    unfold acc accGPR0 accGPR accEL
    simp [hSec0Bump, htme]
    exact ⟨rfl, rfl⟩
  obtain ⟨hAccGpr, hAccEl0, hAccNs, hAccRead, hAccWrite, hAccNoAtom, hAccPlain⟩ := hAccProps
  -- 5. Build InScope sLoad va acc c
  have hCfgLoad : Translate.cfgAt sLoad va = some c := by
    have hCfgS : Translate.cfgAt sAddr va = some c := by rw [hCfgAddr]; exact hDataCfg
    have hCfgF : Translate.cfgAt sFetch va = some c := by
      have hStep1' : Translate.cfgAt { sAddr with regs := sFetch.regs } va = Translate.cfgAt sAddr va := by
        rw [hFetchRegs]; unfold fetchRegs
        change Translate.cfgAt (W Register.InGuardedPage _ (W Register.__InstructionStep _ (W Register.BTypeCompatible _ sAddr))) va = _
        rw [FetchCongr.cfgAt_Igp, FetchCongr.cfgAt_Step, FetchCongr.cfgAt_Btype]
      rw [cfgAt_regs_only { sAddr with regs := sFetch.regs } sFetch va rfl, hStep1', hCfgS]
    have hCfgM : Translate.cfgAt sMid va = some c := hMidFrame.2.2.2.2.1.trans hCfgF
    have hCfgAD : Translate.cfgAt sAfterDec va = some c := by
      have h1 := SeeScope.cfgAt_See sMid LdrImmU.form.seeIndex va
      rw [cfgAt_regs_only (W Register.SEE LdrImmU.form.seeIndex sMid) sAfterDec va hAfterDecRegs, h1, hCfgM]
    rw [cfgAt_regs_only sAfterDec sLoad va hLoadRegs, hCfgAD]
  have hS1Load : Translate.runVal (AArch64_S1Enabled c.regime acc.acctype) sLoad = some true := by
    rw [hAccGpr]
    have hS1_1 : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) s1 = some true :=
      (hS1Same hSame1.1).trans hDataS1
    have hS1Pref : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) sPref = some true := by
      rw [hPrefEq]
      exact (FetchCongr.runVal_write ((CyclePrefix.PipeKeep.iff _).1
        (CyclePrefix.PipeAuto.ArmFull.Functions.AArch64_S1Enabled c.regime .AccessType_GPR)) () s1).trans hS1_1
    have hS1Addr : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) sAddr = some true := by
      rw [hAddrEq]
      change Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR)
        (W Register.ShouldAdvanceSS true (W Register.ShouldAdvanceIT false sPref)) = some true
      rw [FetchCongr.runVal_write ((CycleAddress.AdvanceSSKeep.iff _).1
            (_root_.AdvanceSSAuto.ArmFull.Functions.AArch64_S1Enabled c.regime .AccessType_GPR)),
          FetchCongr.runVal_write ((CycleAddress.AdvanceITKeep.iff _).1
            (_root_.AdvanceITAuto.ArmFull.Functions.AArch64_S1Enabled c.regime .AccessType_GPR))]
      exact hS1Pref
    have hS1Fetch : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) sFetch = some true := by
      rw [hS1Same (u := W Register.InGuardedPage (fetchGuarded sAddr sAddr.regs._PC)
            (W Register.__InstructionStep false (W Register.BTypeCompatible false sAddr))) hFetchRegs,
          FetchCongr.runVal_write ((IgpCongr.IgpKeep.iff _).1
            (_root_.IgpKeepAuto.ArmFull.Functions.AArch64_S1Enabled c.regime .AccessType_GPR)),
          FetchCongr.runVal_write ((FetchCongr.StepKeep.iff _).1
            (_root_.StepAuto.ArmFull.Functions.AArch64_S1Enabled c.regime .AccessType_GPR)),
          FetchCongr.runVal_write ((FetchCongr.BtypeKeep.iff _).1
            (_root_.BtypeAuto.ArmFull.Functions.AArch64_S1Enabled c.regime .AccessType_GPR))]
      exact hS1Addr
    have hS1Mid : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) sMid = some true :=
      hMidFrame.2.2.2.2.2.trans hS1Fetch
    have hS1AD : Translate.runVal (AArch64_S1Enabled c.regime .AccessType_GPR) sAfterDec = some true := by
      rw [hS1Same (u := W Register.SEE LdrImmU.form.seeIndex sMid) hAfterDecRegs,
          FetchCongr.runVal_write ((SeeScope.SeeKeep.iff _).1
            (_root_.SeeAuto.ArmFull.Functions.AArch64_S1Enabled c.regime .AccessType_GPR))]
      exact hS1Mid
    exact (hS1Same hLoadRegs).trans hS1AD
  have hCurLoad : Translate.runVal (CurrentSecurityState ()) sLoad = some acc.ss := by
    rw [hAccNs]
    have hcur := securityStateAtEL0_run sLoad
      (by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.noAArch32Above)
      (by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.securityEncoding)
    have hEl0L : sLoad.regs.PSTATE.EL = EL0 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.el0
    unfold Translate.runVal CurrentSecurityState
    simp only [bind, EStateM.bind, PreSail.readReg_apply, Register.PSTATE, hEl0L, hcur, hSec0Load]
  have hUserL : Debug.UserCtx sLoad := {
    el0 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.el0
    aarch64 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.aarch64
    aa64el0 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.aa64el0
    noAArch32Above := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.noAArch32Above
    securityEncoding := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.securityEncoding
    pmuCounters := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.census.pmuCounters
  }
  have hOffL : Debug.Off sLoad := by
    have base : Debug.Off sAfterDec := SeeScope.off_decodePrefix LdrImmU.form.seeIndex _ hStepMid.off
    have hSkipTags : ∀ (l : List Nat) (u : State), (skipState l u).tags = u.tags := by
      intro l; induction l with | nil => intro _; rfl | cons _ _ ih => intro u; exact ih _
    have hSkipEv : ∀ (l : List Nat) (u : State), (skipState l u).events = u.events := by
      intro l; induction l with | nil => intro _; rfl | cons _ _ ih => intro u; exact ih _
    have same : Same sAfterDec sLoad := ⟨hLoadRegs, hSkipMem _ _, hSkipTags _ _, hSkipEv _ _⟩
    obtain ⟨word, edscr, hde, tda, status⟩ := base.noHalt.edscr
    have r := same.1
    exact ⟨by rw [r]; exact base.mdscr,
      ⟨⟨word, SeeScope.answers_same edscr same, hde, tda, status⟩,
        SeeScope.answers_same base.noHalt.edeccr same, by rw [r]; exact base.noHalt.edecr⟩,
      SeeScope.answers_same base.speOff same, by rw [r]; exact base.speIdle,
      by rw [r]; exact SeeScope.answers_same base.brbeOff same⟩
  have hDbgLoad : (∃ g, Translate.runVal (AArch64_GenerateDebugExceptions ()) sLoad = some g ∧
      (g = false ∨ _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get sLoad.regs) = 0#1)) ∧
      Translate.runVal (HaltOnBreakpointOrWatchpoint ()) sLoad = some false :=
    UserView.el0_scope_debug hUserL hOffL hNsLoad.1 hSec0Load
  have hAccessLoad : accessOf acc true = { write := false, read := true, fetch := false, aligned := true } := by
    unfold accessOf; simp [hAccGpr, hAccRead, hAccWrite]; rfl
  have hInScopeLoad : InScope sLoad va acc c := {
    cfg := hCfgLoad
    el0 := hAccEl0
    nonsecure := hAccNs
    kind := Or.inl hAccGpr
    plain := hAccPlain
    s1on := hS1Load
    execEL0 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.el0
    aarch64 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.aarch64
    aa64el0 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.aa64el0
    noA32 := by rw [hLoadRegs, hAfterDecRegs]; exact hReadyMid.noAArch32Above
    curSS := hCurLoad
    noSPE := by rw [hLoadRegs, hAfterDecRegs]; exact hStepMid.off.speIdle
    debugQuiet := hDbgLoad
    descMem := by
      intro a ha i hi
      have hReadsSub : ∀ p ∈ (translate c (memOf sLoad) (accessOf acc true) va).reads,
          p ∈ (c.walkFrom (memOf s) va 4 c.startLevel c.tableBase0 {}).1 := by
        intro p hp
        have hm : memOf sLoad = memOf s := by unfold memOf; rw [hLoadMem]
        rw [hm] at hp
        rcases translate_cases c (memOf s) (accessOf acc true) va with hpre | ⟨hpreF, _, _, _, hw⟩ | ⟨_, _, _, _, _, _, hw⟩
        · rw [translate_noleaf c (memOf s) (accessOf acc true) va hpre] at hp; cases hp
        · rw [translate_walkErr c (memOf s) (accessOf acc true) va hpreF hw] at hp; rw [hw]; exact hp
        · rcases hWalkFault with hpreT | ⟨_, _, hErr⟩
          · rw [translate_noleaf c (memOf s) (accessOf acc true) va (by rw [hAccessLoad]; exact hpreT)] at hp; cases hp
          · rw [hw] at hErr; cases hErr
      obtain ⟨hmmio, hpa56, hsome⟩ := hDataWalkMem a (hReadsSub a ha)
      have hm0 := hmmio i hi
      unfold isMMIO at hm0
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hm0
      exact ⟨by rw [hLoadMem]; exact hsome i hi, hm0.1, hm0.2⟩
  }
  -- 6. Terminal predicate + AArch64_Abort proof
  let terminal (t : State) : Prop :=
    ∃ (evState : State) (el : BitVec 2) (rec : ExceptionRecord),
      (el = 1#2 ∨ el = 2#2) ∧
      ExceptionClass.ofException rec.exceptype = .dataAbort ∧
      rec.syndrome.getLsbD 6 = false ∧
      t.regs.PSTATE.EL = el ∧
      t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) = va ∧
      IsaWitness.Std.Exception.Iesb.Receipt IsaWitness.Std.Exception.Iesb.entrySub el rec s.regs._PC 0 evState t ∧
      ExceptionReceiptOutcome .dataAbort evState t ∧
      evState.regs = sLoad.regs ∧
      (el = 2#2 → (el2Enabled evState).1 = true)
  have hAbortEntry : ∀ (fault : FaultRecord) (before : State),
      TranslationFaultShape fault → fault.access = acc → fault.write = false →
      before.regs = sLoad.regs →
      ∃ final, AArch64_Abort va fault before = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
    intro fault before shape hAccEq hFWrite hRegsEq
    have hUserB : Debug.UserCtx before := userCtx_congr hUserL hRegsEq
    have hNoNv2B : featureAt before.regs .FEAT_NV2 = false := by
      rw [hRegsEq, hLoadRegs, hAfterDecRegs]; simp [featureAt, hFiMidS]; exact hNoNv2
    have hNoPfarB : featureAt before.regs .FEAT_PFAR = false := by
      rw [hRegsEq, hLoadRegs, hAfterDecRegs]; simp [featureAt, hFiMidS]; exact hsyncCfg.1.2.2.2.2.2.1
    have hLead := dataAbort_handoff_wnr va fault before hUserB shape
      (by rw [hAccEq]; exact hAccGpr) (by rw [hAccEq]; exact hAccNoAtom) hFWrite hNoNv2B hNoPfarB
    obtain ⟨action, evPre, hAction, hSameEvPre, hAbortRun⟩ := hLead
    obtain ⟨rec, hRecKind, hRecPa, hRecVa, hRecWnr, rfl⟩ := hAction
    let el := abortTarget (el2Enabled before).1 ((Register.HCR_EL2.get before.regs).getLsbD 27) false
    have hEl12 : el = 1#2 ∨ el = 2#2 := by
      unfold el abortTarget
      cases (el2Enabled before).1 <;> cases (Register.HCR_EL2.get before.regs).getLsbD 27 <;> simp
    obtain ⟨evState, hTakeEv, hEvRegsPre⟩ : ∃ out, take_exception (some fault) evPre = .ok () out ∧
        out.regs = evPre.regs := ⟨_, rfl, rfl⟩
    have hEvRegsBefore : evState.regs = before.regs := hEvRegsPre.trans hSameEvPre.1
    have hEvRegsS : evState.regs.FeatureImpl = s.regs.FeatureImpl := by
      rw [hEvRegsBefore, hRegsEq, hLoadRegs, hAfterDecRegs]; exact hFiMidS
    have hHaltedE : haltedAt evState.regs = false := by
      rw [hEvRegsBefore, hRegsEq]; exact haltedAt_of_off hOffL
    have hUserE : Debug.UserCtx evState := userCtx_congr hUserB hEvRegsBefore
    have hTargetE : el ≠ 0#2 ∧ el ≠ 3#2 ∧ (el = 2#2 → (el2Enabled evState).1 = true) := by
      have h1 : el ≠ 0#2 ∧ el ≠ 3#2 := by rcases hEl12 with h | h <;> rw [h] <;> decide
      refine ⟨h1.1, h1.2, fun h2 => ?_⟩
      unfold el abortTarget at h2
      have hEq2 : (el2Enabled evState).1 = (el2Enabled before).1 :=
        el2Enabled_congr before evState hEvRegsBefore hUserB.noAArch32Above.2.2
      rw [hEq2]
      cases he2 : (el2Enabled before).1
      · rw [he2] at h2; simp at h2
      · rfl
    have hCtxE : IsaWitness.Std.Exception.Iesb.EntryCtx el evState :=
      exceptionEntry_ctx_of_halted evState evState (same_refl' evState) hUserE hHaltedE
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.1.2.2.2.2.1)
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.2.1)
        el hEl12 hTargetE.2.2
    have hQuietE : IsaWitness.Std.Exception.CatchQuiet evState := by
      unfold IsaWitness.Std.Exception.CatchQuiet
      rw [hEvRegsBefore, hRegsEq, hLoadRegs, hAfterDecRegs]
      exact hReadyMid.cfg.catchQuiet
    have hCfgE : IsaWitness.Std.Exception.EntryLivenessConfig evState.regs :=
      IsaWitness.Std.Exception.EntryLivenessConfig.intro
        hUserE.aa64el0
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.1.2.1)
        hUserE.noAArch32Above
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.1.2.2.2.1)
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.1.2.2.2.2.1)
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.1.2.2.2.2.2.1)
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.1.2.2.2.2.2.2.1)
        (by simp [featureAt, hEvRegsS]; exact hsyncCfg.1.2.2.2.2.2.2.2.1)
        (by rw [hEvRegsBefore, hRegsEq, hLoadRegs, hAfterDecRegs]; exact hReadyMid.implementationParameters)
    have hKindL : IsaWitness.Std.Exception.EntryLivenessKind rec.exceptype := by
      rw [hRecKind]; exact (entryLivenessKind_iff _).2 (by simp)
    have hLenL : IsaWitness.Std.Exception.EntryReportReadsLength rec.exceptype → evState.regs.__ThisInstrEnc ≠ .__T16 := by
      intro _
      have h1 : evState.regs.__ThisInstrEnc = .__A64 := by
        rw [hEvRegsBefore, hRegsEq, hLoadRegs, hAfterDecRegs]; exact hEncMid
      rw [h1]; intro h; cases h
    have hPcBefore : before.regs._PC = s.regs._PC := by
      rw [hRegsEq, hLoadRegs, hAfterDecRegs]; exact hPcMidS
    obtain ⟨t, hTaken⟩ := takeException_el0_taken el rec before.regs._PC 0 evState hCtxE hQuietE
      hUserE.el0 hCfgE ⟨hKindL, hLenL, hRecPa⟩
    have hObs := (Iesb.takeException_observed el rec before.regs._PC 0 evState hCtxE hQuietE).2
      (.Error_ExceptionTaken ()) t hTaken
    have hFar := takeException_far_dataAbort el hEl12 rec hRecKind before.regs._PC 0 evState hCtxE hQuietE t hTaken
    have hElT : t.regs.PSTATE.EL = el := by
      obtain ⟨q, _, -, -, -, hps, -⟩ := hObs.2
      rw [hps]; unfold IsaWitness.Std.Exception.entryPState
      cases q.mte <;> cases q.ssbs <;> cases q.bti <;> cases q.uao <;> cases q.panSet <;> cases q.nmi <;> rfl
    have hClass : ExceptionClass.ofException rec.exceptype = .dataAbort := by rw [hRecKind]; rfl
    have hReceiptS : Iesb.Receipt Iesb.entrySub el rec s.regs._PC 0 evState t := by
      rw [← hPcBefore]; exact hObs.2
    have hOutcome : ExceptionReceiptOutcome .dataAbort evState t :=
      ⟨el, rec, before.regs._PC, 0, hEl12, hClass.symm, hElT, hObs.2⟩
    refine ⟨t, ?_, evState, el, rec, hEl12, hClass, hRecWnr, hElT, hFar.trans hRecVa, hReceiptS, hOutcome, hEvRegsBefore.trans hRegsEq, hTargetE.2.2⟩
    rw [hAbortRun]
    simp only [bind, EStateM.bind, hTakeEv]; exact hTaken
  -- 7. Translate + Mem_read va 8 acc sLoad = .error (.User (.Error_ExceptionTaken ())) t ∧ terminal t
  have hAllFaults : ∀ alt ∈ (translate c (memOf sLoad) (accessOf acc true) va).alts,
      ∃ kind level, alt.outcome = .fault kind level := by
    intro alt halt
    have hm : memOf sLoad = memOf s := by unfold memOf; rw [hLoadMem]
    rw [hm, hAccessLoad] at halt
    rcases hWalkFault with hpreT | ⟨k, l, hErr⟩
    · rw [translate_noleaf c (memOf s) _ va hpreT, List.mem_singleton] at halt
      subst alt; exact ⟨.translation, 0, rfl⟩
    · by_cases hpre : (c.epd || c.vaOutOfRange { write := false, read := true, fetch := false, aligned := true } va || c.e0pd) = true
      · rw [translate_noleaf c (memOf s) _ va hpre, List.mem_singleton] at halt
        subst alt; exact ⟨.translation, 0, rfl⟩
      · rw [translate_walkErr c (memOf s) _ va hpre (Prod.ext rfl hErr), List.mem_singleton] at halt
        subst alt; exact ⟨k, l, rfl⟩
  have hTranslateFault : ∀ st, Frame sLoad st → ∃ ad u,
      AArch64_TranslateAddress va acc (IsAligned__1 va 8) 8 st = .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
    intro cut frame
    rw [hAligned]
    have scopeCut := inScope_same_regs_mem hInScopeLoad frame.1 frame.2.1
    obtain ⟨ad, beforeAbort, translated, alt, member, _, agrees, walked, _, abi⟩ :=
      IsaWitness.Std.Exception.translateAddress_with_fault_shape scopeCut true 8
    have bytes : memOf cut = memOf sLoad := by unfold memOf; rw [frame.2.1]
    obtain ⟨kind, level, outcome⟩ := hAllFaults alt (by simpa only [bytes] using member)
    rw [outcome] at agrees
    simp only [Agrees] at agrees
    have hFault : IsFault ad = true := by rw [IsFault, agrees.2.1]; cases kind <;> rfl
    obtain ⟨shape, hAccess⟩ := abi hFault
    have hWriteFalse : ad.fault.write = false :=
      translateAddress_walkFault_write hInScopeLoad frame hAccGpr hAccRead hAccWrite
        (by
          rw [hAccessLoad]
          have hm : memOf sLoad = memOf s := by unfold memOf; rw [hLoadMem]
          rw [hm]; exact hWalkFault)
        translated
    have hLeafRegs : (leafBase acc (translate c (memOf cut) (accessOf acc true) va) cut).regs = cut.regs := by
      unfold leafBase; split
      · rw [regsAt_data (by rw [hAccGpr]; rfl)]
      · rfl
    have hAbortRegs := walked.1.trans (hLeafRegs.trans frame.1)
    obtain ⟨final, taken, term⟩ := hAbortEntry ad.fault beforeAbort shape hAccess hWriteFalse hAbortRegs
    exact ⟨ad, beforeAbort, translated, hFault, final, taken, term⟩
  have hIsAl8 : isAligned va 8 = true := by
    cases h : isAligned va 8
    · exfalso; have hfa : IsAligned__1 va 8 = false := isAligned1_false va 8 (by decide) h; rw [hAligned] at hfa; cases hfa
    · rfl
  have hInQ16 : inQuantity16 va 8 :=
    inQuantity16_of_aligned (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hIsAl8
  have hMemReadFault : ∃ final, Mem_read va 8 acc sLoad = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
    have hLseL : featureAt sLoad.regs .FEAT_LSE2 = true := by
      rw [hLoadRegs, hAfterDecRegs]; simp [featureAt, hFiMidS]; exact hLse2
    have hMteL : featureAt sLoad.regs .FEAT_MTE2 = false := by
      rw [hLoadRegs, hAfterDecRegs]; simp [featureAt, hFiMidS]; exact hNoMte2
    have hNoHalves : (acc.acctype == .AccessType_ASIMD && (8 : Nat) == 16 && IsAligned__1 va 8) = false := by
      rw [hAccGpr]; rfl
    have hMem2 : ∃ final, Mem_read__2 va 8 acc false false sLoad = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final := by
      let taken (result : EStateM.Result (Sail.Error ArmFull.exception) State (BitVec (8 * 8))) :=
        ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final ∧ terminal final
      change taken (Mem_read__2 va 8 acc false false sLoad)
      unfold Mem_read__2
      dsimp only
      simp only [Bool.false_eq_true, ite_false, hNoHalves]
      refine result_after_ok (P := taken)
        (Runs.frameOk (FrameOk.bind (FrameOk.occ 1640) (fun label => FrameOk.undefConstraint label))
          (fun _ _ frame => frame)) fun _ t1 f1 => ?_
      refine result_after_ok (P := taken)
        (Runs.frameOk (FrameOk.bind (FrameOk.occ 1641)
          (fun label => FrameOk.map (Sail.BitVec.castWidth (m := 8 * 8))
            (FrameOk.undefBvAt label (Sail.Int.toNatChecked ((8 : Int) * 8)))))
          (fun _ _ frame => frame)) fun _ t2 f2 => ?_
      have total := f1.trans f2
      have hAlInt : IsAligned__1 va (↑(8 : Nat)) = true := hAligned
      simp only [hAlInt, Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
      have lseOn : HaveLSE2Ext () t2 = .ok true t2 := by rw [HaveLSE2Ext, feature_run, total.1, hLseL]
      have inQ : AllInAlignedQuantity va 8 16 t2 = .ok true t2 := by
        unfold AllInAlignedQuantity
        rw [bind_okS (show ArmFull.assert ((8 : Int) ≤b 16) _ t2 = .ok () t2 from rfl)]
        exact congrArg (fun r => EStateM.Result.ok r t2) hInQ16
      have query : (do if ← HaveLSE2Ext () then AllInAlignedQuantity va 8 16 else pure false : SailM Bool) t2 = .ok true t2 := by
        rw [bind_okS lseOn]; simpa only [ite_true] using inQ
      rw [bind_assoc]
      refine result_after_ok (P := taken)
        (⟨true, t2, query, rfl, rfl⟩ : Runs (do if ← HaveLSE2Ext () then AllInAlignedQuantity va 8 16 else pure false) t2
          (fun enabled st => enabled = true ∧ st = t2)) fun _ st post => ?_
      obtain ⟨rfl, rfl⟩ := post
      simp only [ite_true]
      obtain ⟨final, abort, term⟩ := memSingleRead_fault_taken_with_terminal terminal st va 8 acc true false
        (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hInQ16
        (by rw [total.1]; exact hLseL) (by rw [total.1]; exact hMteL)
        (fun cut last => by
          have := hTranslateFault cut (total.trans last)
          rwa [hAligned] at this)
      exact ⟨final, by simp only [Functor.map, EStateM.map, bind, EStateM.bind, abort], term⟩
    obtain ⟨final, abort, term⟩ := hMem2
    refine ⟨final, ?_, term⟩
    unfold Mem_read
    rw [bind_okS (show ArmFull.assert (((((8 == 1) || (8 == 2)) || (8 == 4)) || (8 == 8)) || (8 == 16))
      "sail-inputs/03-v8_base.sail:28178.48-28178.49" sLoad = .ok () sLoad from rfl)]
    simp only [Functor.map, EStateM.map, abort]
  obtain ⟨tEntry, hMemReadErr, evState, el, rec, hEl12, hClass, hWnr, hElEntry, hFarEntry, hRecEntry, hOutEntry, hEvRegsL, hEl2Ev⟩ := hMemReadFault
  -- 8. Chain Mem_read error → loadUProg → LdrImmU.execBody → __DecodeExecute → execHandler → userEnd → __TopLevel ()
  have hDecA64 : (__DecodeA64 (real := real) sMid.regs._PC.toNat (LdrImmU.encode x) : SailM Unit) sMid =
      .error (.User (.Error_ExceptionTaken ())) tEntry := by
    rw [hDecEq]
    change EStateM.bind (__ArmCertEndOfDecode ()) (fun _ => LdrImmU.execBody x) sAfterDec = _
    simp only [EStateM.bind, hEod, hExecEq, LdrImmU.execSpec, hDsz, hRegsz]
    unfold loadUProg
    simp only [Prog.run_bump, accGPRProg_run, baseProg, hRnNe31, ite_false, Prog.run_peek,
      Prog.run_call, Call.run, Mem.Call.run, dbytes]
    have hMem8 : Mem_read (rd64 x.Rn sLoad.regs + LdrImmU.offset x)
        (Int.toNatChecked (((64 : Nat) : Int).ediv 8)) acc sLoad =
        .error (.User (.Error_ExceptionTaken ())) tEntry := by
      rw [hVaLoad]; exact hMemReadErr
    dsimp only [sLoad, acc, sBump] at hMem8
    rw [hMem8]
  have hnotHalted : Halted () sMid = .ok false sMid := by
    rw [halted_run]; exact congrArg (EStateM.Result.ok · sMid) (haltedAt_of_off hStepMid.off)
  have hDecExecErr : (__DecodeExecute (real := real) .__A64 (LdrImmU.encode x) : SailM Unit) sMid =
      .error (.User (.Error_ExceptionTaken ())) tEntry := by
    unfold __DecodeExecute
    simp only [bind, EStateM.bind, hnotHalted, Bool.false_eq_true, ↓reduceIte,
      __TryDecodeExecute, ExecuteA64, PreSail.sailTryCatch, sailTryCatch,
      EStateM.tryCatch, PreSail.readReg_apply, Register._PC, hDecA64, IsSEE,
      PreSail.sailThrow, sailThrow, EStateM.throw,
      EStateM.Backtrackable.restore, EStateM.dummyRestore]
  -- 9. Show CycleEpilogueReady tEntry and run userEnd tEntry = .ok () t
  have hEpReady : UserView.CycleEpilogueReady tEntry := by
    obtain ⟨_, _, _, _, _, _, _, _, hFpRest, _, _⟩ := hRecEntry
    have hFiEq : tEntry.regs.FeatureImpl = sLoad.regs.FeatureImpl := by
      have hnot : Loc.field .FeatureImpl ∉ IsaWitness.Std.Exception.entryFootprint el
          (IsaWitness.Std.Exception.Iesb.entrySub.sve ++ IsaWitness.Std.Exception.Iesb.entrySub.brbe ++ IsaWitness.Std.Exception.Iesb.entrySub.spe) := by
        rcases hEl12 with rfl | rfl <;> decide
      have h1 := congrArg Regs.FeatureImpl hFpRest
      rw [c1_restore_feat_not_mem _ hnot] at h1
      exact h1.trans (congrArg Regs.FeatureImpl hEvRegsL)
    have hSpeEq : Register.SPESampleInFlight.get tEntry.regs = false := by
      have hnot : Loc.bBool .SPESampleInFlight ∉ IsaWitness.Std.Exception.entryFootprint el
          (IsaWitness.Std.Exception.Iesb.entrySub.sve ++ IsaWitness.Std.Exception.Iesb.entrySub.brbe ++ IsaWitness.Std.Exception.Iesb.entrySub.spe) := by
        rcases hEl12 with rfl | rfl <;> decide
      have h1 := congrArg (fun r : Regs => r.bank_Bool .SPESampleInFlight) hFpRest
      rw [c1_restore_bool_not_mem _ .SPESampleInFlight hnot] at h1
      change tEntry.regs.bank_Bool .SPESampleInFlight = false
      rw [h1, hEvRegsL]
      exact hOffL.speIdle
    have h64Keep : ∀ k ∈ ([.SCR_EL3, .MDSCR_EL1] : List Bank_BitVec_64),
        tEntry.regs.bank_BitVec_64 k = sLoad.regs.bank_BitVec_64 k := by
      intro k hk
      have hnot : Loc.bBitVec_64 k ∉ IsaWitness.Std.Exception.entryFootprint el
          (IsaWitness.Std.Exception.Iesb.entrySub.sve ++ IsaWitness.Std.Exception.Iesb.entrySub.brbe ++ IsaWitness.Std.Exception.Iesb.entrySub.spe) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
        rcases hEl12 with rfl | rfl <;> rcases hk with rfl | rfl <;> decide
      have h1 := congrArg (fun r : Regs => r.bank_BitVec_64 k) hFpRest
      rw [c1_restore_bank64_not_mem _ k hnot] at h1
      exact h1.trans (congrArg (fun r : Regs => r.bank_BitVec_64 k) hEvRegsL)
    have hScrEq : tEntry.regs.bank_BitVec_64 .SCR_EL3 = sLoad.regs.bank_BitVec_64 .SCR_EL3 := h64Keep .SCR_EL3 (by decide)
    have hMdscrEq : tEntry.regs.bank_BitVec_64 .MDSCR_EL1 = sLoad.regs.bank_BitVec_64 .MDSCR_EL1 := h64Keep .MDSCR_EL1 (by decide)
    refine ⟨hSpeEq, fun _ => ?_⟩
    refine ⟨by unfold featureAt; rw [hFiEq]; exact hNsLoad.1,
      by have h := hNsLoad.2.1; unfold haveEL featureAt at h ⊢; rw [hFiEq]; exact h,
      by change _get_SCR_EL3_Type_NS (tEntry.regs.bank_BitVec_64 .SCR_EL3) = 1#1; rw [hScrEq]; exact hNsLoad.2.2,
      by have h := hUserL.noAArch32Above; unfold noAArch32Above featureAt at h ⊢; rw [hFiEq]; exact h,
      by unfold featureAt; rw [hFiEq]; exact hUserL.aa64el0,
      fun hEl2 => by
        have hel2 : el = 2#2 := by rw [← hElEntry]; exact hEl2
        have hOn := hEl2Ev hel2
        have hHas2 : haveEL evState.regs EL2 = true := by
          unfold el2Enabled at hOn
          cases h2 : haveEL evState.regs EL2
          · rw [h2] at hOn; cases hOn
          · rfl
        have hHas2T : haveEL tEntry.regs EL2 = true := by
          unfold haveEL featureAt at hHas2 ⊢
          rw [hFiEq, ← hEvRegsL]; exact hHas2
        have hAA64EL2 : featureAt tEntry.regs .FEAT_AA64EL2 = true := by
          have hNo32 : featureAt tEntry.regs .FEAT_AA32EL2 = false := by
            unfold featureAt; rw [hFiEq]; exact hUserL.noAArch32Above.2.1
          unfold haveEL at hHas2T
          simp [EL2, EL0, EL1, hNo32] at hHas2T
          exact hHas2T
        have hNsT : _get_SCRType_NS (Mk_SCRType (Register.SCR_EL3.get tEntry.regs)) = 1#1 := by
          change _get_SCR_EL3_Type_NS (tEntry.regs.bank_BitVec_64 .SCR_EL3) = 1#1
          rw [hScrEq]; exact hNsLoad.2.2
        unfold IsaWitness.Std.SimdAccess.el2At IsaWitness.Std.SimdAccess.hasEL2 IsaWitness.Std.SimdAccess.nonSecure
        simp [hAA64EL2]; exact Or.inl (Or.inr hNsT),
      by change _get_MDSCR_EL1_Type_SS (tEntry.regs.bank_BitVec_64 .MDSCR_EL1) = 0#1
         rw [hMdscrEq]; exact hOffL.mdscr.1⟩
  obtain ⟨t, hUserEnd, hElFinal, h64Final⟩ := c1_userEnd_keeps hEpReady
  have hElT : t.regs.PSTATE.EL = el := hElFinal.trans hElEntry
  have hFarT : t.regs.bank_BitVec_64 (IsaWitness.Std.Exception.farOf el) = va := by
    rw [h64Final]; exact hFarEntry
  have hTop : (__TopLevel (real := real) () : SailM Unit) s = .ok () t := by
    have hEq := UserView.topLevel_userBody (real := real) UserView.cycleSplit UserView.userStep s hStepInit.off
    rw [hEq]
    have hBtt1 : s1.regs.Branchtypetaken ≠ BranchType.BranchType_RESET := by
      rw [hSame1.1]; exact hbtt
    have hBttBeq : (BEq.beq s1.regs.Branchtypetaken BranchType.BranchType_RESET) = false := by
      cases hb : s1.regs.Branchtypetaken <;> first | rfl | exact absurd hb hBtt1
    have hBody : UserView.userBody (real := real) s1 = .ok () t := by
      unfold UserView.userBody
      simp only [bind, EStateM.bind, hPref, PreSail.sailTryCatch, sailTryCatch,
        EStateM.tryCatch, hAddr, hFetch, hMid, hDecExecErr, execHandler,
        IsSEE, IsUNDEFINED, IsUNPREDICTABLE, IsExceptionTaken,
        Bool.or_false, Bool.false_eq_true, ↓reduceIte, pure, EStateM.pure,
        EStateM.Backtrackable.restore, EStateM.dummyRestore, hUserEnd]
    simp only [bind, EStateM.bind, hDraws, PreSail.sailTryCatch, sailTryCatch,
      EStateM.tryCatch, hPend, Bool.not_false, ↓reduceIte,
      PreSail.readReg_apply, Register.Branchtypetaken, hBttBeq, Bool.false_eq_true, hBody]
  exact ⟨t, tEntry, evState, el, rec, hTop, hUserEnd, hEl12, hClass, hWnr, hElT, hFarT, hRecEntry, hOutEntry⟩


end IsaWitness.Std.Cycle.Proof
