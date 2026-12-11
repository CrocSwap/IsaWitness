/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.Std.Cycle.Defs
public import IsaWitness.Std.Cycle.Proof.S6Exception
public import IsaWitness.Std.Forms.AddSubImm.Bundle
public import IsaWitness.Std.UserView.Cycle.Internal.CycleStmt
public import IsaWitness.Std.UserView.Cycle.Internal.CycleAssembly
public import IsaWitness.Std.Arch.Fetch.FetchStmt
public import IsaWitness.Std.Arch.Exception.Internal.CatchSplit
public import IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import all IsaWitness.Std.UserView.Entry.Internal.CycleEntryNoME
import IsaWitness.Std.Arch.Exception.Internal.EntryLiveness
import IsaWitness.Std.UserView.Decode.Handoff.Internal.BtiEntryCtx
import IsaWitness.Std.Arch.Debug.Internal.Config
import IsaWitness.Std.UserView.Fetch.Internal.Fetch
import IsaWitness.Std.Kit.Translate.Internal.Equiv
public import IsaWitness.Std.Cycle.Kit.Pilot.Defs.AddImm
import all IsaWitness.Std.Cycle.Kit.Pilot.Defs.AddImm

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Translate IsaWitness.Std.UserView
open IsaWitness.Std.Forms.AddSubImm

namespace IsaWitness.Std.Cycle.Proof
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

@[expose] public section

end

/-! ## Private concrete witness construction (G6-clean: zero public helper defs) -/

private theorem foldl_lookup_some_ne_none (l : List (Nat × BitVec 8)) (a : Nat) (v : BitVec 8) :
    l.foldl (fun acc kv => if kv.1 == a then some kv.2 else acc) (some v) ≠ none := by
  induction l generalizing v with
  | nil => intro h; cases h
  | cons y ys ih =>
    simp only [List.foldl_cons]
    split
    · exact ih y.2
    · exact ih v

private theorem insertEntries_get? (l : List (Nat × BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8)) (a : Nat) :
    (insertEntries l m)[a]? =
      match lookupEntries l a with
      | some v => some v
      | none => m[a]? := by
  suffices h : ∀ (acc : Option (BitVec 8)) (m : Std.ExtHashMap Nat (BitVec 8)),
      (∀ v, acc = some v → m[a]? = some v) →
      (l.foldl (fun acc kv => acc.insert kv.1 kv.2) m)[a]? =
        match l.foldl (fun acc kv => if kv.1 == a then some kv.2 else acc) acc with
        | some v => some v
        | none => m[a]? by
    exact h none m (fun _ h => by cases h)
  induction l with
  | nil =>
    intro acc m hsome
    cases acc with
    | none => rfl
    | some v => exact hsome v rfl
  | cons kv xs ih =>
    intro acc m hsome
    simp only [List.foldl_cons]
    cases heq : (kv.1 == a)
    · simp only [Bool.false_eq_true, ite_false]
      have hins : (m.insert kv.1 kv.2)[a]? = m[a]? := by
        rw [Std.ExtHashMap.getElem?_insert, heq]; rfl
      have := ih acc (m.insert kv.1 kv.2) (fun v hv => by rw [hins]; exact hsome v hv)
      rw [this, hins]
    · simp only [ite_true]
      have hins : (m.insert kv.1 kv.2)[a]? = some kv.2 := by
        rw [Std.ExtHashMap.getElem?_insert, heq]; rfl
      have := ih (some kv.2) (m.insert kv.1 kv.2) (fun v hv => by cases hv; exact hins)
      rw [this]
      cases hfold : xs.foldl (fun acc kv => if kv.1 == a then some kv.2 else acc) (some kv.2) with
      | some v => rfl
      | none => exact absurd hfold (foldl_lookup_some_ne_none xs a kv.2)

private theorem insertEntries_getElem?_empty (l : List (Nat × BitVec 8)) (a : Nat) :
    (insertEntries l ∅)[a]? = lookupEntries l a := by
  have h := insertEntries_get? l ∅ a
  have hempty : (∅ : Std.ExtHashMap Nat (BitVec 8))[a]? = none := Std.ExtHashMap.getElem?_empty
  rw [hempty] at h
  rw [h]
  cases lookupEntries l a <;> rfl

private theorem insertEntries_get?_empty (l : List (Nat × BitVec 8)) (a : Nat) :
    (insertEntries l ∅).get? a = lookupEntries l a :=
  insertEntries_getElem?_empty l a

private theorem insertEntries_getD (l : List (Nat × BitVec 8)) (a : Nat) :
    (insertEntries l ∅).getD a 0#8 = (lookupEntries l a).getD 0#8 := by
  rw [Std.ExtHashMap.getD_eq_getD_getElem?, insertEntries_getElem?_empty]

private theorem witFeats_get (f : Feature) (hf : Sail.Int.toNatChecked (num_of_Feature f) < 259) :
    featureAt witRegs f =
      (Sail.Int.toNatChecked (num_of_Feature f) == Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL0) ||
       Sail.Int.toNatChecked (num_of_Feature f) == Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL1) ||
       Sail.Int.toNatChecked (num_of_Feature f) == Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL3) ||
       Sail.Int.toNatChecked (num_of_Feature f) == Sail.Int.toNatChecked (num_of_Feature .FEAT_LSE2) ||
       Sail.Int.toNatChecked (num_of_Feature f) == Sail.Int.toNatChecked (num_of_Feature .FEAT_RAS) ||
       Sail.Int.toNatChecked (num_of_Feature f) == Sail.Int.toNatChecked (num_of_Feature .FEAT_E0PD)) := by
  change witFeats[Sail.Int.toNatChecked (num_of_Feature f)]! = _
  rw [getElem!_pos witFeats _ hf]
  simp only [witFeats, Vector.getElem_ofFn]

private theorem witRegs_feat_aa64el0 : featureAt witRegs .FEAT_AA64EL0 = true := by
  rw [witFeats_get _ (by decide)]; decide

private theorem witRegs_feat_aa64el1 : featureAt witRegs .FEAT_AA64EL1 = true := by
  rw [witFeats_get _ (by decide)]; decide

private theorem witRegs_feat_aa64el3 : featureAt witRegs .FEAT_AA64EL3 = true := by
  rw [witFeats_get _ (by decide)]; decide

private theorem witRegs_feat_false (f : Feature)
    (hf : Sail.Int.toNatChecked (num_of_Feature f) < 259)
    (h0 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL0))
    (h1 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL1))
    (h3 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL3))
    (h4 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_LSE2))
    (h5 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_RAS))
    (h6 : Sail.Int.toNatChecked (num_of_Feature f) ≠ Sail.Int.toNatChecked (num_of_Feature .FEAT_E0PD) := by decide) :
    featureAt witRegs f = false := by
  rw [witFeats_get _ hf]
  simp [h0, h1, h3, h4, h5, h6]

private theorem witRegs_census : CensusReady witRegs := by
  have hDbg89 : featureAt witRegs .FEAT_Debugv8p9 = false := witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hA32_1 : featureAt witRegs .FEAT_AA32EL1 = false := witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMTE2 : featureAt witRegs .FEAT_MTE2 = false := witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hBRBE : featureAt witRegs .FEAT_BRBE = false := witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hRME : featureAt witRegs .FEAT_RME = false := witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hD128 : featureAt witRegs .FEAT_D128 = false := witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hMTE4 : featureAt witRegs .FEAT_MTE4 = false := witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hlim : debugCountLimit witRegs = 16 := by simp [debugCountLimit, hDbg89, hA32_1]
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
    have hm1 : Register.MAIR_EL1.get witRegs = 0xFF#64 := by decide +kernel
    have hm2 : Register.MAIR_EL2.get witRegs = 0#64 := by decide +kernel
    have hm3 : Register.MAIR_EL3.get witRegs = 0#64 := by decide +kernel
    rw [hm1, hm2, hm3]
    have hok0 : MairByteOk witRegs 0#8 := by unfold MairByteOk; decide +kernel
    have hokFF : MairByteOk witRegs 0xFF#8 := by unfold MairByteOk; decide +kernel
    have h0 : ∀ j < 8, mairByte 0#64 j = 0#8 := by
      intro j hj
      match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    have hFF : mairByte 0xFF#64 i = if i = 0 then 0xFF#8 else 0#8 := by
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    rw [h0 i hi, hFF]
    split <;> exact ⟨‹_›, hok0, hok0⟩

private theorem witRegs_kernelCfg : KernelMaintainedCfg witRegs := by
  refine ⟨?_, Or.inr (by decide +kernel), witRegs_census.encoding.mairEncodings, by unfold EL0E0pd1 EL0E0pd1Of; decide +kernel⟩
  intro a ha
  simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide +kernel

private theorem witRegs_implParams : ImplementationParametersWellFormed witRegs := by
  have hfa : featureAt witRegs .FEAT_SME_FA64 = false := witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [ImplementationParametersWellFormed, maximumNonStreamingVectorLength, ValidImplementedVectorLength, hfa]
  decide +kernel

private theorem witRegs_secEnc : SecurityEncodingValid witRegs := by
  have hRME : featureAt witRegs .FEAT_RME = false := witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  simp [SecurityEncodingValid, hRME]

private theorem drawSecurity_ok (l : ChoiceLabel) (s : State) :
    ∃ v, undefined_SecurityState l () s = .ok v s :=
  ⟨_, rfl⟩

private theorem witState_speOff (mem : Std.ExtHashMap Nat (BitVec 8)) :
    Debug.Answers (StatisticalProfilingEnabled ()) (witState mem) false := by
  intro t same
  have hr : t.regs = witRegs := same.1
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

private theorem witRegs_mdscr_ss : _get_MDSCR_EL1_Type_SS (Register.MDSCR_EL1.get witRegs) = 0#1 := by decide +kernel
private theorem witRegs_mdscr_mde : _get_MDSCR_EL1_Type_MDE (Register.MDSCR_EL1.get witRegs) = 0#1 := by decide +kernel
private theorem witRegs_edscr_hde : _get_EDSCR_Type_HDE (Exception.edscrB witRegs) = 0#1 := by decide +kernel
private theorem witRegs_edscr_tda : _get_EDSCR_Type_TDA (Exception.edscrB witRegs) = 0#1 := by decide +kernel
private theorem witRegs_edscr_status : _get_EDSCR_Type_STATUS (Exception.edscrB witRegs) = 2#6 := by decide +kernel
private theorem witRegs_oseccr_slice : BitVec.slice (Register.OSECCR_EL1.get witRegs) 0 32 = 0#32 := by decide +kernel
private theorem witRegs_edecr_rce : _get_EDECR_Type_RCE (Register.EDECR.get witRegs) = 0#1 := by decide +kernel
private theorem witRegs_edecr_osuce : _get_EDECR_Type_OSUCE (Register.EDECR.get witRegs) = 0#1 := by decide +kernel
private theorem witRegs_edecr_ss : _get_EDECR_Type_SS (Register.EDECR.get witRegs) = 0#1 := by decide +kernel
private theorem witRegs_edecr_pme : _get_EDECR_Type_PME (Register.EDECR.get witRegs) = 0#1 := by decide +kernel
private theorem witRegs_mdcr_sbrbe : _get_MDCR_EL3_Type_SBRBE (Register.MDCR_EL3.get witRegs) = 0#2 := by decide +kernel
private theorem witRegs_catchQuiet : (witRegs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32 := by decide +kernel
private theorem witRegs_seeClean : Register.SEE.get witRegs < 0 := by decide +kernel
private theorem witRegs_pmuCounters : PmuCountersWellFormed witRegs := by decide +kernel
private theorem witRegs_btt : UserView.BttNotReset witRegs := by
  intro h; cases h
private theorem witRegs_haveEL3 : haveEL witRegs EL3 = true := by
  unfold haveEL
  simp [EL3, EL0, EL1, EL2, witRegs_feat_aa64el3]

private theorem witState_debugOff (mem : Std.ExtHashMap Nat (BitVec 8)) :
    Debug.Off (witState mem) where
  mdscr := ⟨witRegs_mdscr_ss, witRegs_mdscr_mde⟩
  noHalt := {
    edscr := ⟨_, Debug.edscr_answers _, witRegs_edscr_hde, witRegs_edscr_tda, Or.inr witRegs_edscr_status⟩
    edeccr := by
      have h := Debug.edeccr_answers (witState mem)
      rwa [show BitVec.slice (Register.OSECCR_EL1.get (witState mem).regs) 0 32 = 0#32 from witRegs_oseccr_slice] at h
    edecr := ⟨witRegs_edecr_rce, witRegs_edecr_osuce, witRegs_edecr_ss, witRegs_edecr_pme⟩ }
  speOff := witState_speOff mem
  speIdle := rfl
  brbeOff := Debug.branchRecordAllowed_el0 _ rfl
    (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    witRegs_haveEL3
    witRegs_mdcr_sbrbe

private theorem witState_userReadyCycle (mem : Std.ExtHashMap Nat (BitVec 8)) :
    UserReadyCycle (witState mem) where
  el0 := rfl
  aarch64 := rfl
  aa64el0 := witRegs_feat_aa64el0
  noAArch32Above := ⟨witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                     witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                     witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  implementationParameters := witRegs_implParams
  securityEncoding := witRegs_secEnc
  census := witRegs_census
  seeClean := witRegs_seeClean
  noTx := Or.inr rfl
  cfg := {
    software := witRegs_kernelCfg
    debugOff := witState_debugOff mem
    catchQuiet := witRegs_catchQuiet
    cycleReady := ⟨rfl, rfl⟩
  }

private theorem witState_stepReady (mem : Std.ExtHashMap Nat (BitVec 8)) :
    UserView.StepReady (witState mem) where
  off := witState_debugOff mem
  user := {
    el0 := rfl
    aarch64 := rfl
    aa64el0 := witRegs_feat_aa64el0
    noAArch32Above := ⟨witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                       witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                       witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
    securityEncoding := witRegs_secEnc
    pmuCounters := witRegs_pmuCounters
  }
  btt := witRegs_btt
  cycle := ⟨rfl, rfl⟩

private theorem eq_of_isSomeNS {o : Option SecurityState} (h : isSomeNS o = true) :
    o = some .SS_NonSecure := by
  rcases o with _ | ss
  · cases h
  · cases ss <;> first | rfl | cases h

private theorem memOf_witMapped :
    Translate.memOf (witState witMemMapped) = fun a => (lookupEntries mappedEntries a).getD 0#8 := by
  funext a
  exact insertEntries_getD mappedEntries a

private theorem memOf_witFault :
    Translate.memOf (witState witMemFault) = fun a => (lookupEntries faultEntries a).getD 0#8 := by
  funext a
  exact insertEntries_getD faultEntries a

private theorem witMappedCfg_isSome : (cfgAt (witState witMemMapped) 0x4000#64).isSome = true := by
  decide +kernel

noncomputable def witMappedCfg : Translate.Cfg :=
  (cfgAt (witState witMemMapped) 0x4000#64).get witMappedCfg_isSome

private theorem witMappedCfg_eq : cfgAt (witState witMemMapped) 0x4000#64 = some witMappedCfg :=
  (Option.some_get _).symm

private theorem witMappedAcc_isSome : (ifetchAcc (witState witMemMapped)).isSome = true := by
  decide +kernel

noncomputable def witMappedAcc : AccessDescriptor :=
  (ifetchAcc (witState witMemMapped)).get witMappedAcc_isSome

private theorem witMappedAcc_eq : ifetchAcc (witState witMemMapped) = some witMappedAcc :=
  (Option.some_get _).symm

private theorem witMappedAccess : accessOf witMappedAcc true = fetchAccess := by
  obtain ⟨a, _, _, rfl, _, access, _, _⟩ := ifetchAcc_run witMappedAcc_eq
  exact access

private theorem witMappedReads :
    (translate witMappedCfg (memOf (witState witMemMapped)) (accessOf witMappedAcc true) 0x4000#64).reads =
      [0, 0x2000] := by
  rw [witMappedAccess, memOf_witMapped]
  decide +kernel

private theorem witMapped_inScope :
    InScope (witState witMemMapped) 0x4000#64 witMappedAcc witMappedCfg where
  cfg := witMappedCfg_eq
  el0 := by decide +kernel
  nonsecure := Option.some.inj (eq_of_isSomeNS (by decide +kernel))
  kind := by
    have fetch := congrArg Access.fetch witMappedAccess
    change (witMappedAcc.acctype == .AccessType_IFETCH) = true at fetch
    cases kind : witMappedAcc.acctype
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
    have ns : witMappedAcc.ss = .SS_NonSecure :=
      Option.some.inj (eq_of_isSomeNS (by decide +kernel))
    rw [ns]
    exact eq_of_isSomeNS (by decide +kernel)
  noSPE := rfl
  debugQuiet := ⟨⟨true, by decide +kernel, Or.inr witRegs_mdscr_mde⟩, by decide +kernel⟩
  descMem := by
    intro a ha i hi
    rw [witMappedReads] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;>
    · match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
        refine ⟨?_, by decide +kernel, by decide +kernel⟩
        show ((insertEntries mappedEntries ∅).get? _).isSome = true
        rw [insertEntries_get?_empty]
        decide

private theorem witMapped_fetchScope : UserView.FetchScope (witState witMemMapped) where
  ready := ⟨rfl, rfl, rfl, by decide, rfl⟩
  softwareStepOff := witRegs_mdscr_ss
  scope := ⟨witMappedAcc, witMappedCfg, witMappedAcc_eq, witMapped_inScope⟩

private theorem eq_of_isOkPaNone {pa : Nat} {o : Option (Nat × Option LeafUpdate)}
    (h : isOkPaNone pa o = true) : o = some (pa, none) := by
  rcases o with _ | ⟨p, u⟩
  · cases h
  · rcases u with _ | u
    · simp only [isOkPaNone, beq_iff_eq] at h; subst h; rfl
    · cases h

private theorem witMapped_fetchByte (k : Nat)
    (hcfg : (cfgAt (witState witMemMapped) (0x4000#64 + BitVec.ofNat 64 k)).isSome = true)
    (htr : isOkPaNone (0x4000 + k) (okResult (translate
      ((cfgAt (witState witMemMapped) (0x4000#64 + BitVec.ofNat 64 k)).get hcfg)
      (fun a => (lookupEntries mappedEntries a).getD 0#8)
      fetchAccess (0x4000#64 + BitVec.ofNat 64 k))) = true)
    (hmmio : (!isMMIO (0x4000 + k)) = true) :
    el0FetchByte? (witState witMemMapped) (0x4000#64 + BitVec.ofNat 64 k) =
      lookupEntries mappedEntries (0x4000 + k) := by
  unfold el0FetchByte?
  rw [(Option.some_get hcfg).symm, memOf_witMapped]
  simp only [Bind.bind, Option.bind, eq_of_isOkPaNone htr, Translate.need, hmmio, ite_true, applyUpdate]
  exact insertEntries_get?_empty mappedEntries (0x4000 + k)

private theorem witMapped_wordAtPC :
    UserView.fetchWord? (witState witMemMapped) (witState witMemMapped).regs._PC =
      some (Add.encode witAddFields) := by
  have hb0 : el0FetchByte? (witState witMemMapped) 0x4000#64 = lookupEntries mappedEntries 0x4000 :=
    witMapped_fetchByte 0 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hb1 : el0FetchByte? (witState witMemMapped) (0x4000#64 + 1) = lookupEntries mappedEntries 0x4001 :=
    witMapped_fetchByte 1 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hb2 : el0FetchByte? (witState witMemMapped) (0x4000#64 + 2) = lookupEntries mappedEntries 0x4002 :=
    witMapped_fetchByte 2 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have hb3 : el0FetchByte? (witState witMemMapped) (0x4000#64 + 3) = lookupEntries mappedEntries 0x4003 :=
    witMapped_fetchByte 3 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  change fetchWord? (witState witMemMapped) 0x4000#64 = some (Add.encode witAddFields)
  unfold fetchWord?
  simp only [hb0, hb1, hb2, hb3]
  decide

private theorem witMapped_noPendingInt :
    ∃ req s0 s1,
      UserView.cycleDraws (witState witMemMapped) = .ok req s0 ∧
      TakePendingInterrupts req s0 = .ok false s1 := by
  have h : witNoPendingIntCheck witMemMapped = true := by decide +kernel
  unfold witNoPendingIntCheck at h
  split at h
  · rename_i req s0 h0
    split at h
    · rename_i s1 h1
      exact ⟨req, s0, s1, h0, h1⟩
    · cases h
  · cases h

private theorem witFaultCfg_isSome : (cfgAt (witState witMemFault) 0x4000#64).isSome = true := by
  decide +kernel

noncomputable def witFaultCfg : Translate.Cfg :=
  (cfgAt (witState witMemFault) 0x4000#64).get witFaultCfg_isSome

private theorem witFaultCfg_eq : cfgAt (witState witMemFault) 0x4000#64 = some witFaultCfg :=
  (Option.some_get _).symm

private theorem witFaultAcc_isSome : (ifetchAcc (witState witMemFault)).isSome = true := by
  decide +kernel

noncomputable def witFaultAcc : AccessDescriptor :=
  (ifetchAcc (witState witMemFault)).get witFaultAcc_isSome

private theorem witFaultAcc_eq : ifetchAcc (witState witMemFault) = some witFaultAcc :=
  (Option.some_get _).symm

private theorem witFaultAccess : accessOf witFaultAcc true = fetchAccess := by
  obtain ⟨a, _, _, rfl, _, access, _, _⟩ := ifetchAcc_run witFaultAcc_eq
  exact access

private theorem witFaultReads :
    (translate witFaultCfg (memOf (witState witMemFault)) (accessOf witFaultAcc true) 0x4000#64).reads =
      [0] := by
  rw [witFaultAccess, memOf_witFault]
  decide +kernel

private theorem witFault_inScope :
    InScope (witState witMemFault) 0x4000#64 witFaultAcc witFaultCfg where
  cfg := witFaultCfg_eq
  el0 := by decide +kernel
  nonsecure := Option.some.inj (eq_of_isSomeNS (by decide +kernel))
  kind := by
    have fetch := congrArg Access.fetch witFaultAccess
    change (witFaultAcc.acctype == .AccessType_IFETCH) = true at fetch
    cases kind : witFaultAcc.acctype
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
    have ns : witFaultAcc.ss = .SS_NonSecure :=
      Option.some.inj (eq_of_isSomeNS (by decide +kernel))
    rw [ns]
    exact eq_of_isSomeNS (by decide +kernel)
  noSPE := rfl
  debugQuiet := ⟨⟨true, by decide +kernel, Or.inr witRegs_mdscr_mde⟩, by decide +kernel⟩
  descMem := by
    intro a ha i hi
    rw [witFaultReads] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ =>
      refine ⟨?_, by decide +kernel, by decide +kernel⟩
      show ((insertEntries faultEntries ∅).get? _).isSome = true
      rw [insertEntries_get?_empty]
      decide

private theorem witFault_fetchScope : UserView.FetchScope (witState witMemFault) where
  ready := ⟨rfl, rfl, rfl, by decide, rfl⟩
  softwareStepOff := witRegs_mdscr_ss
  scope := ⟨witFaultAcc, witFaultCfg, witFaultAcc_eq, witFault_inScope⟩

private theorem witFault_allFaults :
    ∀ alt ∈ (Translate.translate witFaultCfg (Translate.memOf (witState witMemFault))
        UserView.fetchAccess (witState witMemFault).regs._PC).alts,
      ∃ kind level, alt.outcome = .fault kind level := by
  rw [memOf_witFault]
  let isFault : Translate.Alt → Bool := fun alt => match alt.outcome with
    | .fault _ _ => true
    | .ok _ _ _ _ => false
  have hall : (Translate.translate witFaultCfg (fun a => (lookupEntries faultEntries a).getD 0#8)
      UserView.fetchAccess 0x4000#64).alts.all isFault = true := by
    decide +kernel
  intro alt hmem
  have h := List.all_eq_true.mp hall alt hmem
  cases ho : alt.outcome with
  | ok pa attrs ng gp => simp [isFault, ho] at h
  | fault k l => exact ⟨k, l, rfl⟩

private theorem witFault_noPendingInt :
    ∃ req s0 s1,
      UserView.cycleDraws (witState witMemFault) = .ok req s0 ∧
      TakePendingInterrupts req s0 = .ok false s1 := by
  have h : witNoPendingIntCheck witMemFault = true := by decide +kernel
  unfold witNoPendingIntCheck at h
  split at h
  · rename_i req s0 h0
    split at h
    · rename_i s1 h1
      exact ⟨req, s0, s1, h0, h1⟩
    · cases h
  · cases h

private theorem witRegs_syncCfg : UserView.CycleSynchronousEntryConfig witRegs :=
  ⟨Exception.EntryLivenessConfig.intro
     witRegs_feat_aa64el0
     (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     ⟨witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
     (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
     witRegs_implParams,
   witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
   witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩

private theorem witStateS5_speOff :
    Debug.Answers (StatisticalProfilingEnabled ()) witStateS5 false := by
  intro t same
  have hr : t.regs = witRegsS5 := same.1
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

private theorem witStateS5_debugOff : Debug.Off witStateS5 where
  mdscr := ⟨witRegs_mdscr_ss, witRegs_mdscr_mde⟩
  noHalt := {
    edscr := ⟨_, Debug.edscr_answers _, witRegs_edscr_hde, witRegs_edscr_tda, Or.inr witRegs_edscr_status⟩
    edeccr := by
      have h := Debug.edeccr_answers witStateS5
      rwa [show BitVec.slice (Register.OSECCR_EL1.get witStateS5.regs) 0 32 = 0#32 from witRegs_oseccr_slice] at h
    edecr := ⟨witRegs_edecr_rce, witRegs_edecr_osuce, witRegs_edecr_ss, witRegs_edecr_pme⟩ }
  speOff := witStateS5_speOff
  speIdle := rfl
  brbeOff := Debug.branchRecordAllowed_el0 _ rfl
    (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    witRegs_haveEL3
    witRegs_mdcr_sbrbe

private theorem witStateS5_cfg : Cycle.Cfg witStateS5 where
  software := by
    refine ⟨fun a ha => ?_, witRegs_kernelCfg.edscrNonDebug, witRegs_kernelCfg.mair, witRegs_kernelCfg.e0pd1⟩
    have hold := witRegs_kernelCfg.atoms a ha
    simp only [kernelMaintainedCfgAtoms, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hold
  debugOff := witStateS5_debugOff
  catchQuiet := witRegs_catchQuiet
  cycleReady := ⟨rfl, rfl⟩

public section

/-- Item 1 reusable satisfiability witness: `UserReadyCycle s ∧ FetchScope s` is inhabited by a
concrete mapped EL0 AArch64 reference state. -/
theorem s3_userReadyCycle_fetchScope_sat :
    ∃ s : State, UserReadyCycle s ∧ UserView.FetchScope s :=
  ⟨witState witMemMapped, witState_userReadyCycle witMemMapped, witMapped_fetchScope⟩

/-- Item 1 reusable satisfiability witness: `Exception.Iesb.EntryCtx 1#2 s ∧ Exception.CatchQuiet s`
is inhabited by the same concrete EL0 AArch64 reference state. -/
theorem s6_entryCtx_catchQuiet_sat :
    ∃ s : State, Exception.Iesb.EntryCtx 1#2 s ∧ Exception.CatchQuiet s := by
  refine ⟨witState witMemMapped, ?_, witRegs_catchQuiet⟩
  exact UserView.Decode.exceptionEntry_ctx_of_halted (witState witMemMapped) (witState witMemMapped)
    ⟨rfl, rfl, rfl, rfl⟩
    (witState_stepReady witMemMapped).user
    (by unfold haltedAt; decide +kernel)
    (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    1#2 (Or.inl rfl) (fun h => by cases h)

/-- Item 1 reusable satisfiability witness: the S5 `endOfInstruction` hypothesis bundle (with
`ShouldAdvanceSS = true` exercising the NonSecure single-step routing branch) is inhabited. -/
theorem s5_endOfInstr_hyp_sat :
    ∃ s : State,
      Cycle.Cfg s ∧ s.regs.PSTATE.EL = 0#2 ∧
      Register.__ThisInstrEnc.get s.regs = .__A64 ∧
      Register.ShouldAdvanceIT.get s.regs = false ∧
      (Register.ShouldAdvanceSS.get s.regs = true →
        featureAt s.regs .FEAT_RME = false ∧
        haveEL s.regs EL3 = true ∧
        _get_SCR_EL3_Type_NS (Register.SCR_EL3.get s.regs) = 1#1 ∧
        noAArch32Above s.regs ∧
        featureAt s.regs .FEAT_AA64EL0 = true) :=
  ⟨witStateS5, witStateS5_cfg, rfl, rfl, rfl, fun _ =>
    ⟨witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
     witRegs_haveEL3,
     by decide +kernel,
     ⟨witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
     witRegs_feat_aa64el0⟩⟩

/-- Satisfiability witness for `PilotAddImmHyp`: the single-state clean ADD-immediate cycle
hypotheses are non-vacuously inhabited by a concrete mapped AArch64 EL0 state. -/
theorem pilot_addImm_hyp_sat : ∃ s x, PilotAddImmHyp s x :=
  ⟨witState witMemMapped, witAddFields, {
    ready := witState_userReadyCycle witMemMapped
    btt := witRegs_btt
    scope := witMapped_fetchScope
    nonSecure := ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemMapped, witMapped_fetchScope⟩))).2
    noBti := rfl
    wordAtPC := witMapped_wordAtPC
    noPendingInt := witMapped_noPendingInt
  }⟩

/-- Satisfiability witness for `PilotFetchFaultHyp`: the single-state faulting-fetch cycle
hypotheses are non-vacuously inhabited by a concrete unmapped AArch64 EL0 state. -/
theorem pilot_fetchFault_hyp_sat : ∃ s c, PilotFetchFaultHyp s c :=
  ⟨witState witMemFault, witFaultCfg, {
    ready := witState_userReadyCycle witMemFault
    btt := witRegs_btt
    scope := witFault_fetchScope
    nonSecure := ((UserView.cycleExecReady_iff _).mp
      (UserView.prefetch_to_exec ((UserView.cyclePreFetchReady_iff _).mpr
        ⟨witState_stepReady witMemFault, witFault_fetchScope⟩))).2
    cfg := witFaultCfg_eq
    allFaults := witFault_allFaults
    syncCfg := witRegs_syncCfg
    noPendingInt := witFault_noPendingInt
  }⟩

/-- Satisfiability witness for `s6_exceptionEntry_far`: concrete EL1 reporting entry with
`EntryCtx 1#2 s`, `CatchQuiet s`, `AArch64_TakeException 1#2 rec ret off s = .error (.User e) t`,
`reports rec = true`, and `reportsFar rec.exceptype = true`. -/
theorem s6_exceptionEntry_far_sat :
    ∃ (el : BitVec 2) (rec : ExceptionRecord) (ret : BitVec 64) (off : Int)
      (s : State) (e : ArmFull.exception) (t : State),
      (el = 1#2 ∨ el = 2#2) ∧
      Exception.Iesb.EntryCtx el s ∧
      Exception.CatchQuiet s ∧
      AArch64_TakeException el rec ret off s = .error (.User e) t ∧
      Exception.reports rec = true ∧
      Exception.reportsFar rec.exceptype = true := by
  let excRec : ExceptionRecord :=
    { (default : ExceptionRecord) with exceptype := .Exception_InstructionAbort, pavalid := false, vaddress := 0x4000#64 }
  have hctx : Exception.Iesb.EntryCtx 1#2 (witState witMemMapped) :=
    UserView.Decode.exceptionEntry_ctx_of_halted (witState witMemMapped) (witState witMemMapped)
      ⟨rfl, rfl, rfl, rfl⟩ (witState_stepReady witMemMapped).user
      (by unfold haltedAt; decide +kernel)
      (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (witRegs_feat_false _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      1#2 (Or.inl rfl) (fun h => by cases h)
  have hkind : Exception.EntryLivenessKind excRec.exceptype :=
    (Exception.entryLivenessKind_iff _).2 (by simp [excRec])
  have hlen : Exception.EntryReportReadsLength excRec.exceptype →
      (witState witMemMapped).regs.__ThisInstrEnc ≠ .__T16 := by
    rw [Exception.entryReportReadsLength_iff]
    simp [excRec]
  obtain ⟨t, ht⟩ := Exception.takeException_el0_taken 1#2 excRec 0x4000#64 0 (witState witMemMapped)
    hctx witRegs_catchQuiet rfl witRegs_syncCfg.1 ⟨hkind, hlen, rfl⟩
  exact ⟨1#2, excRec, 0x4000#64, 0, witState witMemMapped, .Error_ExceptionTaken (), t,
    Or.inl rfl, hctx, witRegs_catchQuiet, ht, rfl, rfl⟩

end


end IsaWitness.Std.Cycle.Proof
