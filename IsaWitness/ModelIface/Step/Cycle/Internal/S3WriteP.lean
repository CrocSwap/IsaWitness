/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Step.Interface.S3WriteP
public import IsaWitness.ModelIface.Step.Shims
import IsaWitness.ModelIface.Core.Tools.ProjectionFrame

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Mem
open IsaWitness.Std.Mem.Store IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
open IsaWitness.Std.Exception IsaWitness.Std.UserView

namespace IsaWitness.ModelIface.Step.S3WriteP
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 30000

variable [IsaWitness.ModelIface.Step.StepFacts]

private theorem dataTranslation_cases_wp (c : Cfg) (mem : PhysMem) (acc : Access) (va : BitVec 64)
    (data : acc.fetch = false) :
    (∃ alt pa attrs ng gp, (translate c mem acc va).alts = [alt] ∧
      alt.outcome = .ok pa attrs ng gp) ∨
    (∀ alt ∈ (translate c mem acc va).alts,
      ∃ kind level, alt.outcome = .fault kind level) := by
  obtain noLeaf | ⟨fresh, reads, kind, level, failed⟩ |
      ⟨fresh, reads, level, ptr, desc, perms, leaf⟩ := translate_cases c mem acc va
  · right
    rw [translate_noleaf c mem acc va noLeaf]
    intro alt member; rw [List.mem_singleton] at member; subst alt; exact ⟨_, _, rfl⟩
  · right
    rw [translate_walkErr c mem acc va fresh failed]
    intro alt member; rw [List.mem_singleton] at member; subst alt; exact ⟨kind, level, rfl⟩
  · obtain ⟨badAlign, badPerm, device, af, db, _, _, dev, _, _, shape⟩ :=
      translate_ok_shape c mem acc va fresh leaf
    have noIFetch : device = false := by simp [dev, data]
    have faultAlts (kind : FaultKind) : ∀ alt ∈ fAlts level ptr desc af db kind,
        ∃ reason atLevel, alt.outcome = .fault reason atLevel := by
      intro alt member; unfold fAlts at member
      obtain ⟨flag, _, inner⟩ := List.mem_flatMap.mp member
      obtain ⟨writeback, _, rfl⟩ := List.mem_map.mp inner
      exact ⟨kind, level, rfl⟩
    rw [shape]
    cases alignment : badAlign
    · cases perm : badPerm
      · left
        simp only [alignment, perm, Bool.false_eq_true, noIFetch, ite_false]
        exact ⟨_, _, _, _, _, rfl, rfl⟩
      · simp only [noIFetch, Bool.false_eq_true, ite_false, ite_true]
        exact Or.inr (faultAlts .permission)
    · simp only [alignment, ite_true]
      exact Or.inr (faultAlts .alignment)

private theorem pairAlign_wp {va : BitVec 64} {n : Nat} (width : n = 8 ∨ n = 16) :
    IsAligned__1 va (Int.toNatChecked ((n : Int).ediv 2)) = isAligned va (n / 2) := by
  rcases width with rfl | rfl
  · cases h : isAligned va 4
    · exact isAligned1_false va 4 (by decide) h
    · exact isAligned1_of va 4 (by decide) (by unfold isAligned at h; simpa using h)
  · cases h : isAligned va 8
    · exact isAligned1_false va 8 (by decide) h
    · exact isAligned1_of va 8 (by decide) (by unfold isAligned at h; simpa using h)

private theorem result_after_ok_wp {α β : Type} {m : SailM α} {k : α → SailM β} {s : State}
    {P : EStateM.Result (Sail.Error exception) State β → Prop} {Q : α → State → Prop}
    (h1 : Runs m s Q) (h2 : ∀ a t, Q a t → P (k a t)) :
    P ((m >>= k) s) := by
  obtain ⟨a, t, hm, hq⟩ := h1
  simp only [bind, EStateM.bind, hm]
  exact h2 a t hq

private theorem bind_okS_wp {α β : Type} {m : SailM α} {k : α → SailM β} {s t : State} {a : α}
    (h : m s = .ok a t) : (m >>= k) s = k a t := by
  simp only [bind, EStateM.bind, h]

private theorem memSingleSet_fault_taken_wp (s : State) (va : BitVec 64) (n : Nat)
    (acc : AccessDescriptor) (aligned pair : Bool) (value : BitVec (n * 8))
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (lse : featureAt s.regs .FEAT_LSE2 = true) (mte : featureAt s.regs .FEAT_MTE2 = false)
    (translateFault : ∀ st, Frame s st → ∃ ad u,
      AArch64_TranslateAddress va acc aligned n st = .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final) :
    ∃ final, AArch64_MemSingle_set__1 va n acc aligned pair value s =
      .error (.User (.Error_ExceptionTaken ())) final := by
  let taken (result : EStateM.Result (Sail.Error exception) State Unit) :=
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final
  change taken (AArch64_MemSingle_set__1 va n acc aligned pair value s)
  unfold AArch64_MemSingle_set__1
  have sizeOk : ArmFull.assert ((n == 1) || ((n == 2) || ((n == 4) || ((n == 8) || (n == 16)))))
      "sail-inputs/03-v8_base.sail:28082.69-28082.70" s = .ok () s := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [bind_okS_wp sizeOk]
  have lseOn : HaveLSE2Ext () s = .ok true s := by
    rw [HaveLSE2Ext, feature_run, lse]
  rw [bind_okS_wp lseOn]
  simp only [ite_true]
  have n16 : ((n : Int) ≤b 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  have inQuantity : AllInAlignedQuantity va n 16 s = .ok true s := by
    unfold AllInAlignedQuantity
    rw [bind_okS_wp (show ArmFull.assert ((n : Int) ≤b 16) _ s = .ok () s by rw [n16]; rfl)]
    exact congrArg (fun result => EStateM.Result.ok result s) quantity
  refine result_after_ok_wp (P := taken)
    (Runs.bind ⟨true, s, inQuantity, Runs.assert rfl rfl⟩ :
      Runs (do
        let valid ← AllInAlignedQuantity va n 16
        ArmFull.assert valid "sail-inputs/03-v8_base.sail:28085.54-28085.55") s
        (fun _ u => u = s)) fun _ u stateEq => ?_
  subst u
  have tagQuery : (do
      let enabled ← HaveMTE2Ext ()
      pure (enabled && acc.tagchecked) : SailM Bool) s = .ok false s := by
    have off : HaveMTE2Ext () s = .ok false s := by rw [HaveMTE2Ext, feature_run, mte]
    rw [bind_okS_wp off]; simp only [Bool.false_and]; rfl
  refine result_after_ok_wp (P := taken)
    (⟨false, s, tagQuery, rfl, rfl⟩ :
      Runs (do let enabled ← HaveMTE2Ext (); pure (enabled && acc.tagchecked)) s
        (fun value u => value = false ∧ u = s)) fun tagEnabled u post => ?_
  obtain ⟨rfl, stateEq⟩ := post
  subst u
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  obtain ⟨ad, u, completed, fault, abort⟩ := translateFault s (Frame.refl s)
  refine result_after_ok_wp (P := taken)
    (⟨ad, u, completed, fault, abort⟩ : Runs (AArch64_TranslateAddress va acc aligned n) s
      (fun result state => IsFault result = true ∧
        ∃ final, AArch64_Abort va result.fault state =
          .error (.User (.Error_ExceptionTaken ())) final)) ?_
  intro result state post
  obtain ⟨faulty, final, stops⟩ := post
  simp only [faulty, ite_true]
  exact ⟨final, by simp only [bind, EStateM.bind, stops]⟩

private theorem memSet2_data_quantity_fault_taken_wp {s : State} {va : BitVec 64} {n : Nat}
    {acc : AccessDescriptor} {c : Cfg} (scope : InScope s va acc c) (store : StoreAcc acc)
    (memory : MemPremises s)
    (noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false)
    (v : BitVec (n * 8)) (pair : Bool)
    (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false)
    (translateFault : ∀ st, Frame s st → ∃ ad u,
      AArch64_TranslateAddress va acc
        (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))) n st =
          .ok ad u ∧ IsFault ad = true ∧
      ∃ final, AArch64_Abort va ad.fault u = .error (.User (.Error_ExceptionTaken ())) final) :
    ∃ final, Mem_set__2 va n acc pair false v s =
      .error (.User (.Error_ExceptionTaken ())) final := by
  let taken (result : EStateM.Result (Sail.Error exception) State Unit) :=
    ∃ final, result = .error (.User (.Error_ExceptionTaken ())) final
  change taken (Mem_set__2 va n acc pair false v s)
  have hbe : LdstKit.BigEnd.bigEnd0 s.regs = false := by
    unfold runVal at little
    have hnot : (acc.acctype == .AccessType_NV2) = false := by
      rcases store.gpr with h | h <;> rw [h] <;> rfl
    rw [LdstKit.BigEnd.bigEndian_run' acc.acctype hnot s
      ⟨scope.execEL0, scope.aarch64, scope.noA32, scope.aa64el0⟩] at little
    exact Option.some.inj little
  unfold Mem_set__2; dsimp only
  simp only [Bool.false_eq_true, ite_false, noHalves]
  refine result_after_ok_wp (P := taken)
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1646) (fun label => FrameOk.undefConstraint label))
      (fun _ _ frame => frame)) fun _ t frame => ?_
  refine result_after_ok_wp (P := taken)
    (Runs.frameOk (FrameOk.bind (FrameOk.occ 1647) (fun label => FrameOk.undefBool label))
      (fun _ _ draw => draw)) fun _ u draw => ?_
  have init := frame.trans draw
  have alignGuard : Runs
      (if !IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
       then AArch64_UnalignedAccessFaults acc va n else pure false)
      u (fun b before => b = false ∧ Frame u before) := by
    cases aligned :
        IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))
    · simpa only [aligned, Bool.not_false, ite_true] using
        (unalignedFaults_run scope store memory init.1 (n := (n : Int)))
    · simpa only [aligned, Bool.not_true, Bool.false_eq_true, ite_false] using
        (Runs.pure ⟨rfl, Frame.refl u⟩ :
          Runs (pure false) u (fun b before => b = false ∧ Frame u before))
  refine result_after_ok_wp (P := taken) alignGuard fun _ before alignPost => ?_
  obtain ⟨rfl, alignFrame⟩ := alignPost
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have checked := init.trans alignFrame
  have hnot : (acc.acctype == .AccessType_NV2) = false := by
    rcases store.gpr with h | h <;> rw [h] <;> rfl
  rw [bind_okS_wp (LdstKit.BigEnd.bigEndian_run' acc.acctype hnot before
    ⟨by rw [checked.1]; exact scope.execEL0, by rw [checked.1]; exact scope.aarch64,
     by rw [checked.1]; exact scope.noA32, by rw [checked.1]; exact scope.aa64el0⟩)]
  have littleAt : LdstKit.BigEnd.bigEnd0 before.regs = false := by rw [checked.1]; exact hbe
  simp only [littleAt, Bool.false_eq_true, ite_false, pure_bind]
  let atStore := LdstKit.BigEnd.bigEndState before
  have total := checked.trans (frame_bigEndState before)
  have lseOn : HaveLSE2Ext () atStore = .ok true atStore := by
    rw [HaveLSE2Ext, feature_run, total.1, memory.lse2]
  have n16 : ((n : Int) ≤b 16) = true := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  have inQuantity : AllInAlignedQuantity va n 16 atStore = .ok true atStore := by
    unfold AllInAlignedQuantity
    rw [bind_okS_wp (show ArmFull.assert ((n : Int) ≤b 16) _ atStore = .ok () atStore by
      rw [n16]; rfl)]
    exact congrArg (fun result => EStateM.Result.ok result atStore) quantity
  have query : (do if ← HaveLSE2Ext () then AllInAlignedQuantity va n 16 else pure false :
      SailM Bool) atStore = .ok true atStore := by
    rw [bind_okS_wp lseOn]; simpa only [ite_true] using inQuantity
  rw [bind_okS_wp query]; simp only [ite_true]
  have sizeOk : ArmFull.assert (((((n == 1) || (n == 2)) || (n == 4)) || (n == 8)) || (n == 16))
      "sail-inputs/03-v8_base.sail:28292.52-28292.53" atStore = .ok () atStore := by
    rcases width with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [bind_okS_wp sizeOk]
  exact memSingleSet_fault_taken_wp atStore va n acc
    (IsAligned__1 va (if pair then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))) pair
    (Sail.BitVec.castWidth v) width quantity (by rw [total.1]; exact memory.lse2)
    (by rw [total.1]; exact memory.noMTE2) (fun cut last => translateFault cut (total.trans last))


private def debugReadFrame_wp (s : State) := (s.regs, s.mem, s.tags, s.events)

source_success_projection_frame securityAt_rmte_wp :
  (fun (el : BitVec 2) => SecurityStateAtEL el) using debugReadFrame_wp

private theorem catchQuiet_of_off_wp (s t : State) (off : Debug.Off s) (hr : t.regs = s.regs) :
    CatchQuiet t := by
  obtain ⟨u, hu, _⟩ := off.noHalt.edeccr s ⟨rfl, rfl, rfl, rfl⟩
  simp only [EDECCR_read, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get] at hu
  have hval := (EStateM.Result.ok.inj hu).1
  have hsub : BitVec.updateSubrange (Register._EDECCR.get s.regs) 31 0
      (BitVec.slice (Register.OSECCR_EL1.get s.regs) 0 32) =
      (Register.OSECCR_EL1.get s.regs).extractLsb' 0 32 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.slice,
      BitVec.getElem_extractLsb', hi]
  change (t.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
  rw [hr]
  simpa only [Register.OSECCR_EL1, Regs.ref_BitVec_64] using hsub.symm.trans hval

private theorem halted_of_off_wp (s : State) (off : Debug.Off s) :
    haltedAt s.regs = false := by
  obtain ⟨w, hans, _, _, hst⟩ := off.noHalt.edscr
  obtain ⟨u, hu, _⟩ := hans s ⟨rfl, rfl, rfl, rfl⟩
  simp only [EDSCR_read, bind, EStateM.bind, pure, EStateM.pure,
    PreSail.readReg, get, getThe, MonadStateOf.get, EStateM.get] at hu
  have hw := (EStateM.Result.ok.inj hu).1
  unfold haltedAt; dsimp only; rw [hw]
  rcases hst with h1 | h1 <;> simp [h1]

private theorem el2Enabled_haveEL_wp (s : State) (h : (el2Enabled s).1 = true) :
    haveEL s.regs EL2 = true := by
  cases available : haveEL s.regs EL2
  · simp [el2Enabled, available] at h
  · rfl

private theorem entryCtx_of_ready_wp (s before : State) (hr : before.regs = s.regs)
    (phase : CycleExecReady s) (noTme : featureAt s.regs .FEAT_TME = false)
    (target : BitVec 2) (levels : target = EL1 ∨ target = EL2)
    (targetEnabled : target = EL2 → (el2Enabled s).1 = true) :
    Iesb.EntryCtx target before := by
  have user := phase.1.user
  have off := phase.1.off
  have noRme := phase.2.1
  have levelNotZero : target ≠ EL0 := by rcases levels with rfl | rfl <;> decide
  have available : haveEL s.regs target = true := by
    rcases levels with rfl | rfl
    · rfl
    · exact el2Enabled_haveEL_wp s (targetEnabled rfl)
  have enabled (targetIs2 : target = EL2) : (el2Enabled before).1 = true :=
    (el2Enabled_congr s before hr user.noAArch32Above.2.2).trans (targetEnabled targetIs2)
  have no32 : noAArch32Above before.regs := hr ▸ user.noAArch32Above
  have hHalt : haltedAt s.regs = false := halted_of_off_wp s off
  refine ⟨?_, ?_, ?_, levelNotZero, hr ▸ user.aarch64, ?_, ?_, ?_⟩
  · change HaveEL target before = .ok true before
    rw [IsaWitness.Std.Regime.haveEL_run, hr, available]
  · have frame := elUsing_frame target before
    refine ⟨(elUsing target before).2, ?_, frame.1, frame.2.1, frame.2.2.2.2.2.2, frame.2.2.1⟩
    rw [elUsing_run _ _ levelNotZero, elUsing_false _ _ no32 levelNotZero]
  · rw [hr, user.el0]; exact Nat.zero_le _
  · change Halted () before = .ok false before
    rw [IsaWitness.Std.halted_run, hr, hHalt]
  · exact Or.inl (by
      unfold HaveTME
      simpa only [show featureAt before.regs .FEAT_TME = false from hr ▸ noTme]
        using isFeatureImplemented_query .FEAT_TME before)
  · obtain ⟨value, final, ran⟩ := securityAtEL_noRme_ok target before (hr ▸ noRme) no32 enabled
    have hfr := securityAt_rmte_wp target before value final ran
    exact ⟨value, final, ran, congrArg Prod.fst hfr, congrArg (·.2.1) hfr,
      congrArg (·.2.2.1) hfr, congrArg (·.2.2.2) hfr⟩

private theorem abort_taken_of_ready {s u : State} {va : BitVec 64} {fault : FaultRecord}
    (phase : CycleExecReady s) (lcfg : EntryLivenessConfig s.regs)
    (noTme : featureAt s.regs .FEAT_TME = false) (noNv2 : featureAt s.regs .FEAT_NV2 = false)
    (notT16 : s.regs.«__ThisInstrEnc» ≠ .__T16)
    (hregs : u.regs = s.regs) (shape : TranslationFaultShape fault)
    (data : (fault.access.acctype == .AccessType_IFETCH) = false) :
    ∃ final, AArch64_Abort va fault u = .error (.User (.Error_ExceptionTaken ())) final := by
  have huserU : Debug.UserCtx u := by
    have h := phase.1.user
    exact ⟨hregs.symm ▸ h.el0, hregs.symm ▸ h.aarch64, hregs.symm ▸ h.noAArch32Above,
      hregs.symm ▸ h.securityEncoding, hregs.symm ▸ h.aa64el0, hregs.symm ▸ h.pmuCounters⟩
  have hlead := dataAbort_handoff_with_record va fault u huserU shape data
    (hregs.symm ▸ noNv2) (hregs.symm ▸ lcfg.2.2.2.2.2.1)
  obtain ⟨action, mid, ⟨rec, htype, hpav, rfl⟩, same, hEq⟩ := hlead
  rw [hEq]
  have hte : ∃ mid', take_exception (some fault) mid = .ok () mid' ∧ mid'.regs = mid.regs := by
    refine ⟨{ mid with events := mid.events.push (.takeException (some fault)) }, ?_, rfl⟩
    rfl
  obtain ⟨mid', hte', hregsM'⟩ := hte
  rw [bind_okS_wp hte']
  have hregsAll : mid'.regs = s.regs := hregsM'.trans (same.1.trans hregs)
  let tel := abortTarget (el2Enabled u).1 ((Register.HCR_EL2.get u.regs).getLsbD 27) false
  have hlevels : tel = EL1 ∨ tel = EL2 := by
    unfold tel abortTarget
    cases (el2Enabled u).1 <;> cases (Register.HCR_EL2.get u.regs).getLsbD 27 <;> decide
  have hel2 : tel = EL2 → (el2Enabled s).1 = true := by
    intro h2
    have heq : (el2Enabled s).1 = (el2Enabled u).1 :=
      (el2Enabled_congr s u hregs phase.1.user.noAArch32Above.2.2).symm
    unfold tel abortTarget at h2
    cases he : (el2Enabled u).1
    · simp [he, EL1, EL2] at h2
    · exact heq.trans he
  have hctx := entryCtx_of_ready_wp s mid' hregsAll phase noTme tel hlevels hel2
  have hquiet := catchQuiet_of_off_wp s mid' phase.1.off hregsAll
  have hrec : EntryLivenessRecord mid'.regs rec := by
    refine ⟨?_, fun _ => hregsAll.symm ▸ notT16, hpav⟩
    rw [entryLivenessKind_iff, htype]; simp
  exact takeException_el0_taken tel rec u.regs._PC 0 mid' hctx hquiet
    (hregsAll.symm ▸ phase.1.user.el0) (hregsAll.symm ▸ lcfg) hrec

theorem memSet1Pair_tags_pf {s : State} {va : BitVec 64} {n : Nat} {acc : AccessDescriptor}
    {c : Translate.Cfg}
    (phase : CycleExecReady s) (lcfg : EntryLivenessConfig s.regs)
    (noTme : featureAt s.regs .FEAT_TME = false) (noNv2 : featureAt s.regs .FEAT_NV2 = false)
    (notT16 : s.regs.«__ThisInstrEnc» ≠ .__T16)
    (scope : Translate.InScope s va acc c) (store : StoreAcc acc)
    (gpr : acc.acctype = .AccessType_GPR) (memory : MemPremises s)
    (width : n = 8 ∨ n = 16) (quantity : inQuantity16 va n)
    (little : runVal (BigEndian acc.acctype) s = some false) (v : BitVec (n * 8))
    (ram : ∀ alt ∈ (translate c (memOf s) (accessOf acc (isAligned va (n / 2))) va).alts,
      ∀ pa attrs ng gp, alt.outcome = .ok pa attrs ng gp →
        (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56) :
    ∀ t, Mem_set__1 va n acc true v s = .ok () t → t.tags = s.tags := by
  intro t ht
  simp only [Mem_set__1, Sail.BitVec.castWidth_eq] at ht
  have notFetch : ∀ al, (accessOf acc al).fetch = false := fun al => by
    unfold accessOf; rw [gpr]; rfl
  have noHalves : (acc.acctype == .AccessType_ASIMD && n == 16 && IsAligned__1 va 8) = false := by
    rw [gpr]; rfl
  rcases dataTranslation_cases_wp c (memOf s)
      (accessOf acc (isAligned va (n / 2))) va (notFetch _) with
    ⟨alt, pa, attrs, ng, gp, singleton, outcome⟩ | faults
  · have chunks : ∀ selected ∈ (translate c (memOf s)
        (accessOf acc (isAligned va (n / 2))) va).alts,
        ∃ pa attrs ng gp, selected.outcome = .ok pa attrs ng gp ∧
          (∀ i < n, isMMIO (pa + i) = false) ∧ pa + n ≤ 2 ^ 56 := by
      intro selected member
      rw [singleton, List.mem_singleton] at member; subst selected
      exact ⟨pa, attrs, ng, gp, outcome,
        ram alt (by rw [singleton]; exact List.mem_singleton_self _) pa attrs ng gp outcome⟩
    cases aligned : isAligned va (n / 2)
    · obtain ⟨⟨⟩, final, completed, post⟩ := memSet2_unalignedPairQ_run false v scope store memory
        width aligned quantity little (by simpa only [aligned] using chunks) noHalves
      have ht' := completed.symm.trans ht
      cases ht'
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, htg⟩ := post; exact htg
    · have natural : va.toNat % (n / 2) = 0 := by unfold isAligned at aligned; simpa using aligned
      obtain ⟨⟨⟩, final, completed, post⟩ := memSet2_pairQ_run false v scope store memory
        width natural quantity little (by simpa only [aligned] using chunks) noHalves
      have ht' := completed.symm.trans ht
      cases ht'
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, htg⟩ := post; exact htg
  · have hfault : ∃ final, Mem_set__2 va n acc true false v s =
        .error (.User (.Error_ExceptionTaken ())) final := by
      apply memSet2_data_quantity_fault_taken_wp scope store memory noHalves v true
        (by omega) quantity little
      intro st frame
      have scopeSt : InScope st va acc c := inScope_same_regs_mem scope frame.1 frame.2.1
      have hrun := translateAddress_with_fault_shape scopeSt
        (IsAligned__1 va (if true then Int.toNatChecked ((n : Int).ediv 2) else (n : Int))) n
      obtain ⟨ad, u, completed, alt, member, events, agrees, fupd, _, hshape⟩ := hrun
      have hal : IsAligned__1 va (if true then Int.toNatChecked ((n : Int).ediv 2) else (n : Int)) =
          isAligned va (n / 2) := by
        simpa only [ite_true] using pairAlign_wp (va := va) width
      have hmemEq : memOf st = memOf s := by unfold memOf; rw [frame.2.1]
      rw [hal, hmemEq] at member
      obtain ⟨kind, level, hfl⟩ := faults alt member
      have hisF : IsFault ad = true := by
        rw [hfl] at agrees
        unfold IsFault; rw [agrees.2.1]; cases kind <;> decide
      obtain ⟨tshape, hacc⟩ := hshape hisF
      have hregsU : u.regs = s.regs := by
        have hr := fupd.1
        unfold leafBase at hr
        split at hr
        · unfold regsAt at hr; simp only [gpr, beq_iff_eq, reduceCtorEq, ite_false] at hr
          exact hr.trans frame.1
        · exact hr.trans frame.1
      have hdata : (ad.fault.access.acctype == .AccessType_IFETCH) = false := by
        rw [hacc, gpr]; rfl
      exact ⟨ad, u, completed, hisF,
        abort_taken_of_ready phase lcfg noTme noNv2 notT16 hregsU tshape hdata⟩
    obtain ⟨final, hrun⟩ := hfault
    have ht' := hrun.symm.trans ht
    cases ht'

end IsaWitness.ModelIface.Step.S3WriteP
