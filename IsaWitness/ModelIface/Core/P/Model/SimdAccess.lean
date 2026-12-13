/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Core.P.Model.SimdAccess.Defs
import IsaWitness.ModelIface.Core.P.Model.SimdAccess.Defs
public import IsaWitness.ModelIface.Core.P.Model.Regime
public import IsaWitness.ModelIface.Core.P.Model.BtiStep
public import IsaWitness.ModelIface.Core.P.Base.Draw

@[expose] public section

-- CORE: Normalizes the EL0 exception-routing queries into tests that preserve each model draw site.
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Regime
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace IsaWitness.Std.SimdAccess

noncomputable section

theorem haveEL2_eq (r : Regs) (h : noAArch32Above r) : haveEL r EL2 = hasEL2 r := by
  simp [haveEL, EL0, EL1, EL2, hasEL2, h.2.1]

theorem haveEL3_eq (r : Regs) (h : noAArch32Above r) : haveEL r EL3 = hasEL3 r := by
  simp [haveEL, EL0, EL1, EL2, EL3, hasEL3, h.2.2]

theorem elUsingSites (el : BitVec 2) (s : State) (h32 : noAArch32Above s.regs) (he : el ≠ EL0) :
    elUsing el s = (false, BtiStep.bumpsState (if hasEL3 s.regs then [490, 487, 488] else
        [487, 488]) s) := by
  have hb : haveAArch32EL (bumpState 488 (bumpState 487 (isSecureBelowEL3 s).2)).regs el = false :=
      by
    rw [bump_regs, bump_regs, isSecureBelowEL3_regs]
    exact haveAArch32EL_false s.regs h32 el he
  simp only [elUsing, elK, hb, Bool.not_false, ↓reduceIte]
  unfold isSecureBelowEL3
  rw [haveEL3_eq _ h32]
  split
  · rfl
  · split <;> rfl

theorem el2EnabledSites (s : State) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    el2Enabled s = (el2At s.regs, BtiStep.bumpsState (el2Sites s.regs) s) := by
  have hl3 : haveEL (bumpState 490 s).regs EL3 = hasEL3 s.regs :=
    haveEL3_eq _ h32
  have hl2 : haveEL (bumpState 490 s).regs EL2 = hasEL2 s.regs :=
    haveEL2_eq _ h32
  have hu := elUsingSites EL3 (bumpState 490 s) h32 el3_ne
  change elUsing EL3 (bumpState 490 s) =
    (false, BtiStep.bumpsState (if hasEL3 s.regs then [490, 487, 488] else [487, 488]) (bumpState
        490 s)) at hu
  cases h2 : hasEL2 s.regs <;> cases h3 : hasEL3 s.regs <;>
    cases hn : nonSecure s.regs <;> cases hs : secureEL2 s.regs <;>
    simp [el2Enabled, el2At, el2Sites, haveEL2_eq _ h32, haveEL3_eq _ h32,
      h2, h3, hn, hs, scrGen, haveAArch64, h64, isSecureEL2Enabled, hl2, hl3,
      hu, nonSecure, secureEL2, secureEL2Allowed, BtiStep.bumpsState, bump_regs] at * <;> simp_all

theorem hostSites_eq (s : State) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    elIsInHost0 s = (hostAt s.regs, BtiStep.bumpsState (hostSites s.regs) s) := by
  have hu := elUsingSites EL2 s h32 el2_ne
  let sites := if hasEL3 s.regs then [490, 487, 488] else [487, 488]
  have hreg := BtiStep.bumpsState_regs sites s
  have he := el2EnabledSites (BtiStep.bumpsState sites s) (by rwa [hreg]) (by rwa [hreg])
  rw [hreg] at he
  by_cases hv : featureAt s.regs .FEAT_VHE = true
  · unfold elIsInHost0
    simp only [hv, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hu, Prod.fst, Prod.snd,
      show (if hasEL3 s.regs then [490, 487, 488] else [487, 488]) = sites from rfl, he]
    cases ht : el2At s.regs <;>
      simp [hostAt, hostBits, hostSites, hv, ht, hreg, sites, BtiStep.bumpsState, List.foldl_append]
  · simp [elIsInHost0, hostAt, hostSites, hv, BtiStep.bumpsState]

theorem askEL2_run (k : Bool → Prog) (s : State) :
    (askEL2 k).run s = (k (el2At s.regs)).run (BtiStep.bumpsState (el2Sites s.regs) s) := by
  cases h2 : hasEL2 s.regs <;> cases h3 : hasEL3 s.regs <;>
    cases hn : nonSecure s.regs <;> cases hs : secureEL2 s.regs <;> cases ha : secureEL2Allowed
        s.regs <;>
    simp [askEL2, testRegs, el2At, el2Sites, h2, h3, hn, hs, ha, BtiStep.run_bumps,
      BtiStep.bumpsState, BtiStep.bumpsState_regs, bump_regs]

theorem askHost_run (k : Bool → Prog) (s : State) :
    (askHost k).run s = (k (hostAt s.regs)).run (BtiStep.bumpsState (hostSites s.regs) s) := by
  have regsFold (sites : List Nat) (state : State) :
      (sites.foldl (fun r site => bumpState site r) state).regs = state.regs :=
    BtiStep.bumpsState_regs sites state
  cases hv : featureAt s.regs .FEAT_VHE <;> cases h3 : hasEL3 s.regs <;>
    cases h2 : el2At s.regs <;> cases hh : hostBits s.regs <;>
    simp [askHost, testRegs, hostAt, hostSites, hv, h3, h2, hh, askEL2_run,
      BtiStep.run_bumps, BtiStep.bumpsState_regs, BtiStep.bumpsState, List.foldl_append, bump_regs,
      regsFold]

theorem isInHost_run (s : State) (h0 : s.regs.PSTATE.EL = EL0) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    IsInHost () s = .ok (hostAt s.regs) (BtiStep.bumpsState (hostSites s.regs) s) := by
  simp [IsInHost, bind, EStateM.bind, PreSail.readReg_apply, h0, elIsInHost0_run,
    hostSites_eq s h32 h64]

theorem ae_fpTrap (el : BitVec 2) : AlwaysErr (AArch64_AdvSIMDFPAccessTrap el) := by
  unfold AArch64_AdvSIMDFPAccessTrap
  ae_auto [ae_take]

theorem fpTrap_run (el : BitVec 2) (p : Prog) (s : State) :
    (fpTrap el).run s = EStateM.bind (AArch64_AdvSIMDFPAccessTrap el) (fun _ => p.run) s := by
  obtain ⟨e, s', he⟩ := (ae_fpTrap el).err s
  simp [fpTrap, Call.run, Exc.run, EStateM.bind, he]

theorem el3TrapUndefined_run (s : State) :
    EL3SDDUndef () s = .ok (el3TrapUndefined s.regs) s := by
  cases h : haltedAt s.regs <;>
    simp [EL3SDDUndef, el3TrapUndefined, EDSCR_read, halted_run, h, bind, EStateM.bind,
      PreSail.readReg_apply, pure_apply]

theorem el3PriorityConstant (s : State) :
    __IMPDEF_boolean "EL3 trap priority when SDD == '1'" s = .ok false s := by
  rfl

theorem el3Priority_run (s : State) :
    EL3SDDUndefPriority () s = .ok false s := by
  unfold EL3SDDUndefPriority
  cases h : haltedAt s.regs
  · simp [h, halted_run, pure_apply, bind, EStateM.bind]
  · simp only [h, halted_run, pure_apply, bind, EStateM.bind, Bool.true_eq, ↓reduceIte,
      EDSCR_read, PreSail.readReg_apply]
    split <;> simp [el3PriorityConstant, pure_apply]

theorem fpTrap_result (el : BitVec 2) (s : State) : (fpTrap el).run s = AArch64_AdvSIMDFPAccessTrap
    el s := by
  obtain ⟨e, s', he⟩ := (ae_fpTrap el).err s
  simp [fpTrap, Call.run, Exc.run, he]

theorem fpTrap_match (el : BitVec 2) (s : State) (k : State → EStateM.Result (Sail.Error exception)
    State Unit) :
    (match AArch64_AdvSIMDFPAccessTrap el s with
      | .ok _ s' => k s'
      | .error e s' => .error e s') = AArch64_AdvSIMDFPAccessTrap el s := by
  obtain ⟨e, s', he⟩ := (ae_fpTrap el).err s
  simp [he]

theorem el2Query_run (s : State) (h32 : noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    EL2Enabled () s = .ok (el2At s.regs) (BtiStep.bumpsState (el2Sites s.regs) s) := by
  rw [el2Enabled_run, el2EnabledSites s h32 h64]

theorem result_ite {α β : Type} (c : Prop) [Decidable c]
    (a b : EStateM.Result (Sail.Error exception) State α)
    (k : α → State → EStateM.Result (Sail.Error exception) State β) :
    (match (if c then a else b) with
      | .ok v s => k v s
      | .error e s => .error e s) =
      if c then
        (match a with | .ok v s => k v s | .error e s => .error e s)
      else
        (match b with | .ok v s => k v s | .error e s => .error e s) := by
  by_cases hc : c <;> simp [hc]

theorem fpenCase {α : Type} (v : BitVec 2) (a b : α) :
    (match v with | 0b01 => a | _ => b) = if v = 1#2 then a else b := by
  rcases bit2_cases v with rfl | rfl | rfl | rfl <;> rfl

theorem checkCptr_run (p : Prog) (s : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    EStateM.bind (AArch64_CheckFPAdvSIMDTrap ()) (fun _ => p.run) s = (checkCptr p).run s := by
  let s2 := BtiStep.bumpsState (el2Sites s.regs) s
  have hr : s2.regs = s.regs := BtiStep.bumpsState_regs _ _
  have h2model : EL2Enabled () s = .ok (el2At s.regs) s2 := el2Query_run s h32 h64
  have hl3 : HaveEL EL3 s2 = .ok (hasEL3 s.regs) s2 := by
    rw [haveEL_run, hr, haveEL3_eq _ h32]
  have hl3b : HaveEL EL3 (bumpState 2416 s2) = .ok (hasEL3 s.regs) (bumpState 2416 s2) := by
    rw [haveEL_run, bump_regs, hr, haveEL3_eq _ h32]
  have hl3s : HaveEL EL3 s = .ok (hasEL3 s.regs) s := by rw [haveEL_run, haveEL3_eq _ h32]
  have hel : s2.regs.PSTATE.EL = EL0 := by rwa [hr]
  simp only [checkCptr, askEL2_run]
  change _ = (afterEL2Query p (el2At s.regs)).run s2
  unfold AArch64_CheckFPAdvSIMDTrap
  simp only [bind, EStateM.bind, PreSail.readReg_apply, pure_apply, h0, BEq.rfl, Bool.true_eq,
    ↓reduceIte, h2model, hl3s, hl3, hl3b, el3Priority_run]
  by_cases ht3 : _get_CPTR_EL3_Type_TFP (s.regs.bank_BitVec_64 .CPTR_EL3) = 1#1 <;>
    cases h3 : hasEL3 s.regs <;> cases h2 : el2At s.regs <;>
    cases vhe : featureAt s.regs .FEAT_VHE <;>
    simp [afterEL2Query, checkEL3, testRegs, h3, h2, vhe, ht3, hr, hel, HaveVirtHostExt,
        feature_run, PreSail.readReg_apply,
      pure_apply, bind, EStateM.bind, sail_ite_apply, h0, h2model, el3Priority_run, occLabel_run,
          PreSail.undefined_bool_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, bump_regs, hl3, hl3b, el2TrapUsesFpen,
          el2TrapFpenDisabled,
      el2TrapTfp, el3TrapEnabled, el3TrapUndefined_run, fpTrap_result, fpTrap_match, Prog.run_raise,
      sailThrow, PreSail.sailThrow, EStateM.throw, result_ite, fpenCase, Sail.BitVec.castWidth_eq,
      Sail.BitVec.extractLsb]
  all_goals
    by_cases he : _get_HCR_EL2_Type_E2H (s.regs.bank_BitVec_64 .HCR_EL2) = 1#1 <;>
    by_cases ht : _get_CPTR_EL2_Type_TFP (s.regs.bank_BitVec_64 .CPTR_EL2) = 1#1 <;>
    simp (config := {failIfUnchanged := false}) [he, ht, ht3, hl3, hl3b, result_ite, fpTrap_match,
      h3, hr, el3TrapUndefined_run, PreSail.readReg_apply, PreSail.sailThrow, EStateM.throw]
  all_goals
    rcases bit2_cases (_get_CPTR_EL2_Type_FPEN (s.regs.bank_BitVec_64 .CPTR_EL2))
        with hf | hf | hf | hf <;>
      simp (config := {failIfUnchanged := false}) [hf, result_ite, fpTrap_match, pure_apply,
          sail_ite_apply,
        bind, EStateM.bind, hl3, hl3b, h3, hr, hel, ht3, bump_regs, get, getThe, MonadStateOf.get,
        EStateM.get, PreSail.readReg_apply, PreSail.sailThrow, EStateM.throw]

  all_goals
    obtain ⟨e2, t2, trap2⟩ := (ae_fpTrap EL2).err s2
    obtain ⟨e2b, t2b, trap2b⟩ := (ae_fpTrap EL2).err (bumpState 2416 s2)
    obtain ⟨e3, t3, trap3⟩ := (ae_fpTrap EL3).err s2
    obtain ⟨e3b, t3b, trap3b⟩ := (ae_fpTrap EL3).err (bumpState 2416 s2)
    by_cases htge : _get_HCR_EL2_Type_TGE (s.regs.bank_BitVec_64 .HCR_EL2) = 1#1 <;>
    by_cases hsd : el3TrapUndefined s.regs = true <;>
    simp (config := {failIfUnchanged := false}) [trap2, trap2b, trap3, trap3b, htge, hsd,
      hr, hel, h0, h3, ht3, hl3, hl3b, el3TrapUndefined_run, PreSail.readReg_apply, bump_regs,
          pure_apply]

theorem checkFpen_run (p : Prog) (s : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    EStateM.bind (AArch64_CheckFPEnabled ()) (fun _ => p.run) s = (checkFpen p).run s := by
  let s2 := BtiStep.bumpsState (hostSites s.regs) s
  have hr : s2.regs = s.regs := BtiStep.bumpsState_regs _ _
  have he : s2.regs.PSTATE.EL = EL0 := by rwa [hr]
  have hc := checkCptr_run p s2 he (by rwa [hr]) (by rwa [hr])
  have hcb := checkCptr_run p (bumpState 2417 s2) he (by rwa [bump_regs, hr]) (by
      rwa [bump_regs, hr])
  have hm : IsInHost () s = .ok (hostAt s.regs) s2 := isInHost_run s h0 h32 h64
  simp only [checkFpen, askHost_run]
  unfold AArch64_CheckFPEnabled
  cases hh : hostAt s.regs <;>
    simp [testRegs, hh, bind, EStateM.bind, pure_apply, PreSail.readReg_apply, h0, he,
      hr, sail_ite_apply, hm, occLabel_run, PreSail.undefined_bool_at, PreSail.chooseAt,
      get, getThe, MonadStateOf.get, EStateM.get, bump_regs, el1FpenDisabled, fpenCase,
      Sail.BitVec.castWidth_eq, Sail.BitVec.extractLsb, result_ite, fpTrap_result, fpTrap_match, hc,
          hcb]
  all_goals
    obtain ⟨e, t, trap⟩ := (ae_fpTrap EL1).err (bumpState 2417 s2)
    have trapExpanded := trap
    dsimp only [s2] at trapExpanded
    rcases bit2_cases (_get_CPACR_EL1_Type_FPEN (s.regs.bank_BitVec_64 .CPACR_EL1))
        with hf | hf | hf | hf <;>
      simp (config := {failIfUnchanged := false}) [hf, trap, trapExpanded, hr, he, h0, pure_apply,
        bind, EStateM.bind, PreSail.readReg_apply, bump_regs, BtiStep.bumpsState_regs]
  all_goals
    simp only [EStateM.bind, s2] at hc hcb
    first | exact hc | exact hcb | rw [hc] | rw [hcb]

theorem askFullA64_run (k : Bool → Prog) (s : State) :
    (askFullA64 k).run s =
      (k (fullA64Plan s.regs).1).run (BtiStep.bumpsState (fullA64Plan s.regs).2 s) := by
  cases hf : featureAt s.regs .FEAT_SME_FA64
  · simp [askFullA64, testRegs, fullA64Plan, hf, BtiStep.bumpsState]
  simp only [askFullA64, testRegs, Prog.run_test, hf, Bool.true_eq, ↓reduceIte, askHost_run]
  have hs (state : State) (rs : List Nat) :
      (List.foldl (fun st site => bumpState site st) state rs).regs = state.regs :=
    BtiStep.bumpsState_regs rs state
  cases hh : hostAt s.regs <;> cases h1 : fullA64El1 s.regs <;>
    cases h2 : el2At s.regs <;> cases h2f : fullA64El2 s.regs <;>
    cases h3 : hasEL3 s.regs <;> cases h3f : fullA64El3 s.regs <;>
    simp [Prog.run_test, hs, hh, h1, h2, h2f, h3, h3f, hf, askEL2_run, fullA64Plan,
      BtiStep.bumpsState_regs, BtiStep.bumpsState, List.foldl_append]

theorem lift_ok {α β : Type} (m : SailM α) (s t : State) (a : α) (h : m s = .ok a t) :
    ((liftM m : SailME β α) : SailM (Except (Sail.Error exception ⊕ β) α)) s = .ok (.ok a) t := by
  show (EStateM.bind m (fun x => EStateM.pure (Except.ok (ε := Sail.Error exception ⊕ β) x))) s = _
  simp [EStateM.bind, EStateM.pure, h]


theorem lift_read {α β : Type} (reg : RegisterRef Regs α) (s : State) :
    ((liftM (readReg reg) : SailME β α) : SailM (Except (Sail.Error exception ⊕ β) α)) s =
      .ok (.ok (reg.get s.regs)) s := by
  exact lift_ok _ _ _ _ (PreSail.readReg_apply _ _)

theorem fullA64Model_run (s : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    IsFullA64Enabled () s =
      .ok (fullA64Plan s.regs).1 (BtiStep.bumpsState (fullA64Plan s.regs).2 s) := by
  let t := BtiStep.bumpsState (hostSites s.regs) s
  let u := BtiStep.bumpsState (el2Sites s.regs) t
  have th : t.regs = s.regs := BtiStep.bumpsState_regs _ _
  have uh : u.regs = s.regs := (BtiStep.bumpsState_regs _ _).trans th
  have hf : HaveSMEFullA64 () s = .ok (featureAt s.regs .FEAT_SME_FA64) s :=
    feature_run .FEAT_SME_FA64 s
  have hh : IsInHost () s = .ok (hostAt s.regs) t := isInHost_run s h0 h32 h64
  have he : EL2Enabled () t = .ok (el2At s.regs) u := by
    rw [el2Query_run t (by rwa [th]) (by rwa [th]), th]
  have h3 : HaveEL EL3 u = .ok (hasEL3 s.regs) u := by rw [haveEL_run, uh, haveEL3_eq _ h32]
  have sites : BtiStep.bumpsState (hostSites s.regs ++ el2Sites s.regs) s = u := by
    simp only [BtiStep.bumpsState, List.foldl_append]
    rfl
  have tx : t.regs.PSTATE.EL = EL0 := by rwa [th]
  simp only [IsFullA64Enabled, SailME.run, PreSail.PreSailME.run, bind, EStateM.bind,
    ExceptT.bind, ExceptT.run, ExceptT.mk, ExceptT.bindCont, lift_ok (β := Bool) _ _ _ _ hf,
    lift_ok (β := Bool) _ _ _ _ hh, lift_ok (β := Bool) _ _ _ _ he, lift_ok (β := Bool) _ _ _ _ h3,
    lift_read (β := Bool), pure, ExceptT.pure, EStateM.pure, h0, tx, th, uh]
  cases hva : featureAt s.regs .FEAT_SME_FA64 <;> cases host : hostAt s.regs <;>
    cases c1 : fullA64El1 s.regs <;> cases h2 : el2At s.regs <;> cases c2 : fullA64El2 s.regs <;>
    cases hl3 : hasEL3 s.regs <;> cases c3 : fullA64El3 s.regs <;>
    simp [fullA64El1] at c1 <;> simp [fullA64El2] at c2 <;> simp [fullA64El3] at c3 <;>
    simp [fullA64Plan, hva, host, h2, hl3, fullA64El1, fullA64El2, fullA64El3, c1, c2, c3,
      h0, tx, th, uh, EStateM.pure, EStateM.bind, ExceptT.bindCont, pure, pure_apply,
      lift_ok (β := Bool) _ _ _ _ hh, lift_ok (β := Bool) _ _ _ _ he, lift_ok (β := Bool) _ _ _ _
          h3,
      lift_read (β := Bool), SailME.throw, PreSail.PreSailME.throw, List.foldl_append,
          BtiStep.bumpsState,
      sites] <;> (try rfl)
  all_goals
    simp [sail_ite_apply, EStateM.pure, EStateM.bind, ExceptT.bindCont, pure, tx, th, uh, h0,
      h2, hl3, c1, c2, c3,
      lift_ok (β := Bool) _ _ _ _ hh, lift_ok (β := Bool) _ _ _ _ he, lift_ok (β := Bool) _ _ _ _
          h3,
      lift_read (β := Bool)] <;> (try rfl)

theorem undefExceptionRecord_run (label : ChoiceLabel) :
    (Undef.model .«ExceptionRecord»).run label = undefined_ExceptionRecord label () := by
  rfl

theorem undefPASpace_run (label : ChoiceLabel) :
    (Undef.model .«PASpace»).run label = undefined_PASpace label () := by
  rfl

theorem undefBits_run (n : Nat) (label : ChoiceLabel) :
    (Undef.bits n).run label = undefined_bitvector_at label n := by
  rfl

theorem streamingTrap_entry_model (s : State) (el : BitVec 2) :
    (enterStreamingTrap el).run s =
      AArch64_TakeException el (syndrome s).1 s.regs._PC 0 (syndrome s).2 := by
  -- All three draws succeed without changing state.
  unfold enterStreamingTrap syndrome
  simp only [Prog.run_choose, undefExceptionRecord_run, undefPASpace_run, undefBits_run]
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
  simp only [undefExceptionRecord_run, undefPASpace_run, undefBits_run] at hrec hsp hpa
  simp only [hrec, hsp, hpa, Prog.run_call, Call.run, Exc.run, s1, s2, s3, bump_regs]
  obtain ⟨e, t, ht⟩ := (ae_take el (smTrapRecord rec sp pa) s.regs._PC 0).err s3
  simp [ht, s1, s2, s3]

theorem syndrome_regs (s : State) : (syndrome s).2.regs = s.regs := by
  rfl

theorem exceptionSyndrome_run (kind : Exception) (s : State) :
    ExceptionSyndrome kind s =
      .ok { (syndrome s).1 with exceptype := kind, syndrome := 0#25 } (syndrome s).2 := by
  let s1 := bumpState 721 s
  let s2 := bumpState 137 s1
  let s3 := bumpState 6 s2
  have h1 := undef_pure (.model .«ExceptionRecord») (by intro l state; exact ⟨_, rfl⟩) (nextLabel
      721 s) s1
  have h2 := undef_pure (.model .«PASpace») (by intro l state; exact ⟨_, rfl⟩) (nextLabel 137 s1) s2
  have h3 := undef_pure (.bits 56) (by trivial) (nextLabel 6 s2) s3
  obtain ⟨rec, hrec⟩ := h1
  obtain ⟨sp, hsp⟩ := h2
  obtain ⟨pa, hpa⟩ := h3
  simp only [undefExceptionRecord_run, undefPASpace_run, undefBits_run, s1, s2, s3] at hrec hsp hpa
  simp only [ExceptionSyndrome, syndrome, __UNKNOWN_PASpace, __UNKNOWN_bits, bind, EStateM.bind,
    occLabel_run, Functor.map, EStateM.map, show Sail.Int.toNatChecked (Int.ofNat 56) = 56 from rfl,
    hrec, hsp, hpa, pure_apply, smTrapRecord, Sail.BitVec.castWidth_eq]
  erw [hpa]
  rfl

theorem streamingSyndrome_run (s : State) :
    ExceptionSyndrome .Exception_SMEAccessTrap s =
      .ok { (syndrome s).1 with syndrome := 0#25 } (syndrome s).2 := by
  rw [exceptionSyndrome_run]
  have kind : (syndrome s).1.exceptype = .Exception_SMEAccessTrap := by rfl
  rw [← kind]

theorem streamingSyndrome_set (r : ExceptionRecord) (h : r.syndrome = 1#25) :
    { { r with syndrome := 0#25 } with
      syndrome := Sail.BitVec.updateSubrange (0#25) 2 0 (1#3) } = r := by
  cases r
  simp_all
  decide

theorem streamingSyndrome_bits (s : State) : (syndrome s).1.syndrome = 1#25 := by
  let s1 := bumpState 721 s
  let s2 := bumpState 137 s1
  let s3 := bumpState 6 s2
  obtain ⟨_, hrec⟩ := undef_pure (.model .«ExceptionRecord») (by intro l state; exact ⟨_, rfl⟩)
      (nextLabel 721 s) s1
  obtain ⟨_, hsp⟩ := undef_pure (.model .«PASpace») (by intro l state; exact ⟨_, rfl⟩) (nextLabel
      137 s1) s2
  obtain ⟨_, hpa⟩ := undef_pure (.bits 56) (by trivial) (nextLabel 6 s2) s3
  simp only [undefExceptionRecord_run, undefPASpace_run, undefBits_run, s1, s2, s3] at hrec hsp hpa
  simp only [syndrome, hrec, hsp, hpa, smTrapRecord]

theorem streamingTrap_run (s : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    SMEAccessTrap .SMEExceptionType_Streaming EL0 s = streamingTrap.run s := by
  have hh := el2Query_run s h32 h64
  simp only [streamingTrap, askEL2_run]
  unfold SMEAccessTrap
  cases h2 : el2At s.regs <;>
    simp [h2, h0, EL0, EL1, EL2, ArmFull.assert, PreSail.assert, testRegs,
      hcrTge, streamingTrap_entry_model, streamingSyndrome_run, streamingSyndrome_set,
      streamingSyndrome_bits, thisInstrAddr_run, syndrome_regs, hh, BtiStep.bumpsState_regs,
      PreSail.readReg_apply, bind, EStateM.bind, pure_apply, sail_ite_apply]
  all_goals
    by_cases htge : _get_HCR_EL2_Type_TGE (s.regs.bank_BitVec_64 .HCR_EL2) = 1#1 <;>
    simp [htge, show Sail.BitVec.updateSubrange (0#25) 2 0 (1#3) = 1#25 from by decide] <;>
    generalize he : (syndrome (BtiStep.bumpsState (el2Sites s.regs) s)).1 = rec <;>
    have hs := streamingSyndrome_bits (BtiStep.bumpsState (el2Sites s.regs) s) <;>
    rw [he] at hs <;> cases rec <;> simp_all

theorem done_preserves : PreservesRegs .done := by
  intro _ _ h
  cases h
  rfl

theorem testRegs_preserves (c : Regs → Bool) {p q : Prog}
    (hp : PreservesRegs p) (hq : PreservesRegs q) : PreservesRegs (testRegs c p q) := by
  intro s t h
  simp only [testRegs, Prog.run_test] at h
  split at h
  · exact hp _ _ h
  · exact hq _ _ h

theorem fpTrap_preserves (el : BitVec 2) : PreservesRegs (fpTrap el) := by
  intro s t h
  rw [fpTrap_result] at h
  obtain ⟨_, _, he⟩ := (ae_fpTrap el).err s
  rw [he] at h
  cases h

theorem raise_preserves (f : State → exception) : PreservesRegs (.raise f) := by
  intro _ _ h
  cases h

theorem bump_preserves {k : Prog} (site : Nat) (h : PreservesRegs k) : PreservesRegs (.bump site k)
    :=
  fun s t hrun => h (bumpState site s) t (by simpa only [Prog.run_bump] using hrun)

theorem askEL2_preserves {k : Bool → Prog} (h : ∀ b, PreservesRegs (k b)) : PreservesRegs (askEL2 k)
    := by
  intro s t hrun
  rw [askEL2_run] at hrun
  exact (h _ _ _ hrun).trans (BtiStep.bumpsState_regs _ _)

theorem askHost_preserves {k : Bool → Prog} (h : ∀ b, PreservesRegs (k b)) : PreservesRegs (askHost
    k) := by
  intro s t hrun
  rw [askHost_run] at hrun
  exact (h _ _ _ hrun).trans (BtiStep.bumpsState_regs _ _)

theorem checkFpen_preserves {k : Prog} (h : PreservesRegs k) : PreservesRegs (checkFpen k) := by
  have h3 : PreservesRegs (checkEL3 k) := testRegs_preserves _
    (testRegs_preserves _ (raise_preserves _) (fpTrap_preserves _)) h
  have hc : PreservesRegs (checkCptr k) := askEL2_preserves <| by
    intro enabled
    cases enabled
    · exact h3
    · exact testRegs_preserves _ (bump_preserves _ (testRegs_preserves _ (fpTrap_preserves _) h3))
        (testRegs_preserves _ (fpTrap_preserves _) h3)
  apply askHost_preserves
  intro host
  cases host
  · exact bump_preserves _ (testRegs_preserves _ (fpTrap_preserves _) hc)
  · exact hc

theorem checkFPEnabled_regs (s t : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (h : AArch64_CheckFPEnabled () s = .ok () t) : t.regs = s.regs := by
  have hh := checkFpen_run .done s h0 h32 h64
  rw [show EStateM.bind (AArch64_CheckFPEnabled ()) (fun _ => Prog.done.run) s = .ok () t by
    simp [EStateM.bind, h, Prog.run_done]] at hh
  exact checkFpen_preserves done_preserves _ _ hh.symm

theorem ae_streamingTrap (el : BitVec 2) :
    AlwaysErr (SMEAccessTrap .SMEExceptionType_Streaming el) := by
  unfold SMEAccessTrap
  ae_auto [ae_take]

theorem streamingFlag_off (t : State) (off : streaming t.regs = false) :
    modelStreamingCondition t = .ok false t := by
  cases hf : featureAt t.regs .FEAT_SME
  · simp [modelStreamingCondition, HaveSME, feature_run, hf, bind, EStateM.bind, pure_apply]
  have hm : t.regs.PSTATE.SM ≠ 1#1 := by
    simpa [streaming, hf] using off
  simp [modelStreamingCondition, HaveSME, feature_run, hf, hm, bind, EStateM.bind,
    pure_apply, PreSail.readReg_apply, sail_ite_apply]

theorem streamingGate_off (t : State) (off : streaming t.regs = false) :
    modelStreamingGate t = .ok () t := by
  unfold modelStreamingGate
  rw [bind_ok (streamingFlag_off t off)]
  rfl

theorem streamingFlag_on (t : State) (on : streaming t.regs = true)
    (hl : t.regs.PSTATE.EL = EL0) (hm : noAArch32Above t.regs)
    (ha : featureAt t.regs .FEAT_AA64EL0 = true) :
    modelStreamingCondition t =
      .ok (!(fullA64Plan t.regs).1) (BtiStep.bumpsState (fullA64Plan t.regs).2 t) := by
  obtain ⟨hf, hs⟩ : featureAt t.regs .FEAT_SME = true ∧ t.regs.PSTATE.SM = 1#1 := by
    simpa [streaming] using on
  have eq := fullA64Model_run t hl hm ha
  simp [modelStreamingCondition, HaveSME, feature_run, hf, hs, bind, EStateM.bind,
    pure_apply, PreSail.readReg_apply, eq]

theorem streamingGate_on (t : State) (on : streaming t.regs = true)
    (hl : t.regs.PSTATE.EL = EL0) (hm : noAArch32Above t.regs)
    (ha : featureAt t.regs .FEAT_AA64EL0 = true) :
    modelStreamingGate t =
      (let result := fullA64Plan t.regs
       let u := BtiStep.bumpsState result.2 t
       if result.1 then .ok () u else SMEAccessTrap .SMEExceptionType_Streaming EL0 u) := by
  unfold modelStreamingGate
  rw [bind_okS (streamingFlag_on t on hl hm ha)]
  cases hf : (fullA64Plan t.regs).1
  · simp only [hf, Bool.not_false, ↓reduceIte]
    rw [bind_ok (PreSail.readReg_apply _ _)]
    rw [Register.PSTATE_get, BtiStep.bumpsState_regs, hl]
    simp only [Bool.false_eq_true, ↓reduceIte]
  · simp only [hf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem streamingGate_run (p : Prog) (t : State) (hl : t.regs.PSTATE.EL = EL0)
    (hm : noAArch32Above t.regs) (ha : featureAt t.regs .FEAT_AA64EL0 = true) :
    EStateM.bind modelStreamingGate (fun _ => p.run) t = (checkStreaming p).run t := by
  cases ht : streaming t.regs
  · simp only [checkStreaming, testRegs, Prog.run_test, ht, Bool.false_eq_true, ↓reduceIte,
      EStateM.bind, streamingGate_off t ht]
  simp only [EStateM.bind, streamingGate_on t ht hl hm ha]
  simp only [checkStreaming, testRegs, Prog.run_test, ht, ↓reduceIte, askFullA64_run]
  let u := BtiStep.bumpsState (fullA64Plan t.regs).2 t
  have hr : u.regs = t.regs := BtiStep.bumpsState_regs _ _
  have htrap := streamingTrap_run u (by rwa [hr]) (by rwa [hr]) (by rwa [hr])
  cases h : (fullA64Plan t.regs).1
  · obtain ⟨e, s', he⟩ := (ae_streamingTrap EL0).err u
    have hp := htrap.symm.trans he
    simp only [u] at hp he
    simp only [h, Bool.false_eq_true, ↓reduceIte, EStateM.bind, he, hp]
  · simp only [h, ↓reduceIte, EStateM.bind]

theorem checkAdvSimd_run (p : Prog) (s : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    EStateM.bind (AArch64_CheckFPAdvSIMDEnabled ()) (fun _ => p.run) s = (checkAdvSimd p).run s :=
        by
  unfold checkAdvSimd
  rw [← checkFpen_run (checkStreaming p) s h0 h32 h64]
  change EStateM.bind (EStateM.bind (AArch64_CheckFPEnabled ()) (fun _ => modelStreamingGate))
    (fun _ => p.run) s = _
  rcases hb : AArch64_CheckFPEnabled () s with ⟨v, t⟩ | ⟨e, t⟩
  · have hr := checkFPEnabled_regs s t h0 h32 h64 hb
    simp only [EStateM.bind, hb]
    have gate := streamingGate_run p t (by rwa [hr]) (by rwa [hr]) (by rwa [hr])
    exact gate
  · simp only [EStateM.bind, hb]

theorem checkAdvSimd_preserves {p : Prog} (hp : PreservesRegs p) : PreservesRegs (checkAdvSimd p) :=
    by
  have hEntry (el : BitVec 2) : PreservesRegs (enterStreamingTrap el) := by
    intro s t h
    rw [streamingTrap_entry_model] at h
    obtain ⟨_, _, he⟩ := (ae_take el (syndrome s).1 s.regs._PC 0).err (syndrome s).2
    rw [he] at h
    cases h
  have ht : PreservesRegs streamingTrap := by
    unfold streamingTrap
    apply askEL2_preserves
    intro b
    cases b
    · exact hEntry EL1
    · exact testRegs_preserves _ (hEntry EL2) (hEntry EL1)
  have ha : PreservesRegs (askFullA64 fun full => if full then p else streamingTrap) := by
    intro s t h
    rw [askFullA64_run] at h
    cases he : (fullA64Plan s.regs).1
    · exact (ht _ _ (by simpa only [he, Bool.false_eq_true, ↓reduceIte] using h)).trans
        (BtiStep.bumpsState_regs _ _)
    · exact (hp _ _ (by simpa only [he, ↓reduceIte] using h)).trans (BtiStep.bumpsState_regs _ _)
  exact checkFpen_preserves (testRegs_preserves _ ha hp)

theorem checkAdvSimd_regs (s t : State) (h0 : s.regs.PSTATE.EL = EL0)
    (h32 : noAArch32Above s.regs) (h64 : featureAt s.regs .FEAT_AA64EL0 = true)
    (h : AArch64_CheckFPAdvSIMDEnabled () s = .ok () t) : t.regs = s.regs := by
  have he := checkAdvSimd_run .done s h0 h32 h64
  have hrun : (checkAdvSimd .done).run s = .ok () t := by
    rw [← he]
    simp [EStateM.bind, h]
  exact checkAdvSimd_preserves done_preserves _ _ hrun

theorem testRegs_reads {ls : List Loc} {c : Regs → Bool} {y n : Prog} (hc : ReadsRegs ls c)
    (hy : y.Reads ls) (hn : n.Reads ls) : (testRegs c y n).Reads ls :=
  .test (fun s s' h => hc s.regs s'.regs h) hy hn

theorem agree_features {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (hm : Loc.field
    .FeatureImpl ∈ ls) :
    r.FeatureImpl = r'.FeatureImpl := by
  have hp := congrArg (fun rs : Regs => rs.FeatureImpl) (h _ hm)
  exact hp

theorem agree_pstateField {ls : List Loc} {r r' : Regs} (h : Agree ls r r') (f : PField)
    (hm : Loc.pstate f ∈ ls) : f.get r.PSTATE = f.get r'.PSTATE := by
  have hread := congrArg (fun rs : Regs => f.get rs.PSTATE) (h _ hm)
  cases f <;> exact hread

open Lean Elab Tactic in
elab "simd_reads " mem:term : tactic => do
  evalTactic (← `(tactic|
    (intro r r' h
     have feat := agree_features h ($mem _ (by decide : Loc.field .FeatureImpl ∈ accessReads))
     have reg64 (reg : Bank_BitVec_64) (hm : Loc.bBitVec_64 reg ∈ accessReads) :=
       agree_b64 h reg ($mem _ hm)
     have reg32 (reg : Bank_BitVec_32) (hm : Loc.bBitVec_32 reg ∈ accessReads) :=
       agree_b32 h reg ($mem _ hm)
     have sm := agree_pstateField h .SM ($mem _ (by decide : Loc.pstate .SM ∈ accessReads))
     change r.PSTATE.SM = r'.PSTATE.SM at sm
     simp only [hasEL2, hasEL3, nonSecure, secureEL2, secureEL2Allowed, hostBits, el2At, hostAt,
         el3TrapEnabled,
       el3TrapUndefined, haltedAt, el2TrapFpenDisabled, el2TrapUsesFpen, el2TrapTfp,
           el1FpenDisabled,
       fullA64El1, fullA64El2, fullA64El3, streaming, hcrTge, featureAt_congr feat,
       Register.SCR_EL3, Register.HCR_EL2, Register.CPACR_EL1, Register.CPTR_EL2, Register.CPTR_EL3,
       Register.SMCR_EL1, Register.SMCR_EL2, Register.SMCR_EL3, Register._EDSCR,
           Register.MDCCSR_EL0,
       Regs.ref_BitVec_64, Regs.ref_BitVec_32,
       show r.bank_BitVec_64 .SCR_EL3 = r'.bank_BitVec_64 .SCR_EL3 from reg64 .SCR_EL3 (by decide),
       show r.bank_BitVec_64 .HCR_EL2 = r'.bank_BitVec_64 .HCR_EL2 from reg64 .HCR_EL2 (by decide),
       show r.bank_BitVec_64 .CPACR_EL1 = r'.bank_BitVec_64 .CPACR_EL1 from reg64 .CPACR_EL1 (by
           decide),
       show r.bank_BitVec_64 .CPTR_EL2 = r'.bank_BitVec_64 .CPTR_EL2 from reg64 .CPTR_EL2 (by
           decide),
       show r.bank_BitVec_64 .CPTR_EL3 = r'.bank_BitVec_64 .CPTR_EL3 from reg64 .CPTR_EL3 (by
           decide),
       show r.bank_BitVec_64 .SMCR_EL1 = r'.bank_BitVec_64 .SMCR_EL1 from reg64 .SMCR_EL1 (by
           decide),
       show r.bank_BitVec_64 .SMCR_EL2 = r'.bank_BitVec_64 .SMCR_EL2 from reg64 .SMCR_EL2 (by
           decide),
       show r.bank_BitVec_64 .SMCR_EL3 = r'.bank_BitVec_64 .SMCR_EL3 from reg64 .SMCR_EL3 (by
           decide),
       show r.bank_BitVec_64 .MDCCSR_EL0 = r'.bank_BitVec_64 .MDCCSR_EL0 from reg64 .MDCCSR_EL0 (by
           decide),
       show r.bank_BitVec_32 ._EDSCR = r'.bank_BitVec_32 ._EDSCR from reg32 ._EDSCR (by decide), sm]
    )))

variable {ls : List Loc}

theorem askEL2_reads (mem : ∀ l ∈ accessReads, l ∈ ls) {k : Bool → Prog}
    (hk : ∀ b, (k b).Reads ls) : (askEL2 k).Reads ls := by
  unfold askEL2
  repeat' first
  | exact hk _
  | apply testRegs_reads
  | apply Prog.Reads.bump
  | exact BtiStep.bumps_reads _ _ (testRegs_reads (by simd_reads mem) (hk true) (hk false))
  | simd_reads mem

theorem askHost_reads (mem : ∀ l ∈ accessReads, l ∈ ls) {k : Bool → Prog}
    (hk : ∀ b, (k b).Reads ls) : (askHost k).Reads ls := by
  have he : (askEL2 fun enabled =>
      if enabled then testRegs hostBits (k true) (k false) else k false).Reads ls := by
    apply askEL2_reads mem
    intro enabled
    cases enabled
    · exact hk false
    · exact testRegs_reads (by simd_reads mem) (hk true) (hk false)
  unfold askHost
  exact testRegs_reads (by simd_reads mem)
    (testRegs_reads (by simd_reads mem) (.bump (BtiStep.bumps_reads _ _ he)) (BtiStep.bumps_reads _
        _ he)) (hk false)

theorem fpTrap_reads (el : BitVec 2) : (fpTrap el).Reads ls :=
  .call (by intros; rfl) (fun _ => .done)

theorem checkFpen_reads (mem : ∀ l ∈ accessReads, l ∈ ls) {p : Prog}
    (hp : p.Reads ls) : (checkFpen p).Reads ls := by
  have he3 : (checkEL3 p).Reads ls := by
    exact testRegs_reads (by simd_reads mem)
      (testRegs_reads (by simd_reads mem) (.raise (by intros; rfl)) (fpTrap_reads EL3)) hp
  have hc : (checkCptr p).Reads ls := by
    unfold checkCptr
    apply askEL2_reads mem
    intro b
    cases b
    · exact he3
    · exact testRegs_reads (by simd_reads mem)
        (.bump (testRegs_reads (by simd_reads mem) (fpTrap_reads EL2) he3))
        (testRegs_reads (by simd_reads mem) (fpTrap_reads EL2) he3)
  unfold checkFpen
  apply askHost_reads mem
  intro b
  cases b
  · exact .bump (testRegs_reads (by simd_reads mem) (fpTrap_reads EL1) hc)
  · exact hc

theorem askFullA64_reads (mem : ∀ l ∈ accessReads, l ∈ ls) {k : Bool → Prog}
    (hk : ∀ b, (k b).Reads ls) : (askFullA64 k).Reads ls := by
  have h3 : (testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)).Reads ls :=
    testRegs_reads (by simd_reads mem) (hk true) (hk false)
  have h2 : (askEL2 fun enabled =>
      if enabled then testRegs fullA64El2 (testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k
                        false)) (k false)
      else testRegs (fun r => !hasEL3 r || fullA64El3 r) (k true) (k false)).Reads ls := by
    apply askEL2_reads mem
    intro b
    cases b
    · exact h3
    · exact testRegs_reads (by simd_reads mem) h3 (hk false)
  unfold askFullA64
  apply testRegs_reads (by simd_reads mem) _ (hk false)
  apply askHost_reads mem
  intro b
  cases b
  · exact testRegs_reads (by simd_reads mem) h2 (hk false)
  · exact h2

theorem enterStreamingTrap_reads (mem : ∀ l ∈ accessReads, l ∈ ls) (el : BitVec 2) :
    (enterStreamingTrap el).Reads ls := by
  refine .choose (fun _ => .choose (fun _ => .choose (fun _ => .call ?_ (fun _ => .done))))
  intro s s' h
  rw [agree_PC h (mem _ (by decide : Loc.field ._PC ∈ accessReads))]

theorem checkAdvSimd_reads (mem : ∀ l ∈ accessReads, l ∈ ls) {p : Prog}
    (hp : p.Reads ls) : (checkAdvSimd p).Reads ls := by
  have ht : streamingTrap.Reads ls := by
    unfold streamingTrap
    apply askEL2_reads mem
    intro b
    cases b
    · exact enterStreamingTrap_reads mem EL1
    · exact testRegs_reads (by simd_reads mem) (enterStreamingTrap_reads mem EL2)
        (enterStreamingTrap_reads mem EL1)
  unfold checkAdvSimd checkStreaming
  apply checkFpen_reads mem
  apply testRegs_reads (by simd_reads mem) _ hp
  apply askFullA64_reads mem
  intro full
  cases full
  · exact ht
  · exact hp





end
end IsaWitness.Std.SimdAccess
