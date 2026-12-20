/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Cone.C015c
public import IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.SysRegRead
public noncomputable section
/-!
# `AArch64_DC` (non-PoE), `GCS` sysops, Branch-GCS, and `__DecodeA64_BranchExcSys`
-/

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std.Kit.Closure (M St)
open IsaWitness.Std.MemModel.Bridge
open IsaWitness.Std.MemModel.Bridge.WalkDisj
open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

set_option Elab.async false
set_option maxRecDepth 100000

namespace IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins

/-! ## `AArch64_DC` (non-PoE) -/

def isNotPoE : CacheOpScope → Bool
  | .CacheOpScope_PoE => false
  | _ => true

private theorem beq_ite_PoE (c : Prop) [Decidable c] (a b : CacheOpScope) :
    (BEq.beq (if c then a else b) CacheOpScope.CacheOpScope_PoE) =
      if c then (BEq.beq a CacheOpScope.CacheOpScope_PoE)
           else (BEq.beq b CacheOpScope.CacheOpScope_PoE) := by
  by_cases h : c <;> simp [h]

set_option maxHeartbeats 2000000 in
theorem Gen.ArmFull.Functions.AArch64_DC
    (regval : BitVec 64) (cachetype : CacheType) (cacheop : CacheOp) (opscope_in : CacheOpScope)
    (hpoe : isNotPoE opscope_in = true) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.AArch64_DC regval cachetype cacheop opscope_in) := by
  cases opscope_in with
  | CacheOpScope_PoE => simp [isNotPoE] at hpoe
  | _ =>
    unfold _root_.ArmFull.Functions.AArch64_DC
    dsimp only
    try simp (config := { zeta := true }) only [beq_ite_PoE,
      show (BEq.beq CacheOpScope.CacheOpScope_PoC CacheOpScope.CacheOpScope_PoE) = false from rfl,
      show (BEq.beq CacheOpScope.CacheOpScope_PoP CacheOpScope.CacheOpScope_PoE) = false from rfl,
      show (BEq.beq CacheOpScope.CacheOpScope_PoDP CacheOpScope.CacheOpScope_PoE) = false from rfl,
      show (BEq.beq CacheOpScope.CacheOpScope_PoU CacheOpScope.CacheOpScope_PoE) = false from rfl,
      show (BEq.beq CacheOpScope.CacheOpScope_PoPA CacheOpScope.CacheOpScope_PoE) = false from rfl,
      show (BEq.beq CacheOpScope.CacheOpScope_SetWay CacheOpScope.CacheOpScope_PoE) = false from rfl,
      show (BEq.beq CacheOpScope.CacheOpScope_ALLU CacheOpScope.CacheOpScope_PoE) = false from rfl,
      show (BEq.beq CacheOpScope.CacheOpScope_ALLUIS CacheOpScope.CacheOpScope_PoE) = false from rfl,
      ite_self, ite_false, Bool.false_eq_true]
    o_prove

/-! ## `GCSEnabled EL0 = false` via D2792 `OriginControls.gcsEl0Off` -/

private theorem origS_haveAA64EL3_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k true)) :
    OrigS OEL0S OEL0S B ((IsFeatureImplemented .FEAT_AA64EL3 : M Bool) >>= k) := by
  refine ⟨⟨mr_bind _ k (by mr_direct) hmr, fun s m u hu hside => ?_⟩, fun s m u hu hside e t herr hsee => ?_⟩
  · have hfeq : (GetElem?.getElem! (Register.FeatureImpl.get u.regs)
        (Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL3))) = true := by
      have h1 := hu.2.1.gcsEl0Off.1
      unfold featureAt at h1
      change u.regs.FeatureImpl[Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL3)]! = true
      rw [← hu.2.2.2.1.feat]; exact h1
    have he : ((IsFeatureImplemented .FEAT_AA64EL3 : M Bool) >>= k) u = k true u := by
      unfold IsFeatureImplemented
      change k (GetElem?.getElem! (Register.FeatureImpl.get u.regs)
        (Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL3))) u = k true u
      rw [hfeq]
    rw [he] at hside ⊢
    exact hk.1.2 s m u hu hside
  · have hfeq : (GetElem?.getElem! (Register.FeatureImpl.get u.regs)
        (Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL3))) = true := by
      have h1 := hu.2.1.gcsEl0Off.1
      unfold featureAt at h1
      change u.regs.FeatureImpl[Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL3)]! = true
      rw [← hu.2.2.2.1.feat]; exact h1
    have he : ((IsFeatureImplemented .FEAT_AA64EL3 : M Bool) >>= k) u = k true u := by
      unfold IsFeatureImplemented
      change k (GetElem?.getElem! (Register.FeatureImpl.get u.regs)
        (Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL3))) u = k true u
      rw [hfeq]
    rw [he] at hside herr ⊢
    exact hk.2 s m u hu hside e t herr hsee

private theorem origS_readSCR_EL3_gcsEn_bind {B : OPred} {β : Type} (k : BitVec 64 → M β)
    (hmr : ∀ w, MemReify (k w))
    (hk : ∀ w, _get_SCR_EL3_Type_GCSEn w = 0#1 → OrigS OEL0S OEL0S B (k w)) :
    OrigS OEL0S OEL0S B ((readReg ArmFull.Register.SCR_EL3 : M (BitVec 64)) >>= k) := by
  refine ⟨⟨mr_bind _ k (mr_readReg _) hmr, fun s m u hu hside => ?_⟩, fun s m u hu hside e t herr hsee => ?_⟩
  · have hscr : Register.SCR_EL3.get u.regs = Register.SCR_EL3.get s.regs :=
      (hu.2.2.2.1.b64 .SCR_EL3 rfl).symm
    have hg : _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get u.regs) = 0#1 := by
      rw [hscr]; exact hu.2.1.gcsEl0Off.2
    exact (hk _ hg).1.2 s m u hu hside
  · have hscr : Register.SCR_EL3.get u.regs = Register.SCR_EL3.get s.regs :=
      (hu.2.2.2.1.b64 .SCR_EL3 rfl).symm
    have hg : _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get u.regs) = 0#1 := by
      rw [hscr]; exact hu.2.1.gcsEl0Off.2
    exact (hk _ hg).2 s m u hu hside e t herr hsee

private theorem usingAArch32_regs {u u1 : State} {b : Bool}
    (h : UsingAArch32 () u = .ok b u1) : u1 = u := by
  have h32 : ∀ v b' v', HaveAArch32 () v = .ok b' v' → v' = v := by
    intro v b' v' hv; unfold HaveAArch32 IsFeatureImplemented at hv
    simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, readReg, PreSail.readReg,
      get, MonadState.get, getThe, MonadStateOf.get, EStateM.get] at hv
    cases hv; rfl
  have h64 : ∀ v b' v', HaveAArch64 () v = .ok b' v' → v' = v := by
    intro v b' v' hv; unfold HaveAArch64 IsFeatureImplemented at hv
    simp only [Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, readReg, PreSail.readReg,
      get, MonadState.get, getThe, MonadStateOf.get, EStateM.get] at hv
    split at hv
    · cases hv; rfl
    · simp only [EStateM.bind, EStateM.pure, EStateM.get] at hv
      split at hv
      · cases hv; rfl
      · simp only [EStateM.bind, EStateM.pure, EStateM.get] at hv
        split at hv
        · cases hv; rfl
        · simp only [EStateM.bind, EStateM.pure, EStateM.get] at hv
          cases hv; rfl
  have hass : ∀ c msg v r v', ArmFull.assert c msg v = .ok r v' → v' = v := by
    intro c msg v r v' hv; unfold ArmFull.assert PreSail.assert at hv
    cases c
    · simp only [Bool.false_eq_true, ite_false, throw, MonadExcept.throw, MonadExceptOf.throw,
        throwThe, EStateM.throw] at hv; cases hv
    · simp only [ite_true, Pure.pure, EStateM.pure] at hv; cases hv; rfl
  unfold UsingAArch32 at h
  simp only [bind_assoc, pure_bind] at h
  have hr : (readReg Register.PSTATE : M ProcState) u = .ok (Register.PSTATE.get u.regs) u := rfl
  rw [bind_ok hr] at h
  cases h1 : HaveAArch32 () u with
  | error e s' => rw [bind_err h1] at h; cases h
  | ok b1 s1 =>
    rw [bind_ok h1] at h; have hs1 := h32 _ _ _ h1; rw [hs1] at h
    have hfin : (HaveAArch64 () >>= fun w2 =>
        (if (!w2) = true then ArmFull.assert ((Register.PSTATE.get u.regs).nRW == 1#1) "sail-inputs/03-v8_base.sail:4033.32-4033.33" else pure ()) >>= fun _ =>
        pure ((Register.PSTATE.get u.regs).nRW == 1#1)) u = .ok b u1 → u1 = u := by
      intro hv
      cases h2 : HaveAArch64 () u with
      | error e s' => rw [bind_err h2] at hv; cases hv
      | ok b2 s2 =>
        rw [bind_ok h2] at hv; have hs2 := h64 _ _ _ h2; rw [hs2] at hv
        cases b2
        · simp only [Bool.not_false, ite_true] at hv
          cases h3 : ArmFull.assert ((Register.PSTATE.get u.regs).nRW == 1#1) _ u with
          | error e s' => rw [bind_err h3] at hv; cases hv
          | ok _ s3 =>
            rw [bind_ok h3] at hv; have hs3 := hass _ _ _ _ _ h3; rw [hs3] at hv
            cases hv; rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind] at hv
          cases hv; rfl
    cases b1
    · simp only [Bool.not_false, ite_true, bind_assoc] at h
      cases h2 : ArmFull.assert (!((Register.PSTATE.get u.regs).nRW == 1#1)) _ u with
      | error e s' => rw [bind_err h2] at h; cases h
      | ok _ s2 =>
        rw [bind_ok h2] at h; have hs2 := hass _ _ _ _ _ h2; rw [hs2] at h
        cases h3 : HaveAArch64 () u with
        | error e s' => rw [bind_err h3] at h; cases h
        | ok b2 s3 =>
          rw [bind_ok h3] at h; have hs3 := h64 _ _ _ h3; rw [hs3] at h
          cases b2
          · simp only [Bool.not_false, ite_true, bind_assoc] at h
            cases h4 : ArmFull.assert ((Register.PSTATE.get u.regs).nRW == 1#1) _ u with
            | error e s' => rw [bind_err h4] at h; cases h
            | ok _ s4 =>
              rw [bind_ok h4] at h; have hs4 := hass _ _ _ _ _ h4; rw [hs4] at h
              cases h; rfl
          · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind] at h
            cases h; rfl
    · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind] at h
      cases h3 : HaveAArch64 () u with
      | error e s' => rw [bind_err h3] at h; cases h
      | ok b2 s3 =>
        rw [bind_ok h3] at h; have hs3 := h64 _ _ _ h3; rw [hs3] at h
        cases b2
        · simp only [Bool.not_false, ite_true, bind_assoc] at h
          cases h4 : ArmFull.assert ((Register.PSTATE.get u.regs).nRW == 1#1) _ u with
          | error e s' => rw [bind_err h4] at h; cases h
          | ok _ s4 =>
            rw [bind_ok h4] at h; have hs4 := hass _ _ _ _ _ h4; rw [hs4] at h
            cases h; rfl
        · simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind] at h
          cases h; rfl

private theorem gcsEnabled_el0_post :
    OrigPost (_root_.ArmFull.Functions.GCSEnabled EL0) (fun b => b = false) := by
  intro s m u hu b t hok
  unfold _root_.ArmFull.Functions.GCSEnabled at hok
  cases hu32 : UsingAArch32 () u with
  | error e u1 => rw [bind_err hu32] at hok; cases hok
  | ok b32 u1 =>
    rw [bind_ok hu32] at hok
    cases b32
    · simp only [Bool.false_eq_true, ite_false] at hok
      have hregs : u1.regs = u.regs := congrArg (·.regs) (usingAArch32_regs hu32)
      have hfeq : u1.regs.FeatureImpl[Sail.Int.toNatChecked (num_of_Feature .FEAT_AA64EL3)]! = true := by
        rw [hregs, ← hu.2.2.1.feat]; exact hu.1.gcsEl0Off.1
      have hscr : _get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get u1.regs) = 0#1 := by
        have h1 : Register.SCR_EL3.get u1.regs = Register.SCR_EL3.get s.regs := by
          rw [hregs]; exact (hu.2.2.1.b64 .SCR_EL3 rfl).symm
        rw [h1]; exact hu.1.gcsEl0Off.2
      have hhel : HaveEL EL3 u1 = .ok true u1 := by
        unfold HaveEL IsFeatureImplemented
        simp (config := { decide := true }) only [ArmFull.Functions.EL1,
          ArmFull.Functions.EL2, ArmFull.Functions.EL3, ite_false, ite_true,
          Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, readReg, PreSail.readReg,
          get, MonadState.get, getThe, MonadStateOf.get, EStateM.get, Register.FeatureImpl]
        rw [hfeq]; rfl
      have hcond :
          ((HaveEL EL3 >>= fun b =>
            if (b && (EL0 != EL3)) = true then
              readReg Register.SCR_EL3 >>= fun w3 => pure (_get_SCR_EL3_Type_GCSEn w3 == 0#1)
            else pure false) : M Bool) u1 = .ok true u1 := by
        rw [bind_ok hhel]
        simp (config := { decide := true }) only [ArmFull.Functions.EL0, ArmFull.Functions.EL3,
          Bool.true_and, ite_true]
        change EStateM.Result.ok (_get_SCR_EL3_Type_GCSEn (Register.SCR_EL3.get u1.regs) == 0#1) u1 = _
        rw [hscr]; rfl
      simp only [bind_assoc, pure_bind] at hok
      rw [bind_ok hhel] at hok
      simp (config := { decide := true }) only [ArmFull.Functions.EL0, ArmFull.Functions.EL3,
        Bool.true_and, ite_true] at hok
      simp only [bind_assoc, pure_bind] at hok
      have hread : ((readReg Register.SCR_EL3 : M (BitVec 64)) u1) = .ok (Register.SCR_EL3.get u1.regs) u1 := rfl
      rw [bind_ok hread] at hok
      simp (config := { decide := true }) only [hscr, beq_self_eq_true, ite_true, pure_bind] at hok
      cases hok; rfl
    · simp only [ite_true] at hok; cases hok; rfl

theorem origS_gcsEnabled_el0_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((_root_.ArmFull.Functions.GCSEnabled EL0 : M Bool) >>= k) := by
  have hp : OrigS OEL0S OEL0S OEL0S (_root_.ArmFull.Functions.GCSEnabled EL0) := by
    unfold _root_.ArmFull.Functions.GCSEnabled
    simp only [bind_assoc, pure_bind]
    refine origS_bind OEL0S _ _ (Gen.ArmFull.Functions.UsingAArch32 ()) (fun w0 => ?_)
    cases w0
    · simp only [Bool.false_eq_true, ite_false]
      unfold HaveEL
      simp (config := { decide := true }) only [ArmFull.Functions.EL0, ArmFull.Functions.EL2,
        ArmFull.Functions.EL3, ite_false, ite_true, pure_bind, bind_assoc, Bool.and_true]
      refine origS_haveAA64EL3_bind _ (fun _ => by mr_direct) ?_
      simp (config := { decide := true }) only [ite_true, pure_bind, bind_assoc, Bool.true_and]
      refine origS_readSCR_EL3_gcsEn_bind _ (fun _ => by mr_direct) (fun w hw => ?_)
      simp (config := { decide := true }) only [hw, beq_self_eq_true, ite_true, pure_bind]
      o_prove
    · simp only [ite_true]; o_prove
  exact origS_bind_post_gen _ k (fun b => b = false) gcsEnabled_el0_post hp hmr (fun _ hb => hb ▸ hk)

private theorem gcsPCREnabled_el0_post :
    OrigPost (_root_.ArmFull.Functions.GCSPCREnabled EL0) (fun b => b = false) := by
  intro s m u hu b t hok
  have hsel : ∃ bs, GCSPCRSelected EL0 u = .ok bs u := by
    unfold GCSPCRSelected SailME.run
    simp (config := { decide := true }) only [ArmFull.Functions.EL0, ite_true,
      Bind.bind, EStateM.bind, Pure.pure, EStateM.pure, ExceptT.run, ExceptT.bind,
      ExceptT.bindCont, ExceptT.pure, ExceptT.lift, ExceptT.mk, Functor.map, EStateM.map,
      SailME.throw, MonadExceptOf.throw, readReg, PreSail.readReg,
      get, MonadState.get, getThe, MonadStateOf.get, EStateM.get]
    exact ⟨_, rfl⟩
  obtain ⟨bs, hbs⟩ := hsel
  unfold _root_.ArmFull.Functions.GCSPCREnabled at hok
  rw [bind_ok hbs] at hok
  cases bs
  · cases hok; rfl
  · exact gcsEnabled_el0_post s m u hu b t hok

theorem origS_gcsPCREnabled_el0_bind {B : OPred} {β : Type} (k : Bool → M β)
    (hmr : ∀ b, MemReify (k b)) (hk : OrigS OEL0S OEL0S B (k false)) :
    OrigS OEL0S OEL0S B ((_root_.ArmFull.Functions.GCSPCREnabled EL0 : M Bool) >>= k) := by
  have hp : OrigS OEL0S OEL0S OEL0S (_root_.ArmFull.Functions.GCSPCREnabled EL0) := by
    unfold _root_.ArmFull.Functions.GCSPCREnabled
    refine origS_bind OEL0S _ _ (Gen.ArmFull.Functions.GCSPCRSelected EL0) (fun w0 => ?_)
    cases w0
    · simp only [Bool.false_eq_true, ite_false]; o_prove
    · simp only [ite_true]
      have h2 := origS_gcsEnabled_el0_bind (B := OEL0S) (fun b => (pure b : M Bool)) (fun _ => mr_pure _) (by o_prove)
      simpa only [bind_pure] using h2
  exact origS_bind_post_gen _ k (fun b => b = false) gcsPCREnabled_el0_post hp hmr (fun _ hb => hb ▸ hk)

private theorem origS_endOfInstr_bind {B : OPred} {α : Type} (k : Unit → M α)
    (hmr : ∀ u, MemReify (k u)) :
    OrigS OEL0S OEL0S B ((EndOfInstruction () : M Unit) >>= k) := by
  have h0 : OrigS OEL0S OEL0S OFF (EndOfInstruction ()) :=
    ⟨⟨(GenN.ArmFull.Functions.EndOfInstruction ()).1.1,
      fun s m u hu hside => (GenN.ArmFull.Functions.EndOfInstruction ()).1.2 s m u (ors_ST _ _ _ _ hu rfl) hside⟩,
     fun s m u hu hside e t herr hsee =>
      (GenN.ArmFull.Functions.EndOfInstruction ()).2 s m u (ors_ST _ _ _ _ hu rfl) hside e t herr hsee⟩
  exact origS_bind_noret _ _ h0 hmr

theorem Gen.ArmFull.Functions.GCSSS1 (incoming_pointer_name : BitVec 64) :
    OrigS OEL0S OEL0S OEL0S (_root_.ArmFull.Functions.GCSSS1 incoming_pointer_name) := by
  unfold _root_.ArmFull.Functions.GCSSS1
  simp only [bind_assoc, pure_bind]
  refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
  rw [hEL]
  refine origS_gcsEnabled_el0_bind _ (fun _ => by mr_direct) ?_
  simp only [Bool.not_false, ite_true]
  exact origS_endOfInstr_bind _ (fun _ => by mr_direct)

theorem Gen.ArmFull.Functions.GCSSS2 (_ : Unit) :
    OrigS OEL0S OEL0S OEL0S (_root_.ArmFull.Functions.GCSSS2 ()) := by
  unfold _root_.ArmFull.Functions.GCSSS2
  simp only [bind_assoc, pure_bind]
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
  rw [hEL]
  refine origS_gcsEnabled_el0_bind _ (fun _ => by mr_direct) ?_
  simp only [Bool.not_false, ite_true]
  exact origS_endOfInstr_bind _ (fun _ => by mr_direct)

theorem Gen.ArmFull.Functions.GCSPOPM (_ : Unit) :
    OrigS OEL0S OEL0S OEL0S (_root_.ArmFull.Functions.GCSPOPM ()) := by
  unfold _root_.ArmFull.Functions.GCSPOPM
  simp only [bind_assoc, pure_bind]
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
  rw [hEL]
  refine origS_gcsEnabled_el0_bind _ (fun _ => by mr_direct) ?_
  simp only [Bool.not_false, ite_true]
  exact origS_endOfInstr_bind _ (fun _ => by mr_direct)

theorem Gen.ArmFull.Functions.GCSPOPX (_ : Unit) :
    OrigS OEL0S OEL0S OEL0S (_root_.ArmFull.Functions.GCSPOPX ()) := by
  unfold _root_.ArmFull.Functions.GCSPOPX
  simp only [bind_assoc, pure_bind]
  refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
  rw [hEL]
  refine origS_gcsEnabled_el0_bind _ (fun _ => by mr_direct) ?_
  simp only [Bool.not_false, ite_true]
  exact origS_endOfInstr_bind _ (fun _ => by mr_direct)

theorem Gen.ArmFull.Functions.GCSPUSHM (value_name : BitVec 64) :
    OrigS OEL0S OEL0S OEL0S (_root_.ArmFull.Functions.GCSPUSHM value_name) := by
  unfold _root_.ArmFull.Functions.GCSPUSHM
  simp only [bind_assoc, pure_bind]
  refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
  rw [hEL]
  refine origS_gcsEnabled_el0_bind _ (fun _ => by mr_direct) ?_
  simp only [Bool.not_false, ite_true]
  exact origS_endOfInstr_bind _ (fun _ => by mr_direct)

/-! ## Branch-GCS (`branch_unconditional_immediate` & `branch_unconditional_register`) -/

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_immediate
    (branch_type : BranchType) (offset : BitVec 64) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_immediate branch_type offset) := by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_immediate
  simp only [bind_assoc, pure_bind]
  cases hbt : (BEq.beq branch_type BranchType.BranchType_DIRCALL)
  · simp only [Bool.false_eq_true, ite_false, pure_bind]; o_prove
  · simp only [ite_true]
    refine origS_bind OEL0S _ _ (Gen.ArmFull.Functions.HaveGCS ()) (fun hgcs => ?_)
    cases hgcs
    · simp only [Bool.false_eq_true, ite_false, pure_bind]; o_prove
    · simp only [ite_true, bind_assoc]
      refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
      rw [hEL]
      refine origS_gcsPCREnabled_el0_bind _ (fun _ => by mr_direct) ?_
      simp only [Bool.false_eq_true, ite_false, pure_bind]; o_prove

theorem Gen.ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_register
    (branch_type : BranchType) (m : Nat) (n : Nat) (pac : Bool)
    (source_is_sp : Bool) (use_key_a : Bool) :
    OrigS OEL0S OEL0S OEL0S
      (_root_.ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_register
        branch_type m n pac source_is_sp use_key_a) := by
  unfold _root_.ArmFull.Functions.execute_aarch64_instrs_branch_unconditional_register
  dsimp only
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  refine origS_bind OEL0S _ _ (by o_prove) (fun _ => ?_)
  cases hbt : (BEq.beq branch_type BranchType.BranchType_RET)
  · simp only [Bool.false_eq_true, ite_false, pure_bind]
    cases hbt2 : (BEq.beq branch_type BranchType.BranchType_INDCALL)
    · simp only [Bool.false_eq_true, ite_false, pure_bind]; o_prove
    · simp only [ite_true, bind_assoc, pure_bind]
      refine origS_bind OEL0S _ _ (Gen.ArmFull.Functions.HaveGCS ()) (fun hgcs => ?_)
      cases hgcs
      · simp only [Bool.false_eq_true, ite_false, pure_bind]; o_prove
      · simp only [ite_true, bind_assoc]
        refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
        rw [hEL]
        refine origS_gcsPCREnabled_el0_bind _ (fun _ => by mr_direct) ?_
        simp only [Bool.false_eq_true, ite_false, pure_bind]; o_prove
  · simp only [ite_true, bind_assoc, pure_bind]
    refine origS_bind OEL0S _ _ (Gen.ArmFull.Functions.HaveGCS ()) (fun hgcs => ?_)
    cases hgcs
    · simp only [Bool.false_eq_true, ite_false, pure_bind]
      cases hbt2 : (BEq.beq branch_type BranchType.BranchType_INDCALL)
      · simp only [Bool.false_eq_true, ite_false, pure_bind]; o_prove
      · simp only [ite_true, bind_assoc, pure_bind]
        refine origS_bind OEL0S _ _ (Gen.ArmFull.Functions.HaveGCS ()) (fun hgcs2 => ?_)
        cases hgcs2
        · simp only [Bool.false_eq_true, ite_false, pure_bind]; o_prove
        · simp only [ite_true, bind_assoc]
          refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
          rw [hEL]
          refine origS_gcsPCREnabled_el0_bind _ (fun _ => by mr_direct) ?_
          simp only [Bool.false_eq_true, ite_false, pure_bind]; o_prove
    · simp only [ite_true, bind_assoc]
      refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
      rw [hEL]
      refine origS_gcsPCREnabled_el0_bind _ (fun _ => by mr_direct) ?_
      simp only [Bool.false_eq_true, ite_false, pure_bind]
      cases hbt2 : (BEq.beq branch_type BranchType.BranchType_INDCALL)
      · simp only [Bool.false_eq_true, ite_false, pure_bind]; o_prove
      · simp only [ite_true, bind_assoc, pure_bind]
        refine origS_bind OEL0S _ _ (Gen.ArmFull.Functions.HaveGCS ()) (fun hgcs2 => ?_)
        cases hgcs2
        · simp only [Bool.false_eq_true, ite_false, pure_bind]; o_prove
        · simp only [ite_true, bind_assoc]
          refine origS_readPSTATE_bind _ (fun _ => by mr_direct) (fun w hEL _ => ?_)
          rw [hEL]
          refine origS_gcsPCREnabled_el0_bind _ (fun _ => by mr_direct) ?_
          simp only [Bool.false_eq_true, ite_false, pure_bind]; o_prove

/-! ## Close `AArch64_AutoGen_SysOpsWrite`, `SysInstr*`, `decode_sys*`, and `__DecodeA64_BranchExcSys` -/

#o_mode_fn ArmFull.Functions.GCSSS1_SysOpsWrite_5eb47650d9a586f4 X
#o_mode_fn ArmFull.Functions.GCSPUSHM_SysOpsWrite_7d31b427953fb1be X
#o_mode_fn ArmFull.Functions.GCSPOPX_SysOpsWrite_f5624b6324bc7c49 X
#o_mode_fn ArmFull.Functions.GCSPOPCX_SysOpsWrite_8b33b35a7177cc05 X
#o_mode_fn ArmFull.Functions.GCSPUSHX_SysOpsWrite_c023a281d843c45a X
#o_mode_fn ArmFull.Functions.GCSSS2_SysInstrWithResult_f9ffdfaa333b34bf X
#o_mode_fn ArmFull.Functions.GCSPOPM_SysInstrWithResult_785f34ad5cd557fe X
#o_mode_fn ArmFull.Functions.AArch64_AutoGen_SysInstrWithResult X
#o_mode_fn ArmFull.Functions.AArch64_SysInstrWithResult X

open IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Direct in
run_cmd do
  let env ← Lean.getEnv
  let order := IsaWitness.Std.Kit.Closure.callOrder env `ArmFull.Functions.AArch64_SysInstr
  let todo := order.filter fun f =>
    !env.contains (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen ++ f) &&
    !env.contains (`IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenX ++ f) &&
    (let s := f.toString
     s.startsWith "ArmFull.Functions.DC_")
  runDirect todo 0

private theorem origS_weaken_X_of_K {α : Type} {p : M α}
    (h : OrigS OEL0S OEL0S OEL0S p) : OrigS OEL0S OEL0S OTT p :=
  ⟨⟨h.1.1, fun s m u hu hside => by
      have := h.1.2 s m u hu hside
      exact ⟨this.1, fun a t hok => ors_ST _ _ _ _ (this.2.1 a t hok) rfl, this.2.2⟩⟩,
   h.2⟩

private theorem origS_weaken_X_of_N {α : Type} {p : M α}
    (h : OrigS OEL0S OTT OFF p) : OrigS OEL0S OEL0S OTT p :=
  ⟨⟨h.1.1, fun s m u hu hside => by
      have := h.1.2 s m u (ors_ST _ _ _ _ hu rfl) hside
      exact ⟨this.1, fun a t hok => False.elim (this.2.1 a t hok), this.2.2⟩⟩,
   fun s m u hu hside e t herr hsee => h.2 s m u (ors_ST _ _ _ _ hu rfl) hside e t herr hsee⟩

private meta partial def proveIteChainX (e : Lean.Expr) : Lean.Meta.MetaM Lean.Expr := do
  let e := e.headBeta
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    let pt ← proveIteChainX args[3]!
    let pe ← proveIteChainX args[4]!
    let h1 ← Lean.Meta.withLocalDeclD `hc args[1]! fun hc => Lean.Meta.mkLambdaFVars #[hc] pt
    let h2 ← Lean.Meta.withLocalDeclD `hc (Lean.mkApp (Lean.mkConst ``Not) args[1]!) fun hc => Lean.Meta.mkLambdaFVars #[hc] pe
    Lean.Meta.mkAppM ``origS_ite_gen #[args[1]!, args[3]!, args[4]!, h1, h2]
  else
    let fn := e.getAppFn
    let args := e.getAppArgs
    let env ← Lean.getEnv
    if let .const n _ := fn then
      let gx := `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenX ++ n
      if env.contains gx then
        return Lean.mkAppN (Lean.mkConst gx) args
      let gk := `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.Gen ++ n
      if env.contains gk then
        return ← Lean.Meta.mkAppM ``origS_weaken_X_of_K #[Lean.mkAppN (Lean.mkConst gk) args]
      let gn := `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenN ++ n
      if env.contains gn then
        return ← Lean.Meta.mkAppM ``origS_weaken_X_of_N #[Lean.mkAppN (Lean.mkConst gn) args]
      if n == ``Pure.pure then
        return ← Lean.Meta.mkAppM ``origS_pure #[args[3]!, Lean.mkConst ``ors_ET]
    throwError "proveIteChainX: no lemma for {e}"

run_cmd do
  let f := `ArmFull.Functions.AArch64_AutoGen_SysOpsWrite
  let (ty, val) ← Lean.Elab.Command.liftTermElabM do
    let info ← Lean.getConstInfo f
    let some body := info.value? | throwError "no body for {f}"
    Lean.Meta.lambdaTelescope body fun xs b => do
      let app := Lean.mkAppN (Lean.mkConst f) xs
      let goalTy ← Lean.Meta.mkAppM ``OrigS #[Lean.mkConst ``OEL0S, Lean.mkConst ``OEL0S, Lean.mkConst ``OTT, app]
      let pf ← proveIteChainX b
      let fullTy ← Lean.Meta.mkForallFVars xs goalTy
      let fullVal ← Lean.Meta.mkLambdaFVars xs pf
      return (fullTy, fullVal)
  Lean.Elab.Command.liftCoreM <| Lean.addDecl (.thmDecl {
    name := `IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins.GenX ++ f
    levelParams := [], type := ty, value := val
  })

#o_mode_fn ArmFull.Functions.AArch64_SysInstr X
#o_mode_fn ArmFull.Functions.execute_aarch64_instrs_system_sysops X
#o_mode_fn ArmFull.Functions.decode_sys_aarch64_instrs_system_sysops X
#o_mode_fn ArmFull.Functions.decode_sysl_aarch64_instrs_system_sysops X

#o_direct_fn ArmFull.Functions.decode_bl_aarch64_instrs_branch_unconditional_immediate
#o_direct_fn ArmFull.Functions.decode_b_uncond_aarch64_instrs_branch_unconditional_immediate
#o_direct_fn ArmFull.Functions.decode_reta_aarch64_instrs_branch_unconditional_register
#o_direct_fn ArmFull.Functions.decode_ret_aarch64_instrs_branch_unconditional_register
#o_direct_fn ArmFull.Functions.decode_bra_aarch64_instrs_branch_unconditional_register
#o_direct_fn ArmFull.Functions.decode_br_aarch64_instrs_branch_unconditional_register
#o_direct_fn ArmFull.Functions.decode_blra_aarch64_instrs_branch_unconditional_register
#o_direct_fn ArmFull.Functions.decode_blr_aarch64_instrs_branch_unconditional_register

#o_mode_fn ArmFull.Functions.__DecodeA64_BranchExcSys X

end IsaWitness.Std.MemModel.Bridge.WalkDisj.Origins
