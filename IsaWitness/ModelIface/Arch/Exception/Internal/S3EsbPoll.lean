/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Exception.Internal.Drive
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntHookEl0
public import IsaWitness.ModelIface.Arch.Exception.Internal.EntryLiveness
public import IsaWitness.ModelIface.Arch.Interface.Defs.Debug.Defs.OffStmt
public import IsaWitness.Arch.Interface.Debug

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
  [hPR : IsaWitness.ModelIface.ModelFacts.Add.PairReads.Facts]
include hMF hPR
set_option linter.unusedSectionVars false

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 1900000

namespace IsaWitness.ModelIface.Arch.S3Esb

private abbrev State := IsaWitness.Std.State

private def FirstZero {α : Type} (m : SailM (Bool × α)) : Prop :=
  ∀ state value final, m state = .ok value final → value.1 = false

private theorem firstZero_bind {α β : Type} (m : SailM α) (tail : α → SailM (Bool × β))
    (safe : ∀ value, FirstZero (tail value)) : FirstZero (m >>= tail) := by
  intro state value final result
  cases step : m state with
  | ok a next =>
    simp only [bind, EStateM.bind, step] at result
    exact safe a next value final result
  | error e next =>
    simp only [bind, EStateM.bind, step] at result
    cases result

private theorem firstZero_pure {α : Type} (value : Bool × α) (first : value.1 = false) :
    FirstZero (pure value) := by
  intro state out final result
  change EStateM.Result.ok value state = .ok out final at result
  cases result
  exact first

private theorem physicalBit (irq fiq : BitVec 1) (mask : BitVec 3) :
    (BitVec.setWidth 1
      (BitVec.join1 [BitVec.access (((0#1 +++ irq) +++ fiq) &&& ~~~mask) 2]) == 1#1) = false := by
  revert irq fiq mask
  decide +kernel

private theorem physicalSurveyNoSError (mask : BitVec 3) :
    FirstZero (AArch64_PendingUnmaskedPhysicalInterrupts mask) := by
  unfold AArch64_PendingUnmaskedPhysicalInterrupts
  repeat (refine firstZero_bind _ _ fun _ => ?_)
  exact firstZero_pure _ (physicalBit _ _ _)

private theorem seBit (se irq fiq amo imo fmo : BitVec 1) (mask : BitVec 3) :
    (BitVec.setWidth 1 (BitVec.join1 [BitVec.access
      (((se +++ (irq +++ fiq)) &&& (amo +++ (imo +++ fmo))) &&&
        (Complement.complement mask)) 2]) == 1#1) = true →
      se = 1#1 ∧ amo = 1#1 := by
  revert se irq fiq amo imo fmo mask
  decide +kernel

private theorem virtualSurveyVSE (s : State) (mask : BitVec 3)
    (el0 : s.regs.PSTATE.EL = EL0) (_no32el3 : featureAt s.regs .FEAT_AA32EL3 = false)
    (noNmi : featureAt s.regs .FEAT_NMI = false) (h32 : Regime.noAArch32Above s.regs)
    (h64 : featureAt s.regs .FEAT_AA64EL0 = true) :
    ∃ v t, AArch64_PendingUnmaskedVirtualInterrupts mask s = .ok v t ∧ Same s t ∧
      (v.1 = true → SimdAccess.el2At s.regs = true ∧
        _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1 ∧
        _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 1#1 ∧
        _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get s.regs) = 1#1) := by
  obtain ⟨_, wa, first, ar, am, aTags, ae⟩ := keeps_occ_draw 2868
    (fun l => (undefined_bitvector_at l 1 : SailM (BitVec 1))) (fun _ t => ⟨_, rfl⟩) s
  obtain ⟨_, wb, second, br, bm, bt, be⟩ := keeps_occ_draw 2869
    (fun l => (undefined_bitvector_at l 3 : SailM (BitVec 3))) (fun _ t => ⟨_, rfl⟩) wa
  simp only [bind, EStateM.bind] at first second
  have frame : Same s wb := ⟨br.trans ar, bm.trans am, bt.trans aTags, be.trans ae⟩
  let u := (el2Enabled wb).2
  have pre : EL2Enabled () wb = .ok (el2Enabled wb).1 u := el2Enabled_run wb
  have ur : u.regs = s.regs := (el2Enabled_regs wb).trans frame.1
  have proofFrame := IsaWitness.Std.Translate.Proof.el2Enabled_frame wb
  have same : Same s u :=
    ⟨ur, proofFrame.2.1.trans frame.2.1, proofFrame.2.2.2.2.2.2.trans frame.2.2.1,
      proofFrame.2.2.1.trans frame.2.2.2⟩
  have rwP : readReg Register.PSTATE wb = .ok s.regs.PSTATE wb := by rw [← frame.1] <;> rfl
  have rwH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by
    rw [← ur] <;> rfl
  have query : HaveFeatNMI () u = .ok false u := by
    unfold HaveFeatNMI
    exact (show featureAt u.regs .FEAT_NMI = false by rwa [ur]) ▸
      isFeatureImplemented_query .FEAT_NMI u
  have zeros (m : BitVec 3) :
      (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#3 &&& ~~~m) 2]) == 1#1,
       BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#3 &&& ~~~m) 1]) == 1#1,
       BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#3 &&& ~~~m) 0]) == 1#1) =
        (false, false, false) := by
    revert m
    decide +kernel
  cases w : (el2Enabled wb).1
  · refine ⟨(false, false, false), u, ?_, same, ?_⟩
    · simp only [AArch64_PendingUnmaskedVirtualInterrupts, bind, EStateM.bind, first, second,
        rwP, el0, beq_self_eq_true, ite_true, pre, w, Bool.false_eq_true, ite_false, pure_apply]
      exact congrArg (fun v => EStateM.Result.ok v u) (zeros mask)
    · simp
  · by_cases tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1
    · let hcr := Register.HCR_EL2.get s.regs
      let bits := ((_get_HCR_EL2_Type_VSE hcr +++
        (_get_HCR_EL2_Type_VI hcr +++ _get_HCR_EL2_Type_VF hcr)) &&&
        (_get_HCR_EL2_Type_AMO hcr +++ (_get_HCR_EL2_Type_IMO hcr +++ _get_HCR_EL2_Type_FMO hcr)))
          &&&
        (Complement.complement mask)
      let v := (BitVec.setWidth 1 (BitVec.join1 [BitVec.access bits 2]) == 1#1,
        BitVec.setWidth 1 (BitVec.join1 [BitVec.access bits 1]) == 1#1,
        BitVec.setWidth 1 (BitVec.join1 [BitVec.access bits 0]) == 1#1)
      refine ⟨v, u, ?_, same, ?_⟩
      · simp only [AArch64_PendingUnmaskedVirtualInterrupts, bind, EStateM.bind, first, second,
          rwP, el0, beq_self_eq_true, ite_true, pre, w, Bool.false_eq_true, ite_false, pure_apply,
          rwH, tge, query]
        rfl
      · intro h
        obtain ⟨hse, hamo⟩ := seBit (_get_HCR_EL2_Type_VSE hcr) (_get_HCR_EL2_Type_VI hcr)
          (_get_HCR_EL2_Type_VF hcr) (_get_HCR_EL2_Type_AMO hcr) (_get_HCR_EL2_Type_IMO hcr)
          (_get_HCR_EL2_Type_FMO hcr) mask h
        have hel : SimdAccess.el2At s.regs = true := by
          rw [SimdAccess.el2EnabledSites wb (frame.1 ▸ h32) (frame.1 ▸ h64)] at w
          exact frame.1 ▸ w
        exact ⟨hel, tge, hamo, hse⟩
    · refine ⟨(false, false, false), u, ?_, same, ?_⟩
      · have off := beq_eq_false_iff_ne.mpr tge
        simp only [AArch64_PendingUnmaskedVirtualInterrupts, bind, EStateM.bind, first, second,
          rwP, el0, beq_self_eq_true, ite_true, pre, w, Bool.false_eq_true, ite_false, pure_apply,
          rwH, off]
        exact congrArg (fun v => EStateM.Result.ok v u) (zeros mask)
      · simp

private theorem leadFrom_bindGuard {α β : Type} {s0 t : State} {m : SailM α}
    {k : α → SailM β} {G : α → Prop} {P : SailM β → Prop}
    (hm : Same s0 t → ∃ v, Keeps m t v ∧ G v)
    (hk : ∀ v (u : State), G v → LeadFrom s0 (k v) u P) :
    LeadFrom s0 (m >>= k) t P := by
  intro hst
  obtain ⟨v, ⟨u1, hrun, h1⟩, hg⟩ := hm hst
  have hs01 : Same s0 u1 :=
    ⟨h1.1.trans hst.1, h1.2.1.trans hst.2.1,
     h1.2.2.1.trans hst.2.2.1, h1.2.2.2.trans hst.2.2.2⟩
  obtain ⟨Y, u2, hY, hsame2, hrun2⟩ := hk v u1 hg hs01
  have hbind : (m >>= k) t = (k v) u1 := by simp [Bind.bind, EStateM.bind, hrun]
  exact ⟨Y, u2, hY, hsame2, hbind.trans hrun2⟩

/-- The SError-only poll returns `false` without effect when no virtual SError is pending. -/
theorem serrorPoll_quiet (s : IsaWitness.Std.State) (req : InterruptReq) (user : Debug.UserCtx s)
    (noNmi : featureAt s.regs .FEAT_NMI = false)
    (hIrq : req.take_IRQ = false) (hFiq : req.take_FIQ = false) (hvIrq : req.take_vIRQ = false)
    (hvFiq : req.take_vFIQ = false)
    (hV : (SimdAccess.el2At s.regs && _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 0#1 &&
      _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) == 1#1 &&
      _get_HCR_EL2_Type_VSE (Register.HCR_EL2.get s.regs) == 1#1) = false) :
    ∃ t, TakePendingInterrupts req s = .ok false t ∧ Same s t := by
  have a64 : ∀ t, Same s t → Keeps (UsingAArch32 ()) t false := by
    intro t same
    have query := usingAArch32_false t (same.1 ▸ user.aarch64)
      (by rw [same.1, user.aa64el0]; rfl)
    exact ⟨t, query, rfl, rfl, rfl, rfl⟩
  have virtual : ∀ t mask, Same s t →
      ∃ v, Keeps (AArch64_PendingUnmaskedVirtualInterrupts mask) t v ∧ v.1 = false := by
    intro t mask same
    obtain ⟨v, out, result, frame, se⟩ :=
      virtualSurveyVSE t mask (same.1 ▸ user.el0) (same.1 ▸ user.noAArch32Above.2.2)
        (same.1 ▸ noNmi) (same.1 ▸ user.noAArch32Above) (same.1 ▸ user.aa64el0)
    refine ⟨v, ⟨out, result, frame.1, frame.2.1, frame.2.2.1, frame.2.2.2⟩, ?_⟩
    cases h : v.1
    · rfl
    · obtain ⟨a, b, c, d⟩ := se h
      rw [same.1] at a b c d
      rw [a, b, c, d] at hV
      exact absurd hV (by decide)
  have physical : ∀ t mask, Same s t →
      ∃ v, Keeps (AArch64_PendingUnmaskedPhysicalInterrupts mask) t v ∧ v.1 = false := by
    intro t mask same
    obtain ⟨v, kept⟩ := IntHookEl0.keeps_of_rframe
      (IntHookEl0.pendPhys_rframe s user.el0 user.noAArch32Above user.aa64el0 mask) t same
    have ⟨out, result, _⟩ := kept
    exact ⟨v, kept, physicalSurveyNoSError mask t v out result⟩
  suffices H : LeadFrom s (TakePendingInterrupts req) s (fun Y => Y = pure false) by
    obtain ⟨Y, t, hY, same, hrun⟩ := H (same_refl' s)
    subst hY
    exact ⟨t, hrun, same⟩
  unfold TakePendingInterrupts
  repeat (refine leadFrom_bind (fun _ => draw_keeps _ _) fun _ _ => ?_)
  refine leadFrom_bindv (fun e => a64 _ e) fun _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
  refine leadFrom_bindGuard (fun e => virtual _ _ e) fun v _ noVSE => ?_
  repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
  refine leadFrom_bindGuard (fun e => physical _ _ e) fun p _ noSE => ?_
  simp only [noSE, noVSE, ite_self, hIrq, hFiq, hvIrq, hvFiq, Bool.not_false, ite_true,
    Bool.or_false, Bool.false_eq_true, ite_false, pure_bind, bind_assoc]
  exact leadFrom_refl rfl

end IsaWitness.ModelIface.Arch.S3Esb
