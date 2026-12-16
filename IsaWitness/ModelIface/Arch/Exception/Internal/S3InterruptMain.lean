/-
Copyright (c) 2026 IsaWitness contributors. Licensed under the Apache License, Version 2.0.
-/
module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.ModelIface.Arch.Exception.Internal.S3InterruptEdscr
public import IsaWitness.ModelIface.Arch.Exception.Internal.S3InterruptTransport
public import IsaWitness.ModelIface.Arch.Exception.Internal.Irq
public import IsaWitness.ModelIface.Arch.Exception.Internal.Fiq
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntEntries
public import IsaWitness.ModelIface.Arch.Exception.Internal.IntHook
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.IntHookEl0
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryInterruptRoutes
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.AbortHandoff
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Translate.Internal.L2.TopFrame
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryIesbObserved
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Exception.Internal.EntryCatchRuns
public import IsaWitness.ModelIface.Arch.Interface.ArchFacts.Debug.Internal.Config
import IsaWitness.ModelIface.Arch.Exception.Internal.EntrySecurityFullFrame
import IsaWitness.ModelIface.Arch.Exception.Internal.S3InterruptEdscr
import IsaWitness.ModelIface.Arch.Exception.Internal.S3InterruptTransport
public import IsaWitness.ModelIface.Arch.Fetch.Internal.S4Proofs.HaltedOff
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.SimdAccess
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.Model.Regime

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hAH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
variable [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [hIH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
variable [hIR : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
variable [hEO : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
variable [hEC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
variable [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
variable [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace IsaWitness.ModelIface.Arch.S3Interrupt

private abbrev State := IsaWitness.Std.State

private theorem excSyndrome_keeps (e : Exception) (t : State) :
    ∃ r : ExceptionRecord, Drive.Keeps (ExceptionSyndrome e) t r ∧
      r.exceptype = e ∧ r.syndrome = 0 :=
  ⟨_, ⟨_, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

private theorem same_refl' (s : State) : Drive.Same s s := ⟨rfl, rfl, rfl, rfl⟩
private theorem same_trans' {a b c : State} (h1 : Drive.Same a b) (h2 : Drive.Same b c) : Drive.Same
  a c :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1, h2.2.2.1.trans h1.2.2.1, h2.2.2.2.trans h1.2.2.2⟩
private theorem el2Enabled_haveEL (s : State) (h : (el2Enabled s).1 = true) :
    haveEL s.regs EL2 = true := by
  unfold el2Enabled at h
  cases h2 : haveEL s.regs EL2 <;> simp [h2] at h
  rfl

private def InterruptTarget (s : State) (el : BitVec 2) : Prop :=
  el ≠ EL0 ∧ haveEL s.regs el = true ∧ (el = EL2 → (el2Enabled s).1 = true)

private theorem physicalTarget (s : State) (route3 route2 : Bool)
    (h3 : route3 = true → haveEL s.regs EL3 = true)
    (h2 : route2 = true → (el2Enabled s).1 = true) :
    InterruptTarget s (if route3 then EL3 else if route2 then EL2 else EL1) := by
  cases is3 : route3
  · cases is2 : route2
    · exact ⟨by decide, rfl, fun h => by cases h⟩
    · have e2 := h2 is2
      exact ⟨by decide, el2Enabled_haveEL s e2, fun _ => e2⟩
  · exact ⟨(by intro equal; cases equal), h3 is3, (fun equal => by cases equal)⟩

private theorem el2Frame (s : State) : Same s (el2Enabled s).2 := by
  have h := hTF.el2Enabled_frame s
  exact ⟨h.1, h.2.1, h.2.2.2.2.2.2, h.2.2.1⟩

private theorem physicalIRQCut (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32el3 : featureAt s.regs .FEAT_AA32EL3 = false) :
    ∃ (entry : State) (el : BitVec 2) (rec : ExceptionRecord),
      rec.exceptype = .Exception_IRQ ∧ Same s entry ∧ InterruptTarget entry el ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        physicalIRQRoute next () s = next el rec s.regs._PC 0x80 entry := by
  let u := (el2Enabled s).2
  have en : EL2Enabled () s = .ok (el2Enabled s).1 u := el2Enabled_run s
  have us := el2Frame s
  have pc := thisInstrAddr_run u
  rw [us.1] at pc
  obtain ⟨rec, ⟨entry, hRec, er, em, et, ee⟩, hKind, _⟩ := excSyndrome_keeps .Exception_IRQ u
  have se : Same s entry := same_trans' us ⟨er, em, et, ee⟩
  let to3 := haveEL s.regs EL3 && (_get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) == 1#1)
  let to2 := (el2Enabled s).1 && ((_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) ||
    (_get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) == 1#1))
  let target := if to3 then EL3 else if to2 then EL2 else EL1
  have route : InterruptTarget s target :=
    physicalTarget s to3 to2 (fun h => (Bool.and_eq_true_iff.mp h).1) (fun h =>
      (Bool.and_eq_true_iff.mp h).1)
  have dest : InterruptTarget entry target := by
    unfold InterruptTarget at *
    exact ⟨route.1, by rw [se.1]; exact route.2.1, fun is2 => by
      have eq := hAH.el2Enabled_congr entry s se.1.symm (by rwa [se.1])
      exact eq.symm.trans (route.2.2 is2)⟩
  refine ⟨entry, target, rec, hKind, se, dest, ?_⟩
  intro next
  have query3 : HaveEL EL3 s = .ok (haveEL s.regs EL3) s := IsaWitness.Std.Regime.haveEL_run EL3 s
  have rP : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
  have rE : readReg Register.PSTATE entry = .ok s.regs.PSTATE entry := by rw [← se.1]; rfl
  have rS : readReg Register.SCR_EL3 s = .ok (Register.SCR_EL3.get s.regs) s := rfl
  have rH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by rw [← us.1]; rfl
  have eq2 : (EL0 == EL2) = false := rfl
  have ne3 : (EL0 != EL3) = true := rfl
  have assertOk (msg : String) : (ArmFull.assert true msg : SailM Unit) entry = .ok () entry := rfl
  unfold target to3 to2
  cases is3 : haveEL s.regs EL3 <;> cases is2 : (el2Enabled s).1 <;>
    by_cases tge : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) = true <;>
    by_cases route2 : (_get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) == 1#1) = true <;>
    by_cases route3 : (_get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) == 1#1) = true <;>
    simp only [physicalIRQRoute, bind, EStateM.bind, query3, is3, is2, en, tge, route2, route3, rP,
      rE, rS, rH,
      pc, hRec, el0, eq2, ne3, beq_self_eq_true, ite_true, ite_false, pure_apply,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.or_true,
        Bool.or_false,
      assertOk] <;> rfl

private theorem physicalFIQCut (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32el3 : featureAt s.regs .FEAT_AA32EL3 = false) :
    ∃ (entry : State) (el : BitVec 2) (rec : ExceptionRecord),
      rec.exceptype = .Exception_FIQ ∧ Same s entry ∧ InterruptTarget entry el ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        physicalFIQRoute next () s = next el rec s.regs._PC 0x100 entry := by
  let u := (el2Enabled s).2
  have en : EL2Enabled () s = .ok (el2Enabled s).1 u := el2Enabled_run s
  have us := el2Frame s
  have pc := thisInstrAddr_run u
  rw [us.1] at pc
  obtain ⟨rec, ⟨entry, hRec, er, em, et, ee⟩, hKind, _⟩ := excSyndrome_keeps .Exception_FIQ u
  have se : Same s entry := same_trans' us ⟨er, em, et, ee⟩
  let to3 := haveEL s.regs EL3 && (_get_SCR_EL3_Type_FIQ (Register.SCR_EL3.get s.regs) == 1#1)
  let to2 := (el2Enabled s).1 && ((_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) ||
    (_get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) == 1#1))
  let target := if to3 then EL3 else if to2 then EL2 else EL1
  have route : InterruptTarget s target :=
    physicalTarget s to3 to2 (fun h => (Bool.and_eq_true_iff.mp h).1) (fun h =>
      (Bool.and_eq_true_iff.mp h).1)
  have dest : InterruptTarget entry target := by
    unfold InterruptTarget at *
    exact ⟨route.1, by rw [se.1]; exact route.2.1, fun is2 => by
      have eq := hAH.el2Enabled_congr entry s se.1.symm (by rwa [se.1])
      exact eq.symm.trans (route.2.2 is2)⟩
  refine ⟨entry, target, rec, hKind, se, dest, ?_⟩
  intro next
  have query3 : HaveEL EL3 s = .ok (haveEL s.regs EL3) s := IsaWitness.Std.Regime.haveEL_run EL3 s
  have rP : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
  have rE : readReg Register.PSTATE entry = .ok s.regs.PSTATE entry := by rw [← se.1]; rfl
  have rS : readReg Register.SCR_EL3 s = .ok (Register.SCR_EL3.get s.regs) s := rfl
  have rH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by rw [← us.1]; rfl
  have eq2 : (EL0 == EL2) = false := rfl
  have ne3 : (EL0 != EL3) = true := rfl
  have assertOk (msg : String) : (ArmFull.assert true msg : SailM Unit) entry = .ok () entry := rfl
  unfold target to3 to2
  cases is3 : haveEL s.regs EL3 <;> cases is2 : (el2Enabled s).1 <;>
    by_cases tge : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) = true <;>
    by_cases route2 : (_get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) == 1#1) = true <;>
    by_cases route3 : (_get_SCR_EL3_Type_FIQ (Register.SCR_EL3.get s.regs) == 1#1) = true <;>
    simp only [physicalFIQRoute, bind, EStateM.bind, query3, is3, is2, en, tge, route2, route3, rP,
      rE, rS, rH,
      pc, hRec, el0, eq2, ne3, beq_self_eq_true, ite_true, ite_false, pure_apply,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.or_true,
        Bool.or_false,
      assertOk] <;> rfl

private theorem virtualIRQCut (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (enabled : (el2Enabled s).1 = true)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1)
    (routed : _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) = 1#1) :
    ∃ (entry : State) (rec : ExceptionRecord), rec.exceptype = .Exception_IRQ ∧ Same s entry ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        virtualIRQRoute next () s = next EL1 rec s.regs._PC 0x80 entry := by
  let u := (el2Enabled s).2
  have en : EL2Enabled () s = .ok true u := by rw [el2Enabled_run, enabled]
  have us := el2Frame s
  have pc := thisInstrAddr_run u
  rw [us.1] at pc
  obtain ⟨rec, ⟨entry, hRec, er, em, et, ee⟩, hKind, _⟩ := excSyndrome_keeps .Exception_IRQ u
  refine ⟨entry, rec, hKind, ⟨er.trans us.1, em.trans us.2.1, et.trans us.2.2.1, ee.trans us.2.2.2⟩,
    ?_⟩
  intro next
  have rP : readReg PSTATE s = .ok s.regs.PSTATE s := rfl
  have rH : readReg HCR_EL2 u = .ok (HCR_EL2.get s.regs) u := by rw [← us.1]; rfl
  have assertOk (msg : String) : (ArmFull.assert true msg : SailM Unit) u = .ok () u := rfl
  simp only [virtualIRQRoute, bind, EStateM.bind, rP, el0, beq_self_eq_true, ite_true, en,
    assertOk, rH, tge, routed, pc, hRec, pure_apply]
  rfl

private theorem virtualFIQCut (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (enabled : (el2Enabled s).1 = true)
    (tge : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1)
    (routed : _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) = 1#1) :
    ∃ (entry : State) (rec : ExceptionRecord), rec.exceptype = .Exception_FIQ ∧ Same s entry ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        virtualFIQRoute next () s = next EL1 rec s.regs._PC 0x100 entry := by
  let u := (el2Enabled s).2
  have en : EL2Enabled () s = .ok true u := by rw [el2Enabled_run, enabled]
  have us := el2Frame s
  have pc := thisInstrAddr_run u
  rw [us.1] at pc
  obtain ⟨rec, ⟨entry, hRec, er, em, et, ee⟩, hKind, _⟩ := excSyndrome_keeps .Exception_FIQ u
  refine ⟨entry, rec, hKind, ⟨er.trans us.1, em.trans us.2.1, et.trans us.2.2.1, ee.trans us.2.2.2⟩,
    ?_⟩
  intro next
  have rP : readReg PSTATE s = .ok s.regs.PSTATE s := rfl
  have rH : readReg HCR_EL2 u = .ok (HCR_EL2.get s.regs) u := by rw [← us.1]; rfl
  have assertOk (msg : String) : (ArmFull.assert true msg : SailM Unit) u = .ok () u := rfl
  simp only [virtualFIQRoute, bind, EStateM.bind, rP, el0, beq_self_eq_true, ite_true, en,
    assertOk, rH, tge, routed, pc, hRec, pure_apply]
  rfl

private theorem virtualBits (se irq fiq amo imo fmo : BitVec 1) (mask : BitVec 3) :
    let pending := (se +++ (irq +++ fiq)) &&& (amo +++ (imo +++ fmo))
    let unmasked := pending &&& (Complement.complement mask)
    ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access unmasked 2]) == 1#1) = true → amo = 1#1) ∧
    ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access unmasked 1]) == 1#1) = true → imo = 1#1) ∧
    ((BitVec.setWidth 1 (BitVec.join1 [BitVec.access unmasked 0]) == 1#1) = true → fmo = 1#1) := by
  revert se irq fiq amo imo fmo mask
  decide +kernel

private theorem virtualSurveyGuards (s : State) (mask : BitVec 3)
    (el0 : s.regs.PSTATE.EL = EL0) (no32el3 : featureAt s.regs .FEAT_AA32EL3 = false)
    (noNmi : featureAt s.regs .FEAT_NMI = false) :
    ∃ v t, AArch64_PendingUnmaskedVirtualInterrupts mask s = .ok v t ∧ Same s t ∧
      ((v.1 = true → (el2Enabled s).1 = true ∧ _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) =
        0#1 ∧
        _get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 1#1) ∧
       (v.2.1 = true → (el2Enabled s).1 = true ∧ _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs)
         = 0#1 ∧
        _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) = 1#1) ∧
       (v.2.2 = true → (el2Enabled s).1 = true ∧ _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs)
         = 0#1 ∧
        _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) = 1#1)) := by
  obtain ⟨_, wa, first, ar, am, aTags, ae⟩ := keeps_occ_draw 2868
    (fun l => (undefined_bitvector_at l 1 : SailM (BitVec 1))) (fun _ t => ⟨_, rfl⟩) s
  obtain ⟨_, wb, second, br, bm, bt, be⟩ := keeps_occ_draw 2869
    (fun l => (undefined_bitvector_at l 3 : SailM (BitVec 3))) (fun _ t => ⟨_, rfl⟩) wa
  simp only [bind, EStateM.bind] at first second
  have frame : Same s wb := ⟨br.trans ar, bm.trans am, bt.trans aTags, be.trans ae⟩
  let u := (el2Enabled wb).2
  have pre : EL2Enabled () wb = .ok (el2Enabled wb).1 u := el2Enabled_run wb
  have ur : u.regs = s.regs := (IsaWitness.Std.Regime.el2Enabled_regs wb).trans frame.1
  have proofFrame := hTF.el2Enabled_frame wb
  have same : Same s u :=
    ⟨ur, proofFrame.2.1.trans frame.2.1, proofFrame.2.2.2.2.2.2.trans frame.2.2.1,
      proofFrame.2.2.1.trans frame.2.2.2⟩
  have rwP : readReg Register.PSTATE wb = .ok s.regs.PSTATE wb := by rw [← frame.1] <;> rfl
  have rwH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by rw [← ur] <;>
    rfl
  have query : HaveFeatNMI () u = .ok false u := by
    unfold HaveFeatNMI
    exact (show featureAt u.regs .FEAT_NMI = false by rwa [ur]) ▸ isFeatureImplemented_query
      .FEAT_NMI u
  have enabled := hAH.el2Enabled_congr s wb frame.1 no32el3
  have zeros (m : BitVec 3) : (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#3 &&& ~~~m) 2]) ==
    1#1,
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#3 &&& ~~~m) 1]) == 1#1,
      BitVec.setWidth 1 (BitVec.join1 [BitVec.access (0#3 &&& ~~~m) 0]) == 1#1) = (false, false,
        false) := by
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
      · obtain ⟨a, i, f⟩ := virtualBits (_get_HCR_EL2_Type_VSE hcr) (_get_HCR_EL2_Type_VI hcr)
          (_get_HCR_EL2_Type_VF hcr) (_get_HCR_EL2_Type_AMO hcr) (_get_HCR_EL2_Type_IMO hcr)
          (_get_HCR_EL2_Type_FMO hcr) mask
        exact ⟨fun h => ⟨enabled.symm.trans w, tge, a h⟩,
          fun h => ⟨enabled.symm.trans w, tge, i h⟩,
          fun h => ⟨enabled.symm.trans w, tge, f h⟩⟩
    · refine ⟨(false, false, false), u, ?_, same, ?_⟩
      · have off := beq_eq_false_iff_ne.mpr tge
        simp only [AArch64_PendingUnmaskedVirtualInterrupts, bind, EStateM.bind, first, second,
          rwP, el0, beq_self_eq_true, ite_true, pre, w, Bool.false_eq_true, ite_false, pure_apply,
            rwH, off]
        exact congrArg (fun v => EStateM.Result.ok v u) (zeros mask)
      · simp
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
    (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (((0#1 +++ irq) +++ fiq) &&& ~~~mask) 2]) ==
      1#1) = false := by
  revert irq fiq mask
  decide +kernel

/-- The frozen physical survey reports no pending physical SError. -/
private theorem physicalSurveyNoSError (mask : BitVec 3) :
    FirstZero (AArch64_PendingUnmaskedPhysicalInterrupts mask) := by
  unfold AArch64_PendingUnmaskedPhysicalInterrupts
  repeat (refine firstZero_bind _ _ fun _ => ?_)
  exact firstZero_pure _ (physicalBit _ _ _)

private def VirtualGuard (s : State) (route : BitVec 64 → BitVec 1) : Prop :=
  (el2Enabled s).1 = true ∧ _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 0#1 ∧
    route (Register.HCR_EL2.get s.regs) = 1#1

private inductive PendingArm (s : State) : SailM Bool → Prop where
  | quiet : PendingArm s (pure false)
  | physicalIrq : PendingArm s (AArch64_TakePhysicalIRQException () >>= fun _ => pure true)
  | physicalFiq : PendingArm s (AArch64_TakePhysicalFIQException () >>= fun _ => pure true)
  | virtualIrq : VirtualGuard s _get_HCR_EL2_Type_IMO →
      PendingArm s (AArch64_TakeVirtualIRQException () >>= fun _ => pure true)
  | virtualFiq : VirtualGuard s _get_HCR_EL2_Type_FMO →
      PendingArm s (AArch64_TakeVirtualFIQException () >>= fun _ => pure true)
  | virtualSError : VirtualGuard s _get_HCR_EL2_Type_AMO →
      PendingArm s (AArch64_TakeVirtualSErrorException () >>= fun _ => pure true)

private theorem leadFrom_bindGuard {α β : Type} {s t : State} {x : SailM α} {f : α → SailM β}
    {P : SailM β → Prop} {G : α → Prop}
    (hx : Same s t → ∃ v, Keeps x t v ∧ G v)
    (hf : ∀ v t', G v → LeadFrom s (f v) t' P) : LeadFrom s (x >>= f) t P := by
  intro e
  obtain ⟨v, ⟨u, hr, a, b, c, d⟩, guard⟩ := hx e
  obtain ⟨Y, endState, supported, frame, result⟩ := hf v u guard (same_trans' e ⟨a, b, c, d⟩)
  exact ⟨Y, endState, supported, frame, by simpa only [bind, EStateM.bind, hr] using result⟩

private theorem filter_true (req pending : Bool)
    (enabled : (if (!req) = true then false else pending) = true) : pending = true := by
  cases req <;> cases pending <;> simp_all

/-- Preserve the routing guard for whichever virtual entry the poll selects. -/
private theorem guardedInterruptHook (s : State) (req : InterruptReq)
    (user : Debug.UserCtx s) (noNmi : featureAt s.regs .FEAT_NMI = false)
    (noTme : featureAt s.regs .FEAT_TME = false) :
    ∃ (selected : SailM Bool) (before : State),
      PendingArm s selected ∧ Same s before ∧ TakePendingInterrupts req s = selected before := by
  have a64 : ∀ t, Same s t → Keeps (UsingAArch32 ()) t false := by
    intro t same
    have query := usingAArch32_false t (same.1 ▸ user.aarch64)
      (by rw [same.1, user.aa64el0]; rfl)
    exact ⟨t, query, rfl, rfl, rfl, rfl⟩
  have tme : ∀ t, Same s t → Keeps (HaveTME ()) t false := by
    intro t same
    have query := isFeatureImplemented_query .FEAT_TME t
    rw [show featureAt t.regs .FEAT_TME = false from same.1 ▸ noTme] at query
    exact ⟨t, query, rfl, rfl, rfl, rfl⟩
  have virtual : ∀ t mask, Same s t → ∃ v, Keeps (AArch64_PendingUnmaskedVirtualInterrupts mask) t v
    ∧
      ((v.1 = true → VirtualGuard s _get_HCR_EL2_Type_AMO) ∧
       (v.2.1 = true → VirtualGuard s _get_HCR_EL2_Type_IMO) ∧
       (v.2.2 = true → VirtualGuard s _get_HCR_EL2_Type_FMO)) := by
    intro t mask same
    obtain ⟨v, out, result, frame, se, irq, fiq⟩ :=
      virtualSurveyGuards t mask (same.1 ▸ user.el0) (same.1 ▸ user.noAArch32Above.2.2) (same.1 ▸
        noNmi)
    have el2 := hAH.el2Enabled_congr s t same.1 user.noAArch32Above.2.2
    exact ⟨v, ⟨out, result, frame.1, frame.2.1, frame.2.2.1, frame.2.2.2⟩,
      fun h => by unfold VirtualGuard; simpa only [same.1, el2] using se h,
      fun h => by unfold VirtualGuard; simpa only [same.1, el2] using irq h,
      fun h => by unfold VirtualGuard; simpa only [same.1, el2] using fiq h⟩
  have physical : ∀ t mask, Same s t → ∃ v, Keeps (AArch64_PendingUnmaskedPhysicalInterrupts mask) t
    v ∧
      v.1 = false := by
    intro t mask same
    obtain ⟨v, kept⟩ := hIH.keeps_of_rframe
      (hIH.pendPhys_rframe s user.el0 user.noAArch32Above user.aa64el0 mask) t same
    have surveyRun := kept
    obtain ⟨out, result, _⟩ := surveyRun
    exact ⟨v, kept, physicalSurveyNoSError mask t v out result⟩
  suffices H : LeadFrom s (TakePendingInterrupts req) s (PendingArm s) from H (same_refl' s)
  unfold TakePendingInterrupts
  repeat (refine leadFrom_bind (fun _ => draw_keeps _ _) fun _ _ => ?_)
  refine leadFrom_bindv (fun e => a64 _ e) fun _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
  refine leadFrom_bindGuard (fun e => virtual _ _ e) fun v _ ⟨se, irq, fiq⟩ => ?_
  repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
  refine leadFrom_bindGuard (fun e => physical _ _ e) fun p _ noSE => ?_
  have vse := fun h => se (filter_true req.take_vSE v.1 h)
  have virq := fun h => irq (filter_true req.take_vIRQ v.2.1 h)
  have vfiq := fun h => fiq (filter_true req.take_vFIQ v.2.2 h)
  simp only [noSE, ite_self, Bool.false_or]
  generalize (if (!req.take_FIQ) = true then false else p.2.snd) = FIQ
  generalize (if (!req.take_IRQ) = true then false else p.2.fst) = IRQ
  generalize (if (!req.take_vSE) = true then false else v.fst) = vSE at vse ⊢
  generalize (if (!req.take_vFIQ) = true then false else v.2.snd) = vFIQ at vfiq ⊢
  generalize (if (!req.take_vIRQ) = true then false else v.2.fst) = vIRQ at virq ⊢
  cases FIQ <;> cases IRQ <;> cases vSE <;> cases vFIQ <;> cases vIRQ <;>
    simp only [Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, ite_true, ite_false,
      Bool.false_eq_true, pure_bind, bind_assoc]
  all_goals first
    | exact leadFrom_refl .quiet
    | (refine leadFrom_bindv (fun e => tme _ e) fun _ => ?_
       simp only [ite_true, ite_false, Bool.false_eq_true, pure_bind, bind_assoc]
       exact leadFrom_refl (by first
         | exact .physicalIrq
         | exact .physicalFiq
         | exact .virtualIrq (virq rfl)
         | exact .virtualFiq (vfiq rfl)
         | exact .virtualSError (vse rfl)))



private theorem haltedAt_of_off' {s : State} (h : Debug.Off s) : haltedAt s.regs = false := by
  obtain ⟨w, hw, -, -, hst⟩ := h.noHalt.edscr
  obtain ⟨t, hrun, -⟩ := hw s ⟨rfl, rfl, rfl, rfl⟩
  simp only [EDSCR_read, bind, EStateM.bind, pure, EStateM.pure, PreSail.readReg_apply] at hrun
  injection hrun with hw' _
  subst hw'
  have e1 : Register._EDSCR.get s.regs = s.regs.bank_BitVec_32 Bank_BitVec_32._EDSCR := rfl
  have e2 : Register.MDCCSR_EL0.get s.regs = s.regs.bank_BitVec_64 Bank_BitVec_64.MDCCSR_EL0 := rfl
  rw [e1, e2] at hst
  unfold haltedAt
  rw [e1, e2]
  rcases hst with hst | hst <;> simp [hst]

private theorem catchQuiet_of_off' (s t : State) (off : Debug.Off s) (same : Drive.Same s t) :
    CatchQuiet t := by
  obtain ⟨u, hu, _⟩ := off.noHalt.edeccr t same
  obtain ⟨v, hv, _⟩ := hDC.edeccr_answers t t ⟨rfl, rfl, rfl, rfl⟩
  have hz := (EStateM.Result.ok.inj (hv.symm.trans hu)).1
  change (t.regs.bank_BitVec_64 .OSECCR_EL1).extractLsb' 0 32 = 0#32
  exact hz

private theorem exceptionEntry_ctx_of_available' (s before : State) (same : Drive.Same s before)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (target : BitVec 2) (levelNotZero : target ≠ EL0) (available : haveEL s.regs target = true)
    (targetEnabled : target = EL2 → (el2Enabled s).1 = true) :
    Iesb.EntryCtx target before := by
  have enabled (targetIs2 : target = EL2) : (el2Enabled before).1 = true :=
    (hAH.el2Enabled_congr s before same.1 user.noAArch32Above.2.2).trans
      (targetEnabled targetIs2)
  have no32 : noAArch32Above before.regs := same.1 ▸ user.noAArch32Above
  refine ⟨?_, ?_, ?_, levelNotZero, same.1 ▸ user.aarch64, ?_, ?_, ?_⟩
  · change HaveEL target before = .ok true before
    rw [IsaWitness.Std.Regime.haveEL_run, same.1, available]
  · have frame := hTF.elUsing_frame target before
    refine ⟨(elUsing target before).2, ?_, frame.1, frame.2.1, frame.2.2.2.2.2.2, frame.2.2.1⟩
    rw [elUsing_run _ _ levelNotZero, elUsing_false _ _ no32 levelNotZero]
  · rw [same.1, user.el0]
    exact Nat.zero_le _
  · change Halted () before = .ok false before
    rw [IsaWitness.Std.halted_run, same.1, halted]
  · exact Or.inl (by
      unfold HaveTME
      simpa only [show featureAt before.regs .FEAT_TME = false from same.1 ▸ noTme]
        using isFeatureImplemented_query .FEAT_TME before)
  · obtain ⟨value, final, ran⟩ :=
      hEC.securityAtEL_noRme_ok target before (same.1 ▸ noRme) no32 enabled
    have frame := Iesb.securityAt_frame target before
    rw [ran] at frame
    simp only [IsaWitness.Std.Kit.Core.ObservationFrame.stateOf] at frame
    exact ⟨value, final, ran, congrArg (·.1) frame, congrArg (·.2.1) frame,
      congrArg (·.2.2.1) frame, congrArg (·.2.2.2) frame⟩

private theorem exceptionEntry_ctx_of_halted' (s before : State) (same : Drive.Same s before)
    (user : Debug.UserCtx s) (halted : haltedAt s.regs = false)
    (noRme : featureAt s.regs .FEAT_RME = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (target : BitVec 2) (targetLevels : target = EL1 ∨ target = EL2)
    (targetEnabled : target = EL2 → (el2Enabled s).1 = true) :
    Iesb.EntryCtx target before := by
  apply exceptionEntry_ctx_of_available' s before same user halted noRme noTme target ?_ ?_
    targetEnabled
  · rcases targetLevels with level | level <;> rw [level] <;> decide
  · rcases targetLevels with level | level
    · rw [level]; rfl
    · rw [level]; exact el2Enabled_haveEL s (targetEnabled level)

private theorem ordinaryInterruptRoute_agrees' (kind : Exception) (virtual esb : Bool)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError) :
    ordinaryInterruptRoute kind virtual esb AArch64_TakeException =
      ordinaryInterruptCaller kind virtual esb := by
  rcases supported with rfl | rfl | rfl <;> cases virtual <;>
    simp only [ordinaryInterruptRoute, ordinaryInterruptCaller, Bool.false_eq_true, ite_false,
      ite_true, physicalIRQRoute, virtualIRQRoute, physicalFIQRoute, virtualFIQRoute,
      physicalSErrorRoute, virtualSErrorRoute, AArch64_TakePhysicalIRQException,
      AArch64_TakeVirtualIRQException, AArch64_TakePhysicalFIQException,
      AArch64_TakeVirtualFIQException, AArch64_TakePhysicalSErrorException,
      AArch64_TakeVirtualSErrorException]

private theorem selectedInterrupt_receipt
    (s before entry : State) (req : InterruptReq) (kind : Exception) (virtual : Bool)
    (el : BitVec 2) (rec : ExceptionRecord) (off : Int)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError)
    (hCfg : EntryLivenessConfig before.regs) (hEl0 : before.regs.PSTATE.EL = EL0)
    (hSameB : Drive.Same s before)
    (hChosen : TakePendingInterrupts req s =
      (ordinaryInterruptCaller kind virtual req.iesb_req >>= fun _ => pure true) before)
    (hRoute : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      ordinaryInterruptRoute kind virtual req.iesb_req next before =
        next el rec before.regs._PC off entry)
    (hCtx : Iesb.EntryCtx el entry) (hQuiet : CatchQuiet entry)
    (hEdscr : (Register._EDSCR.get entry.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) :
    ∃ t,
      TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt Iesb.entrySub el rec s.regs._PC off entry t ∧
      (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)) := by
  obtain ⟨t, hOrdTaken⟩ :=
    hIR.ordinaryInterrupt_taken kind virtual req.iesb_req supported before entry el rec
      before.regs._PC off hCfg hEl0 hRoute hCtx hQuiet
  have hOrd : ordinaryInterruptCaller kind virtual req.iesb_req before =
      AArch64_TakeException el rec before.regs._PC off entry := by
    rw [← ordinaryInterruptRoute_agrees' kind virtual req.iesb_req supported]
    exact hRoute AArch64_TakeException
  have hTaken : AArch64_TakeException el rec before.regs._PC off entry =
      .error (.User (.Error_ExceptionTaken ())) t := by
    rwa [hOrd] at hOrdTaken
  have hObs := (hEO.takeException_observed el rec before.regs._PC off entry hCtx hQuiet).2
    (.Error_ExceptionTaken ()) t hTaken
  have hPcB : before.regs._PC = s.regs._PC := congrArg Regs._PC hSameB.1
  have hRec : Iesb.Receipt Iesb.entrySub el rec s.regs._PC off entry t := by
    have hr := hObs.2; rwa [hPcB] at hr
  have hElT : t.regs.PSTATE.EL = el := by
    obtain ⟨q, d, _, _, _, hps, _, _, _, _, _⟩ := hRec
    simp only [hps, entryPState, apply_ite ProcState.EL, ite_self]
  have hEdscrT := takeException_preserves_edscrOk el hCtx.el_ne0 rec before.regs._PC off entry t
    hCtx hQuiet hEdscr hTaken
  exact ⟨t, by simp only [hChosen, bind, EStateM.bind, hOrd, hTaken], hElT, hRec, hEdscrT⟩

private theorem el_cases' (el : BitVec 2) (h : el ≠ 0#2) :
    el = 1#2 ∨ el = 2#2 ∨ el = 3#2 := by
  have : el = 0#2 ∨ el = 1#2 ∨ el = 2#2 ∨ el = 3#2 := by revert el; decide
  rcases this with rfl | h1
  · exact (h rfl).elim
  · exact h1

private theorem userCtx_congr' {s t : IsaWitness.Std.State} (u : Debug.UserCtx s)
    (h : t.regs = s.regs) : Debug.UserCtx t :=
  ⟨h ▸ u.el0, h ▸ u.aarch64, h ▸ u.noAArch32Above, h ▸ u.securityEncoding,
   h ▸ u.aa64el0, h ▸ u.pmuCounters⟩

/-- Complete 6-arm transported `TakePendingInterrupts` outcome (pure Arch). -/
public theorem takePendingInterrupts_transported_arch (s : IsaWitness.Std.State)
    (req : InterruptReq)
    (user0 : Debug.UserCtx s) (off0 : Debug.Off s)
    (entryConfig : EntryLivenessConfig s.regs)
    (noNmi : featureAt s.regs .FEAT_NMI = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (ras : featureAt s.regs .FEAT_RAS = true)
    (hEdscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) :
    (∃ t, TakePendingInterrupts req s = .ok false t ∧ Drive.Same s t) ∨
    (∃ (t : IsaWitness.Std.State) (el : BitVec 2) (rec : ExceptionRecord) (off : Int),
      TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t ∧
      (rec.exceptype = .Exception_IRQ ∨ rec.exceptype = .Exception_FIQ ∨
        rec.exceptype = .Exception_SError) ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC off s t ∧
      Exception.reportsFar rec.exceptype = false ∧
      (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) := by
  have noRme : featureAt s.regs .FEAT_RME = false := entryConfig.2.2.2.2.1
  obtain ⟨action, before, arm, same, result⟩ :=
    guardedInterruptHook s req user0 noNmi noTme
  have user := userCtx_congr' user0 same.1
  have halted : haltedAt before.regs = false := same.1 ▸ haltedAt_of_off' off0
  have ns : featureAt before.regs .FEAT_RME = false := same.1 ▸ noRme
  have tme : featureAt before.regs .FEAT_TME = false := same.1 ▸ noTme
  have beforeCfg : EntryLivenessConfig before.regs := same.1 ▸ entryConfig
  have beforeQuiet := catchQuiet_of_off' s before off0 same
  have guard {route : BitVec 64 → BitVec 1} (h : VirtualGuard s route) :
      VirtualGuard before route := by
    unfold VirtualGuard at *
    have e2 := hAH.el2Enabled_congr s before same.1 user0.noAArch32Above.2.2
    exact ⟨e2.trans h.1, by simpa only [same.1] using h.2.1, by simpa only [same.1] using h.2.2⟩
  have plainCtx {entry : State} {el : BitVec 2} (frame : Drive.Same before entry)
      (target : InterruptTarget entry el) : Iesb.EntryCtx el entry := by
    rcases target with ⟨higher, available, enabled⟩
    exact exceptionEntry_ctx_of_available' entry entry (same_refl' entry)
      (userCtx_congr' user frame.1) (frame.1 ▸ halted) (frame.1 ▸ ns) (frame.1 ▸ tme)
      el higher available enabled
  have plainQuiet {entry : State} (frame : Drive.Same before entry) : CatchQuiet entry := by
    unfold CatchQuiet at *; simpa only [frame.1] using beforeQuiet
  have firstLevel (entry : State) : InterruptTarget entry EL1 :=
    ⟨by decide, rfl, fun equal => by cases equal⟩
  have transportSame {el : BitVec 2} (hel : el ≠ 0#2) {rec : ExceptionRecord} {off : Int}
      {entry t : State} (hSameE : Drive.Same s entry)
      (hRec : Iesb.Receipt Iesb.entrySub el rec s.regs._PC off entry t) :
      Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC off s t :=
    receipt_transport_same el hel rec s.regs._PC off s entry t user0.aarch64 hSameE hRec
  cases arm with
  | quiet =>
    exact Or.inl ⟨before, by rw [result]; rfl, same⟩
  | physicalIrq =>
    obtain ⟨entry, el, rec, hKind, frame, target, route⟩ :=
      physicalIRQCut before user.el0 user.noAArch32Above.2.2
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame target
    obtain ⟨t, hTaken, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_IRQ false el rec 0x80 (.inl rfl)
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact
          hEdscr)
    exact Or.inr ⟨t, el, rec, 0x80, hTaken, .inl hKind,
      el_cases' el target.1, hElT, transportSame target.1 hSameE hRec, by rw [hKind]; rfl, hEdscrT⟩
  | physicalFiq =>
    obtain ⟨entry, el, rec, hKind, frame, target, route⟩ :=
      physicalFIQCut before user.el0 user.noAArch32Above.2.2
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame target
    obtain ⟨t, hTaken, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_FIQ false el rec 0x100 (.inr (.inl
        rfl))
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact
          hEdscr)
    exact Or.inr ⟨t, el, rec, 0x100, hTaken, .inr (.inl hKind),
      el_cases' el target.1, hElT, transportSame target.1 hSameE hRec, by rw [hKind]; rfl, hEdscrT⟩
  | virtualIrq enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, hKind, frame, route⟩ := virtualIRQCut before user.el0 e2 tge routed
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame (firstLevel entry)
    obtain ⟨t, hTaken, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_IRQ true EL1 rec 0x80 (.inl rfl)
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact
          hEdscr)
    exact Or.inr ⟨t, EL1, rec, 0x80, hTaken, .inl hKind,
      .inl rfl, hElT, transportSame (by decide) hSameE hRec, by rw [hKind]; rfl, hEdscrT⟩
  | virtualFiq enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, hKind, frame, route⟩ := virtualFIQCut before user.el0 e2 tge routed
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame (firstLevel entry)
    obtain ⟨t, hTaken, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_FIQ true EL1 rec 0x100 (.inr (.inl
        rfl))
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact
          hEdscr)
    exact Or.inr ⟨t, EL1, rec, 0x100, hTaken, .inr (.inl hKind),
      .inl rfl, hElT, transportSame (by decide) hSameE hRec, by rw [hKind]; rfl, hEdscrT⟩
  | virtualSError enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, hKind, regs, hMemB, hTagsB, route⟩ :=
      virtualSErrorCut_mem before user.el0 user.noAArch32Above (same.1 ▸ ras) e2 tge routed
    have hRegsS : entry.regs =
        Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1)
          s.regs := by
      rw [regs, same.1]
    have hMemS : entry.mem = s.mem := hMemB.trans same.2.1
    have hTagsS : entry.tags = s.tags := hTagsB.trans same.2.2.1
    have entryUser : Debug.UserCtx entry := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [regs]
      · exact user.el0
      · exact user.aarch64
      · exact user.noAArch32Above
      · exact user.securityEncoding
      · exact user.aa64el0
      · exact user.pmuCounters
    have entryQuiet : CatchQuiet entry := by
      unfold CatchQuiet at *; rw [regs]; exact beforeQuiet
    have hCtx := exceptionEntry_ctx_of_halted' entry entry (same_refl' entry) entryUser
      (by rw [regs]; exact halted) (by rw [regs]; exact ns) (by rw [regs]; exact tme)
      EL1 (.inl rfl) (fun equal => by cases equal)
    have hEdscrE : (Register._EDSCR.get entry.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))
      := by
      rw [hRegsS]; exact hEdscr
    obtain ⟨t, hTaken, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_SError true EL1 rec 0x180 (.inr (.inr
        rfl))
        beforeCfg user.el0 same result route hCtx entryQuiet hEdscrE
    have hRecS := receipt_transport_el1_hcr rec s.regs._PC 0x180 s entry t
      user0.el0 user0.aarch64 user0.noAArch32Above entryConfig.2.1 noNmi user0.aa64el0
      hRegsS hMemS hTagsS hRec
    exact Or.inr ⟨t, EL1, rec, 0x180, hTaken, .inr (.inr hKind),
      .inl rfl, hElT, hRecS, by rw [hKind]; rfl, hEdscrT⟩

private theorem selectedInterrupt_cut
    (s before entry : State) (req : InterruptReq) (kind : Exception) (virtual : Bool)
    (el : BitVec 2) (rec : ExceptionRecord) (off : Int)
    (supported : kind = .Exception_IRQ ∨ kind = .Exception_FIQ ∨ kind = .Exception_SError)
    (hChosen : TakePendingInterrupts req s =
      (ordinaryInterruptCaller kind virtual req.iesb_req >>= fun _ => pure true) before)
    (hRoute : ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
      ordinaryInterruptRoute kind virtual req.iesb_req next before = next el rec before.regs._PC
          off entry)
    (hCtx : Iesb.EntryCtx el entry) (hQuiet : CatchQuiet entry)
    {t : State} {ex : exception}
    (hr : TakePendingInterrupts req s = .error (.User ex) t)
    (pc : before.regs._PC = s.regs._PC)
    (frame : entry.regs = s.regs ∨
      ∃ hcr, entry.regs = Register.HCR_EL2.set hcr s.regs)
    (events : entry.events = s.events) :
    ∃ (entry : IsaWitness.Std.State) (el : BitVec 2) (rec : ExceptionRecord) (off : Int),
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec s.regs._PC off entry = .error (.User ex) t ∧
      (entry.regs = s.regs ∨ ∃ hcr, entry.regs = Register.HCR_EL2.set hcr s.regs) ∧
      entry.events = s.events := by
  have hOrd : ordinaryInterruptCaller kind virtual req.iesb_req before =
      AArch64_TakeException el rec before.regs._PC off entry := by
    rw [← ordinaryInterruptRoute_agrees' kind virtual req.iesb_req supported]
    exact hRoute AArch64_TakeException
  simp only [hChosen, bind, EStateM.bind, hOrd] at hr
  cases hx : AArch64_TakeException el rec before.regs._PC off entry with
  | ok => rw [hx] at hr; cases hr
  | error e u =>
    rw [hx] at hr
    cases hr
    rw [pc] at hx
    exact ⟨entry, el, rec, off, hCtx, hQuiet, hx, frame, events⟩

/-- Expose the actual exception entry, including the virtual SError HCR write. -/
public theorem takePending_frame {s t : IsaWitness.Std.State} {req : InterruptReq}
    {ex : exception}
    (user0 : Debug.UserCtx s) (off0 : Debug.Off s)
    (entryConfig : EntryLivenessConfig s.regs)
    (noNmi : featureAt s.regs .FEAT_NMI = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (ras : featureAt s.regs .FEAT_RAS = true)
    (hr : TakePendingInterrupts req s = .error (.User ex) t) :
    ∃ (entry : IsaWitness.Std.State) (el : BitVec 2) (rec : ExceptionRecord) (off : Int),
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec s.regs._PC off entry = .error (.User ex) t ∧
      (entry.regs = s.regs ∨ ∃ hcr, entry.regs = Register.HCR_EL2.set hcr s.regs) ∧
      entry.events = s.events := by
  have noRme : featureAt s.regs .FEAT_RME = false := entryConfig.2.2.2.2.1
  obtain ⟨action, before, arm, same, result⟩ :=
    guardedInterruptHook s req user0 noNmi noTme
  have user := userCtx_congr' user0 same.1
  have halted : haltedAt before.regs = false := same.1 ▸ haltedAt_of_off' off0
  have ns : featureAt before.regs .FEAT_RME = false := same.1 ▸ noRme
  have tme : featureAt before.regs .FEAT_TME = false := same.1 ▸ noTme
  have beforeQuiet := catchQuiet_of_off' s before off0 same
  have guard {route : BitVec 64 → BitVec 1} (h : VirtualGuard s route) :
      VirtualGuard before route := by
    unfold VirtualGuard at *
    have e2 := hAH.el2Enabled_congr s before same.1 user0.noAArch32Above.2.2
    exact ⟨e2.trans h.1, by simpa only [same.1] using h.2.1, by simpa only [same.1] using h.2.2⟩
  have plainCtx {entry : State} {el : BitVec 2} (frame : Drive.Same before entry)
      (target : InterruptTarget entry el) : Iesb.EntryCtx el entry := by
    rcases target with ⟨higher, available, enabled⟩
    exact exceptionEntry_ctx_of_available' entry entry (same_refl' entry)
      (userCtx_congr' user frame.1) (frame.1 ▸ halted) (frame.1 ▸ ns) (frame.1 ▸ tme)
      el higher available enabled
  have plainQuiet {entry : State} (frame : Drive.Same before entry) : CatchQuiet entry := by
    unfold CatchQuiet at *; simpa only [frame.1] using beforeQuiet
  have firstLevel (entry : State) : InterruptTarget entry EL1 :=
    ⟨by decide, rfl, fun equal => by cases equal⟩
  cases arm with
  | quiet =>
    rw [result] at hr; cases hr
  | physicalIrq =>
    obtain ⟨entry, el, rec, _, frame, target, route⟩ := physicalIRQCut before user.el0
        user.noAArch32Above.2.2
    have hCtx := plainCtx frame target
    exact selectedInterrupt_cut s before entry req .Exception_IRQ false el rec 0x80
        (.inl rfl)
      result route hCtx (plainQuiet frame) hr (by rw [same.1])
      (.inl (frame.1.trans same.1)) (frame.2.2.2.trans same.2.2.2)
  | physicalFiq =>
    obtain ⟨entry, el, rec, _, frame, target, route⟩ := physicalFIQCut before user.el0
        user.noAArch32Above.2.2
    have hCtx := plainCtx frame target
    exact selectedInterrupt_cut s before entry req .Exception_FIQ false el rec 0x100
        (.inr (.inl rfl))
      result route hCtx (plainQuiet frame) hr (by rw [same.1])
      (.inl (frame.1.trans same.1)) (frame.2.2.2.trans same.2.2.2)
  | virtualIrq enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, _, frame, route⟩ := virtualIRQCut before user.el0 e2 tge routed
    have hCtx := plainCtx frame (firstLevel entry)
    exact selectedInterrupt_cut s before entry req .Exception_IRQ true EL1 rec 0x80
        (.inl rfl)
      result route hCtx (plainQuiet frame) hr (by rw [same.1])
      (.inl (frame.1.trans same.1)) (frame.2.2.2.trans same.2.2.2)
  | virtualFiq enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, _, frame, route⟩ := virtualFIQCut before user.el0 e2 tge routed
    have hCtx := plainCtx frame (firstLevel entry)
    exact selectedInterrupt_cut s before entry req .Exception_FIQ true EL1 rec 0x100
        (.inr (.inl rfl))
      result route hCtx (plainQuiet frame) hr (by rw [same.1])
      (.inl (frame.1.trans same.1)) (frame.2.2.2.trans same.2.2.2)
  | virtualSError enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, _, regs, _, _, logged, route⟩ :=
      virtualSErrorCut_frame before user.el0 user.noAArch32Above (same.1 ▸ ras) e2 tge routed
    have entryUser : Debug.UserCtx entry := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [regs]
      · exact user.el0
      · exact user.aarch64
      · exact user.noAArch32Above
      · exact user.securityEncoding
      · exact user.aa64el0
      · exact user.pmuCounters
    have entryQuiet : CatchQuiet entry := by
      unfold CatchQuiet at *; rw [regs]; exact beforeQuiet
    have hCtx := exceptionEntry_ctx_of_halted' entry entry (same_refl' entry) entryUser
      (by rw [regs]; exact halted) (by rw [regs]; exact ns) (by rw [regs]; exact tme)
      EL1 (.inl rfl) (fun equal => by cases equal)
    exact selectedInterrupt_cut s before entry req .Exception_SError true EL1 rec 0x180
        (.inr (.inr rfl))
      result route hCtx entryQuiet hr (by rw [same.1])
      (.inr ⟨_, by rw [regs, same.1]⟩) (logged.trans same.2.2.2)


public theorem takePending_cut {s t : IsaWitness.Std.State} {req : InterruptReq}
    {ex : exception}
    (user0 : Debug.UserCtx s) (off0 : Debug.Off s)
    (entryConfig : EntryLivenessConfig s.regs)
    (noNmi : featureAt s.regs .FEAT_NMI = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (ras : featureAt s.regs .FEAT_RAS = true)
    (hr : TakePendingInterrupts req s = .error (.User ex) t) :
    ∃ (entry : IsaWitness.Std.State) (el : BitVec 2) (rec : ExceptionRecord) (off : Int),
      Iesb.EntryCtx el entry ∧ CatchQuiet entry ∧
      AArch64_TakeException el rec s.regs._PC off entry = .error (.User ex) t ∧
      entry.regs._Z = s.regs._Z ∧ entry.events = s.events := by
  obtain ⟨entry, el, rec, off, ctx, quiet, take, frame, log⟩ :=
    takePending_frame user0 off0 entryConfig noNmi noTme ras hr
  refine ⟨entry, el, rec, off, ctx, quiet, take, ?_, log⟩
  rcases frame with same | ⟨_, same⟩ <;> rw [same] <;> rfl

/-- Every taken interrupt preserves the event log, including the HCR update on virtual SError. -/
public theorem takePending_events {s t : IsaWitness.Std.State} {req : InterruptReq}
    {ex : exception}
    (logEntry : ∀ el rec ret off u v, Iesb.EntryCtx el u → CatchQuiet u → ∀ e,
      AArch64_TakeException el rec ret off u = .error (.User e) v → v.events = u.events)
    (user0 : Debug.UserCtx s) (off0 : Debug.Off s)
    (entryConfig : EntryLivenessConfig s.regs)
    (noNmi : featureAt s.regs .FEAT_NMI = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (ras : featureAt s.regs .FEAT_RAS = true)
    (hr : TakePendingInterrupts req s = .error (.User ex) t) : t.events = s.events := by
  obtain ⟨entry, el, rec, off, ctx, quiet, run, _, events⟩ :=
    takePending_cut user0 off0 entryConfig noNmi noTme ras hr
  exact (logEntry el rec _ off entry t ctx quiet ex run).trans events

end IsaWitness.ModelIface.Arch.S3Interrupt
end

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hAH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
variable [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [hIH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
variable [hIR : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
variable [hEO : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
variable [hEC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
variable [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
variable [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace IsaWitness.ModelIface.Arch.S3Interrupt

/-- Preserve the vector offset for each interrupt class. -/
public theorem takePendingVector81 (s : IsaWitness.Std.State)
    (req : InterruptReq)
    (user0 : Debug.UserCtx s) (off0 : Debug.Off s)
    (entryConfig : EntryLivenessConfig s.regs)
    (noNmi : featureAt s.regs .FEAT_NMI = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (ras : featureAt s.regs .FEAT_RAS = true)
    (hEdscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) :
    (∃ t, TakePendingInterrupts req s = .ok false t ∧ Drive.Same s t) ∨
    (∃ (t : IsaWitness.Std.State) (el : BitVec 2) (rec : ExceptionRecord) (off : Int),
      TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t ∧
      ((rec.exceptype = .Exception_IRQ ∧ off = 0x80) ∨
        (rec.exceptype = .Exception_FIQ ∧ off = 0x100) ∨
        (rec.exceptype = .Exception_SError ∧ off = 0x180)) ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧
      t.regs.PSTATE.EL = el ∧
      Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC off s t ∧
      Exception.reportsFar rec.exceptype = false ∧
      (Register._EDSCR.get t.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))) := by
  have noRme : featureAt s.regs .FEAT_RME = false := entryConfig.2.2.2.2.1
  obtain ⟨action, before, arm, same, result⟩ :=
    guardedInterruptHook s req user0 noNmi noTme
  have user := userCtx_congr' user0 same.1
  have halted : haltedAt before.regs = false := same.1 ▸ haltedAt_of_off' off0
  have ns : featureAt before.regs .FEAT_RME = false := same.1 ▸ noRme
  have tme : featureAt before.regs .FEAT_TME = false := same.1 ▸ noTme
  have beforeCfg : EntryLivenessConfig before.regs := same.1 ▸ entryConfig
  have beforeQuiet := catchQuiet_of_off' s before off0 same
  have guard {route : BitVec 64 → BitVec 1} (h : VirtualGuard s route) :
      VirtualGuard before route := by
    unfold VirtualGuard at *
    have e2 := hAH.el2Enabled_congr s before same.1 user0.noAArch32Above.2.2
    exact ⟨e2.trans h.1, by simpa only [same.1] using h.2.1, by simpa only [same.1] using h.2.2⟩
  have plainCtx {entry : State} {el : BitVec 2} (frame : Drive.Same before entry)
      (target : InterruptTarget entry el) : Iesb.EntryCtx el entry := by
    rcases target with ⟨higher, available, enabled⟩
    exact exceptionEntry_ctx_of_available' entry entry (same_refl' entry)
      (userCtx_congr' user frame.1) (frame.1 ▸ halted) (frame.1 ▸ ns) (frame.1 ▸ tme)
      el higher available enabled
  have plainQuiet {entry : State} (frame : Drive.Same before entry) : CatchQuiet entry := by
    unfold CatchQuiet at *; simpa only [frame.1] using beforeQuiet
  have firstLevel (entry : State) : InterruptTarget entry EL1 :=
    ⟨by decide, rfl, fun equal => by cases equal⟩
  have transportSame {el : BitVec 2} (hel : el ≠ 0#2) {rec : ExceptionRecord} {off : Int}
      {entry t : State} (hSameE : Drive.Same s entry)
      (hRec : Iesb.Receipt Iesb.entrySub el rec s.regs._PC off entry t) :
      Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC off s t :=
    receipt_transport_same el hel rec s.regs._PC off s entry t user0.aarch64 hSameE hRec
  cases arm with
  | quiet =>
    exact Or.inl ⟨before, by rw [result]; rfl, same⟩
  | physicalIrq =>
    obtain ⟨entry, el, rec, hKind, frame, target, route⟩ :=
      physicalIRQCut before user.el0 user.noAArch32Above.2.2
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame target
    obtain ⟨t, hTaken, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_IRQ false el rec 0x80 (.inl rfl)
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact
          hEdscr)
    exact Or.inr ⟨t, el, rec, 0x80, hTaken, .inl ⟨hKind,rfl⟩,
      el_cases' el target.1, hElT, transportSame target.1 hSameE hRec, by rw [hKind]; rfl, hEdscrT⟩
  | physicalFiq =>
    obtain ⟨entry, el, rec, hKind, frame, target, route⟩ :=
      physicalFIQCut before user.el0 user.noAArch32Above.2.2
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame target
    obtain ⟨t, hTaken, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_FIQ false el rec 0x100 (.inr (.inl
        rfl))
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact
          hEdscr)
    exact Or.inr ⟨t, el, rec, 0x100, hTaken, .inr (.inl ⟨hKind,rfl⟩),
      el_cases' el target.1, hElT, transportSame target.1 hSameE hRec, by rw [hKind]; rfl, hEdscrT⟩
  | virtualIrq enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, hKind, frame, route⟩ := virtualIRQCut before user.el0 e2 tge routed
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame (firstLevel entry)
    obtain ⟨t, hTaken, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_IRQ true EL1 rec 0x80 (.inl rfl)
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact
          hEdscr)
    exact Or.inr ⟨t, EL1, rec, 0x80, hTaken, .inl ⟨hKind,rfl⟩,
      .inl rfl, hElT, transportSame (by decide) hSameE hRec, by rw [hKind]; rfl, hEdscrT⟩
  | virtualFiq enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, hKind, frame, route⟩ := virtualFIQCut before user.el0 e2 tge routed
    have hSameE : Drive.Same s entry := same_trans' same frame
    have hCtx := plainCtx frame (firstLevel entry)
    obtain ⟨t, hTaken, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_FIQ true EL1 rec 0x100 (.inr (.inl
        rfl))
        beforeCfg user.el0 same result route hCtx (plainQuiet frame) (by rw [hSameE.1]; exact
          hEdscr)
    exact Or.inr ⟨t, EL1, rec, 0x100, hTaken, .inr (.inl ⟨hKind,rfl⟩),
      .inl rfl, hElT, transportSame (by decide) hSameE hRec, by rw [hKind]; rfl, hEdscrT⟩
  | virtualSError enabled =>
    obtain ⟨e2, tge, routed⟩ := guard enabled
    obtain ⟨entry, rec, hKind, regs, hMemB, hTagsB, route⟩ :=
      virtualSErrorCut_mem before user.el0 user.noAArch32Above (same.1 ▸ ras) e2 tge routed
    have hRegsS : entry.regs =
        Register.HCR_EL2.set (Sail.BitVec.updateSubrange (Register.HCR_EL2.get s.regs) 8 8 0#1)
          s.regs := by
      rw [regs, same.1]
    have hMemS : entry.mem = s.mem := hMemB.trans same.2.1
    have hTagsS : entry.tags = s.tags := hTagsB.trans same.2.2.1
    have entryUser : Debug.UserCtx entry := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [regs]
      · exact user.el0
      · exact user.aarch64
      · exact user.noAArch32Above
      · exact user.securityEncoding
      · exact user.aa64el0
      · exact user.pmuCounters
    have entryQuiet : CatchQuiet entry := by
      unfold CatchQuiet at *; rw [regs]; exact beforeQuiet
    have hCtx := exceptionEntry_ctx_of_halted' entry entry (same_refl' entry) entryUser
      (by rw [regs]; exact halted) (by rw [regs]; exact ns) (by rw [regs]; exact tme)
      EL1 (.inl rfl) (fun equal => by cases equal)
    have hEdscrE : (Register._EDSCR.get entry.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6))
      := by
      rw [hRegsS]; exact hEdscr
    obtain ⟨t, hTaken, hElT, hRec, hEdscrT⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_SError true EL1 rec 0x180 (.inr (.inr
        rfl))
        beforeCfg user.el0 same result route hCtx entryQuiet hEdscrE
    have hRecS := receipt_transport_el1_hcr rec s.regs._PC 0x180 s entry t
      user0.el0 user0.aarch64 user0.noAArch32Above entryConfig.2.1 noNmi user0.aa64el0
      hRegsS hMemS hTagsS hRec
    exact Or.inr ⟨t, EL1, rec, 0x180, hTaken, .inr (.inr ⟨hKind,rfl⟩),
      .inl rfl, hElT, hRecS, by rw [hKind]; rfl, hEdscrT⟩

end IsaWitness.ModelIface.Arch.S3Interrupt
end

/-! ### Route-quiet poll keeps HCR_EL2 (surge E1', boss 10:58Z, D1486 append)

Under the routing half of QuietPend (`TGE = 1 ∨ AMO = IMO = FMO = 0`) no virtual interrupt arm is
selectable (each needs `TGE = 0` and its route bit set), so a taken poll is a physical entry, whose
receipt footprint omits HCR_EL2. -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hAH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
variable [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [hIH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
variable [hIR : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
variable [hEO : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
variable [hEC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
variable [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
variable [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.ModelIface.Arch.S3Interrupt

omit hMF in
private theorem copy_bank64_ne_rq (l : Loc) (k : Bank_BitVec_64) (hne : l ≠ .bBitVec_64 k)
    (src dst : Regs) :
    (l.copy src dst).bank_BitVec_64 k = dst.bank_BitVec_64 k := by
  cases l with
  | bBitVec_64 j =>
    have hjk : j ≠ k := fun h => hne (congrArg Loc.bBitVec_64 h)
    simp [Loc.copy, hjk.symm]
  | field f => cases f <;> rfl
  | pstate p => cases p <;> rfl
  | _ => rfl

omit hMF in
private theorem restore_bank64_not_mem_rq (fp : Footprint) (k : Bank_BitVec_64)
    (hnot : Loc.bBitVec_64 k ∉ fp) (src dst : Regs) :
    (fp.restore src dst).bank_BitVec_64 k = dst.bank_BitVec_64 k := by
  induction fp generalizing dst with
  | nil => rfl
  | cons l ls ih =>
    have hne : l ≠ .bBitVec_64 k := fun h => hnot (by rw [h]; exact List.mem_cons_self ..)
    have hnot' : Loc.bBitVec_64 k ∉ ls := fun h => hnot (List.mem_cons_of_mem l h)
    change (Footprint.restore ls src (l.copy src dst)).bank_BitVec_64 k = dst.bank_BitVec_64 k
    rw [ih hnot' (l.copy src dst), copy_bank64_ne_rq l k hne src dst]

private theorem hcr_of_receipt_rq {el : BitVec 2} {rec : ExceptionRecord} {ret : BitVec 64}
    {off : Int} {s e t : State} (hel : el ≠ 0#2) (hsame : Drive.Same s e)
    (hRec : Iesb.Receipt Iesb.entrySub el rec ret off e t) :
    Register.HCR_EL2.get t.regs = Register.HCR_EL2.get s.regs := by
  obtain ⟨-, -, -, -, -, -, -, -, hres, -, -⟩ := hRec
  have hk : Loc.bBitVec_64 .HCR_EL2 ∉
      entryFootprint el (Iesb.entrySub.sve ++ Iesb.entrySub.brbe ++ Iesb.entrySub.spe) := by
    rcases el_cases' el hel with rfl | rfl | rfl <;> decide
  have h1 := restore_bank64_not_mem_rq _ .HCR_EL2 hk e.regs t.regs
  rw [hres] at h1
  show t.regs.bank_BitVec_64 .HCR_EL2 = s.regs.bank_BitVec_64 .HCR_EL2
  rw [← h1]
  simp only [hsame.1]

/-- **Route-quiet taken poll keeps HCR_EL2.** Under `TGE = 1 ∨ AMO = IMO = FMO = 0` at an EL0
user state, a poll that takes an interrupt leaves `HCR_EL2` unchanged (the virtual SError clear of
`HCR_EL2.VSE` is the only HCR write, and its arm is not selectable). -/
public theorem takePending_hcr_of_route (s : IsaWitness.Std.State) (req : InterruptReq)
    (user0 : Debug.UserCtx s) (off0 : Debug.Off s)
    (entryConfig : EntryLivenessConfig s.regs)
    (noNmi : featureAt s.regs .FEAT_NMI = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (hEdscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)))
    (hroute : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1 ∨
      (_get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
        _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
        _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) = 0#1))
    {t : IsaWitness.Std.State}
    (hr : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    Register.HCR_EL2.get t.regs = Register.HCR_EL2.get s.regs := by
  have noRme : featureAt s.regs .FEAT_RME = false := entryConfig.2.2.2.2.1
  obtain ⟨action, before, arm, same, result⟩ :=
    guardedInterruptHook s req user0 noNmi noTme
  have user := userCtx_congr' user0 same.1
  have halted : haltedAt before.regs = false := same.1 ▸ haltedAt_of_off' off0
  have ns : featureAt before.regs .FEAT_RME = false := same.1 ▸ noRme
  have tme : featureAt before.regs .FEAT_TME = false := same.1 ▸ noTme
  have beforeCfg : EntryLivenessConfig before.regs := same.1 ▸ entryConfig
  have beforeQuiet := catchQuiet_of_off' s before off0 same
  have plainCtx {entry : State} {el : BitVec 2} (frame : Drive.Same before entry)
      (target : InterruptTarget entry el) : Iesb.EntryCtx el entry := by
    rcases target with ⟨higher, available, enabled⟩
    exact exceptionEntry_ctx_of_available' entry entry (same_refl' entry)
      (userCtx_congr' user frame.1) (frame.1 ▸ halted) (frame.1 ▸ ns) (frame.1 ▸ tme)
      el higher available enabled
  have plainQuiet {entry : State} (frame : Drive.Same before entry) : CatchQuiet entry := by
    unfold CatchQuiet at *; simpa only [frame.1] using beforeQuiet
  cases arm with
  | quiet =>
    rw [result] at hr; cases hr
  | physicalIrq =>
    obtain ⟨entry, el, rec, -, frame, target, route⟩ :=
      physicalIRQCut before user.el0 user.noAArch32Above.2.2
    have hSameE : Drive.Same s entry := same_trans' same frame
    obtain ⟨t', hTaken, -, hRec, -⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_IRQ false el rec 0x80 (.inl rfl)
        beforeCfg user.el0 same result route (plainCtx frame target) (plainQuiet frame)
        (by rw [hSameE.1]; exact hEdscr)
    rw [hTaken] at hr; cases hr
    exact hcr_of_receipt_rq target.1 hSameE hRec
  | physicalFiq =>
    obtain ⟨entry, el, rec, -, frame, target, route⟩ :=
      physicalFIQCut before user.el0 user.noAArch32Above.2.2
    have hSameE : Drive.Same s entry := same_trans' same frame
    obtain ⟨t', hTaken, -, hRec, -⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_FIQ false el rec 0x100
        (.inr (.inl rfl))
        beforeCfg user.el0 same result route (plainCtx frame target) (plainQuiet frame)
        (by rw [hSameE.1]; exact hEdscr)
    rw [hTaken] at hr; cases hr
    exact hcr_of_receipt_rq target.1 hSameE hRec
  | virtualIrq enabled =>
    exfalso
    rcases hroute with h | ⟨-, h, -⟩
    · rw [enabled.2.1] at h; exact absurd h (by decide)
    · rw [enabled.2.2] at h; exact absurd h (by decide)
  | virtualFiq enabled =>
    exfalso
    rcases hroute with h | ⟨-, -, h⟩
    · rw [enabled.2.1] at h; exact absurd h (by decide)
    · rw [enabled.2.2] at h; exact absurd h (by decide)
  | virtualSError enabled =>
    exfalso
    rcases hroute with h | ⟨h, -, -⟩
    · rw [enabled.2.1] at h; exact absurd h (by decide)
    · rw [enabled.2.2] at h; exact absurd h (by decide)

end IsaWitness.ModelIface.Arch.S3Interrupt
end

/-! ### Route-quiet taken poll is a physical IRQ (surge kit lemmas, boss 11:32Z, D1486 append)

Under the routing half of QuietPend no virtual arm is selectable, and the model's physical survey
never reports a FIQ (`FIQPending () = (false, false)`) or an SError (`IsPhysicalSErrorPending () =
false`). So a taken poll is a physical IRQ at vector offset `0x80`, and with `SCR_EL3.IRQ = 0` its
target is not EL3. -/

@[expose] public noncomputable section
variable [hMF : IsaWitness.ModelIface.ModelFacts.ForArch]
variable [hAH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.AbortHandoff.Facts.Part1]
variable [hTF : IsaWitness.ModelIface.Arch.ArchFacts.Translate.Internal.L2.TopFrame.Facts]
variable [hIH : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.IntHookEl0.Facts]
variable [hIR : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryInterruptRoutes.Facts]
variable [hEO : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryIesbObserved.Facts]
variable [hEC : IsaWitness.ModelIface.Arch.ArchFacts.Exception.Internal.EntryCatchRuns.Facts]
variable [hDC : IsaWitness.ModelIface.Arch.ArchFacts.Debug.Internal.Config.Facts]
variable [IsaWitness.ModelIface.Arch.Fetch.Internal.Receipt.Lo32.Open]
include hMF

open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions ArmFull.Register
open IsaWitness.Std IsaWitness.Std.Regime IsaWitness.Std.Exception
open IsaWitness.Std.Exception.Drive IsaWitness.Std.Exception.Iesb
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof

namespace IsaWitness.ModelIface.Arch.S3Interrupt

omit hMF in
private def ThirdZero {α : Type} (m : SailM (α × Bool × Bool)) : Prop :=
  ∀ state value final, m state = .ok value final → value.2.2 = false

omit hMF in
private theorem thirdZero_bind {α β : Type} (m : SailM α) (tail : α → SailM (β × Bool × Bool))
    (safe : ∀ value, ThirdZero (tail value)) : ThirdZero (m >>= tail) := by
  intro state value final result
  cases step : m state with
  | ok a next =>
    simp only [bind, EStateM.bind, step] at result
    exact safe a next value final result
  | error e next =>
    simp only [bind, EStateM.bind, step] at result
    cases result

omit hMF in
private theorem thirdZero_pure {α : Type} (value : α × Bool × Bool) (third : value.2.2 = false) :
    ThirdZero (pure value) := by
  intro state out final result
  change EStateM.Result.ok value state = .ok out final at result
  cases result
  exact third

omit hMF in
private theorem physicalBitFIQ (se irq : BitVec 1) (mask : BitVec 3) :
    (BitVec.setWidth 1 (BitVec.join1 [BitVec.access (((se +++ irq) +++ 0#1) &&& ~~~mask) 0]) ==
      1#1) = false := by
  revert se irq mask
  decide +kernel

omit hMF in
/-- The frozen physical survey reports no pending physical FIQ (`FIQPending` is constant). -/
private theorem physicalSurveyNoFIQ (mask : BitVec 3) :
    ThirdZero (AArch64_PendingUnmaskedPhysicalInterrupts mask) := by
  unfold AArch64_PendingUnmaskedPhysicalInterrupts
  repeat (refine thirdZero_bind _ _ fun _ => ?_)
  exact thirdZero_pure _ (physicalBitFIQ _ _ _)

private inductive PendingArmNF (s : State) : SailM Bool → Prop where
  | quiet : PendingArmNF s (pure false)
  | physicalIrq : PendingArmNF s (AArch64_TakePhysicalIRQException () >>= fun _ => pure true)
  | virtualIrq : VirtualGuard s _get_HCR_EL2_Type_IMO →
      PendingArmNF s (AArch64_TakeVirtualIRQException () >>= fun _ => pure true)
  | virtualFiq : VirtualGuard s _get_HCR_EL2_Type_FMO →
      PendingArmNF s (AArch64_TakeVirtualFIQException () >>= fun _ => pure true)
  | virtualSError : VirtualGuard s _get_HCR_EL2_Type_AMO →
      PendingArmNF s (AArch64_TakeVirtualSErrorException () >>= fun _ => pure true)


private theorem guardedInterruptHookNF (s : State) (req : InterruptReq)
    (user : Debug.UserCtx s) (noNmi : featureAt s.regs .FEAT_NMI = false)
    (noTme : featureAt s.regs .FEAT_TME = false) :
    ∃ (selected : SailM Bool) (before : State),
      PendingArmNF s selected ∧ Same s before ∧ TakePendingInterrupts req s = selected before := by
  have a64 : ∀ t, Same s t → Keeps (UsingAArch32 ()) t false := by
    intro t same
    have query := usingAArch32_false t (same.1 ▸ user.aarch64)
      (by rw [same.1, user.aa64el0]; rfl)
    exact ⟨t, query, rfl, rfl, rfl, rfl⟩
  have tme : ∀ t, Same s t → Keeps (HaveTME ()) t false := by
    intro t same
    have query := isFeatureImplemented_query .FEAT_TME t
    rw [show featureAt t.regs .FEAT_TME = false from same.1 ▸ noTme] at query
    exact ⟨t, query, rfl, rfl, rfl, rfl⟩
  have virtual : ∀ t mask, Same s t → ∃ v, Keeps (AArch64_PendingUnmaskedVirtualInterrupts mask) t v
    ∧
      ((v.1 = true → VirtualGuard s _get_HCR_EL2_Type_AMO) ∧
       (v.2.1 = true → VirtualGuard s _get_HCR_EL2_Type_IMO) ∧
       (v.2.2 = true → VirtualGuard s _get_HCR_EL2_Type_FMO)) := by
    intro t mask same
    obtain ⟨v, out, result, frame, se, irq, fiq⟩ :=
      virtualSurveyGuards t mask (same.1 ▸ user.el0) (same.1 ▸ user.noAArch32Above.2.2) (same.1 ▸
        noNmi)
    have el2 := hAH.el2Enabled_congr s t same.1 user.noAArch32Above.2.2
    exact ⟨v, ⟨out, result, frame.1, frame.2.1, frame.2.2.1, frame.2.2.2⟩,
      fun h => by unfold VirtualGuard; simpa only [same.1, el2] using se h,
      fun h => by unfold VirtualGuard; simpa only [same.1, el2] using irq h,
      fun h => by unfold VirtualGuard; simpa only [same.1, el2] using fiq h⟩
  have physical : ∀ t mask, Same s t → ∃ v, Keeps (AArch64_PendingUnmaskedPhysicalInterrupts mask) t
    v ∧
      v.1 = false ∧ v.2.2 = false := by
    intro t mask same
    obtain ⟨v, kept⟩ := hIH.keeps_of_rframe
      (hIH.pendPhys_rframe s user.el0 user.noAArch32Above user.aa64el0 mask) t same
    have surveyRun := kept
    obtain ⟨out, result, _⟩ := surveyRun
    exact ⟨v, kept, physicalSurveyNoSError mask t v out result,
      physicalSurveyNoFIQ mask t v out result⟩
  suffices H : LeadFrom s (TakePendingInterrupts req) s (PendingArmNF s) from H (same_refl' s)
  unfold TakePendingInterrupts
  repeat (refine leadFrom_bind (fun _ => draw_keeps _ _) fun _ _ => ?_)
  refine leadFrom_bindv (fun e => a64 _ e) fun _ => ?_
  simp only [Bool.false_eq_true, ite_false]
  repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
  refine leadFrom_bindGuard (fun e => virtual _ _ e) fun v _ ⟨se, irq, fiq⟩ => ?_
  repeat (refine leadFrom_bind (fun _ => ⟨_, _, rfl, rfl, rfl, rfl, rfl⟩) fun _ _ => ?_)
  refine leadFrom_bindGuard (fun e => physical _ _ e) fun p _ ⟨noSE, noFIQ⟩ => ?_
  have vse := fun h => se (filter_true req.take_vSE v.1 h)
  have virq := fun h => irq (filter_true req.take_vIRQ v.2.1 h)
  have vfiq := fun h => fiq (filter_true req.take_vFIQ v.2.2 h)
  simp only [noSE, noFIQ, ite_self, Bool.false_or, Bool.or_false]
  generalize (if (!req.take_IRQ) = true then false else p.2.fst) = IRQ
  generalize (if (!req.take_vSE) = true then false else v.fst) = vSE at vse ⊢
  generalize (if (!req.take_vFIQ) = true then false else v.2.snd) = vFIQ at vfiq ⊢
  generalize (if (!req.take_vIRQ) = true then false else v.2.fst) = vIRQ at virq ⊢
  cases IRQ <;> cases vSE <;> cases vFIQ <;> cases vIRQ <;>
    simp only [Bool.or_true, Bool.true_or, Bool.or_false, Bool.false_or, ite_true, ite_false,
      Bool.false_eq_true, pure_bind, bind_assoc]
  all_goals first
    | exact leadFrom_refl .quiet
    | (refine leadFrom_bindv (fun e => tme _ e) fun _ => ?_
       simp only [ite_true, ite_false, Bool.false_eq_true, pure_bind, bind_assoc]
       exact leadFrom_refl (by first
         | exact .physicalIrq
         | exact .virtualIrq (virq rfl)
         | exact .virtualFiq (vfiq rfl)
         | exact .virtualSError (vse rfl)))

private theorem physicalIRQCutL (s : State) (el0 : s.regs.PSTATE.EL = EL0)
    (no32el3 : featureAt s.regs .FEAT_AA32EL3 = false) :
    ∃ (entry : State) (el : BitVec 2) (rec : ExceptionRecord),
      rec.exceptype = .Exception_IRQ ∧ Same s entry ∧ InterruptTarget entry el ∧
      (_get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1 → el ≠ EL3) ∧
      ∀ next : BitVec 2 → ExceptionRecord → BitVec 64 → Int → SailM Unit,
        physicalIRQRoute next () s = next el rec s.regs._PC 0x80 entry := by
  let u := (el2Enabled s).2
  have en : EL2Enabled () s = .ok (el2Enabled s).1 u := el2Enabled_run s
  have us := el2Frame s
  have pc := thisInstrAddr_run u
  rw [us.1] at pc
  obtain ⟨rec, ⟨entry, hRec, er, em, et, ee⟩, hKind, _⟩ := excSyndrome_keeps .Exception_IRQ u
  have se : Same s entry := same_trans' us ⟨er, em, et, ee⟩
  let to3 := haveEL s.regs EL3 && (_get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) == 1#1)
  let to2 := (el2Enabled s).1 && ((_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) ||
    (_get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) == 1#1))
  let target := if to3 then EL3 else if to2 then EL2 else EL1
  have route : InterruptTarget s target :=
    physicalTarget s to3 to2 (fun h => (Bool.and_eq_true_iff.mp h).1) (fun h =>
      (Bool.and_eq_true_iff.mp h).1)
  have dest : InterruptTarget entry target := by
    unfold InterruptTarget at *
    exact ⟨route.1, by rw [se.1]; exact route.2.1, fun is2 => by
      have eq := hAH.el2Enabled_congr entry s se.1.symm (by rwa [se.1])
      exact eq.symm.trans (route.2.2 is2)⟩
  have low : _get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1 → target ≠ EL3 := by
    intro h
    have h3 : to3 = false := by
      simp only [to3, h, show ((0#1 : BitVec 1) == 1#1) = false from rfl, Bool.and_false]
    show (if to3 then EL3 else if to2 then EL2 else EL1) ≠ EL3
    simp only [h3, Bool.false_eq_true, ite_false]
    split <;> decide
  refine ⟨entry, target, rec, hKind, se, dest, low, ?_⟩
  intro next
  have query3 : HaveEL EL3 s = .ok (haveEL s.regs EL3) s := IsaWitness.Std.Regime.haveEL_run EL3 s
  have rP : readReg Register.PSTATE s = .ok s.regs.PSTATE s := rfl
  have rE : readReg Register.PSTATE entry = .ok s.regs.PSTATE entry := by rw [← se.1]; rfl
  have rS : readReg Register.SCR_EL3 s = .ok (Register.SCR_EL3.get s.regs) s := rfl
  have rH : readReg Register.HCR_EL2 u = .ok (Register.HCR_EL2.get s.regs) u := by rw [← us.1]; rfl
  have eq2 : (EL0 == EL2) = false := rfl
  have ne3 : (EL0 != EL3) = true := rfl
  have assertOk (msg : String) : (ArmFull.assert true msg : SailM Unit) entry = .ok () entry := rfl
  unfold target to3 to2
  cases is3 : haveEL s.regs EL3 <;> cases is2 : (el2Enabled s).1 <;>
    by_cases tge : (_get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) == 1#1) = true <;>
    by_cases route2 : (_get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) == 1#1) = true <;>
    by_cases route3 : (_get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) == 1#1) = true <;>
    simp only [physicalIRQRoute, bind, EStateM.bind, query3, is3, is2, en, tge, route2, route3, rP,
      rE, rS, rH,
      pc, hRec, el0, eq2, ne3, beq_self_eq_true, ite_true, ite_false, pure_apply,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or, Bool.or_true,
        Bool.or_false,
      assertOk] <;> rfl

/-- **Route-quiet taken poll is a physical IRQ.** Under `TGE = 1 ∨ AMO = IMO = FMO = 0` at an EL0
user state, a poll that takes an interrupt takes a physical IRQ at vector offset `0x80`; with
`SCR_EL3.IRQ = 0` its target is not EL3. -/
public theorem takePending_irq_of_route (s : IsaWitness.Std.State) (req : InterruptReq)
    (user0 : Debug.UserCtx s) (off0 : Debug.Off s)
    (entryConfig : EntryLivenessConfig s.regs)
    (noNmi : featureAt s.regs .FEAT_NMI = false)
    (noTme : featureAt s.regs .FEAT_TME = false)
    (hEdscr : (Register._EDSCR.get s.regs).extractLsb' 0 6 ∈ ([1#6, 2#6] : List (BitVec 6)))
    (hroute : _get_HCR_EL2_Type_TGE (Register.HCR_EL2.get s.regs) = 1#1 ∨
      (_get_HCR_EL2_Type_AMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
        _get_HCR_EL2_Type_IMO (Register.HCR_EL2.get s.regs) = 0#1 ∧
        _get_HCR_EL2_Type_FMO (Register.HCR_EL2.get s.regs) = 0#1))
    {t : IsaWitness.Std.State}
    (hr : TakePendingInterrupts req s = .error (.User (.Error_ExceptionTaken ())) t) :
    ∃ (el : BitVec 2) (rec : ExceptionRecord), rec.exceptype = .Exception_IRQ ∧
      (el = 1#2 ∨ el = 2#2 ∨ el = 3#2) ∧ t.regs.PSTATE.EL = el ∧
      Iesb.Receipt { Iesb.entrySub with spe := Iesb.entrySub.spe ++ [.bBitVec_64 .HCR_EL2] }
        el rec s.regs._PC 0x80 s t ∧
      (_get_SCR_EL3_Type_IRQ (Register.SCR_EL3.get s.regs) = 0#1 → el ≠ 3#2) := by
  have noRme : featureAt s.regs .FEAT_RME = false := entryConfig.2.2.2.2.1
  obtain ⟨action, before, arm, same, result⟩ :=
    guardedInterruptHookNF s req user0 noNmi noTme
  have user := userCtx_congr' user0 same.1
  have halted : haltedAt before.regs = false := same.1 ▸ haltedAt_of_off' off0
  have ns : featureAt before.regs .FEAT_RME = false := same.1 ▸ noRme
  have tme : featureAt before.regs .FEAT_TME = false := same.1 ▸ noTme
  have beforeCfg : EntryLivenessConfig before.regs := same.1 ▸ entryConfig
  have beforeQuiet := catchQuiet_of_off' s before off0 same
  have plainCtx {entry : State} {el : BitVec 2} (frame : Drive.Same before entry)
      (target : InterruptTarget entry el) : Iesb.EntryCtx el entry := by
    rcases target with ⟨higher, available, enabled⟩
    exact exceptionEntry_ctx_of_available' entry entry (same_refl' entry)
      (userCtx_congr' user frame.1) (frame.1 ▸ halted) (frame.1 ▸ ns) (frame.1 ▸ tme)
      el higher available enabled
  have plainQuiet {entry : State} (frame : Drive.Same before entry) : CatchQuiet entry := by
    unfold CatchQuiet at *; simpa only [frame.1] using beforeQuiet
  cases arm with
  | quiet =>
    rw [result] at hr; cases hr
  | physicalIrq =>
    obtain ⟨entry, el, rec, hKind, frame, target, low, route⟩ :=
      physicalIRQCutL before user.el0 user.noAArch32Above.2.2
    have hSameE : Drive.Same s entry := same_trans' same frame
    obtain ⟨t', hTaken, hElT, hRec, -⟩ :=
      selectedInterrupt_receipt s before entry req .Exception_IRQ false el rec 0x80 (.inl rfl)
        beforeCfg user.el0 same result route (plainCtx frame target) (plainQuiet frame)
        (by rw [hSameE.1]; exact hEdscr)
    rw [hTaken] at hr; cases hr
    exact ⟨el, rec, hKind, el_cases' el target.1, hElT,
      receipt_transport_same el target.1 rec s.regs._PC 0x80 s entry t user0.aarch64 hSameE hRec,
      fun h => low (by rw [same.1]; exact h)⟩
  | virtualIrq enabled =>
    exfalso
    rcases hroute with h | ⟨-, h, -⟩
    · rw [enabled.2.1] at h; exact absurd h (by decide)
    · rw [enabled.2.2] at h; exact absurd h (by decide)
  | virtualFiq enabled =>
    exfalso
    rcases hroute with h | ⟨-, -, h⟩
    · rw [enabled.2.1] at h; exact absurd h (by decide)
    · rw [enabled.2.2] at h; exact absurd h (by decide)
  | virtualSError enabled =>
    exfalso
    rcases hroute with h | ⟨h, -, -⟩
    · rw [enabled.2.1] at h; exact absurd h (by decide)
    · rw [enabled.2.2] at h; exact absurd h (by decide)

end IsaWitness.ModelIface.Arch.S3Interrupt
end
