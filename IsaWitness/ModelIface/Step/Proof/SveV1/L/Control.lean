/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedQuantities
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.EventsPrefix
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedMemDefs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Abort
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Call
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Physical

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Cycle.Proof
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.SveV1
open Leak Leak.TypedMem Regime
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

private theorem noTagControlL [IsaWitness.ModelIface.Step.StepFacts] {s : State}
    (acc : AccessDescriptor)
    (h : featureAt s.regs .FEAT_MTE2 = false) :
    (do pure ((← HaveMTE2Ext ()) && acc.tagchecked) : SailM Bool) s = .ok false s := by
  rw [bind_okS (show HaveMTE2Ext () s = .ok false s by rw [HaveMTE2Ext, feature_run, h])]
  simp only [Bool.false_and]
  rfl

theorem loadSingleControlLog [IsaWitness.ModelIface.Step.StepFacts]
    (P : State → Prop) (log : Prop) {x s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (exec : ExecW x s) (kind : acc.acctype = .AccessType_SVE)
    (lse : featureAt s.regs .FEAT_LSE2 = true)
    (mte : featureAt s.regs .FEAT_MTE2 = false)
    (spe : Register.SPESampleInFlight.get s.regs = false)
    (walk : ∀ u : State, u.regs = s.regs → u.mem = s.mem →
      ∃ ad m, AArch64_TranslateAddress va acc true 1 u = .ok ad m ∧
        (log → EventsPrefix u m) ∧ m.regs = s.regs ∧
        (∀ t : State, t.regs = s.regs → t.mem = m.mem → P t) ∧
        (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧ ad.fault.access = acc) ∧
        (IsFault ad = false →
          Translate.isMMIO ad.paddress.address.toNat = false ∧
          ∃ v, m.mem.get? ad.paddress.address.toNat = some v)) :
    (∃ v t, AArch64_MemSingle_read__1 va 1 acc true false s = .ok v t ∧
      (log → EventsPrefix s t) ∧ P t) ∨
    (∃ t, AArch64_MemSingle_read__1 va 1 acc true false s =
      .error (.User (.Error_ExceptionTaken ())) t ∧ (log → EventsPrefix s t) ∧
      SveAbortTrace va acc s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false) := by
  unfold AArch64_MemSingle_read__1
  have sizeOk : ArmFull.assert
      ((1 == 1) || ((1 == 2) || ((1 == 4) || ((1 == 8) || (1 == 16)))))
      "sail-inputs/03-v8_base.sail:27987.69-27987.70" s = .ok () s := by rfl
  rw [bind_okS sizeOk]
  obtain ⟨_, u, draw, fr⟩ := FrameOk.bind (FrameOk.occ 1631)
    (fun l => FrameOk.map (Sail.BitVec.castWidth (m := 8))
      (FrameOk.undefBvAt l (Sail.Int.toNatChecked ((1 : Int) * 8)))) s
  have on : HaveLSE2Ext () u = .ok true u := by
    rw [HaveLSE2Ext, feature_run, fr.1, lse]
  have q : AllInAlignedQuantity va 1 16 u = .ok true u := by
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert ((1 : Int) ≤b 16) _ u = .ok () u by rfl)]
    exact congrArg (fun b => EStateM.Result.ok b u) (quantity_of_byte va)
  erw [bind_okS draw]
  dsimp only
  rw [bind_okS on]
  simp only [↓reduceIte]
  have gate : (do
      let b ← AllInAlignedQuantity va 1 16
      ArmFull.assert b "sail-inputs/03-v8_base.sail:27991.54-27991.55") u = .ok () u := by
    rw [bind_okS q]
    rfl
  erw [bind_okS gate]
  have tag := noTagControlL (s := u) acc (fr.1 ▸ mte)
  obtain ⟨ad, m, tr, preLog, rm, retainL, fault, good⟩ := walk u fr.1 fr.2.1
  have mid (h : log) : EventsPrefix s m :=
    (EventsPrefix.of_eq fr.2.2.1).trans (preLog h)
  erw [bind_okS tag]
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]
  erw [bind_okS tr]
  cases f : IsFault ad
  · obtain ⟨off, v, backed⟩ := good f
    have tme : HaveTME () m = .ok false m := by
      rw [HaveTME, feature_run, rm, exec.2.1.1.2.1]
    have sp : ArmFull.readReg Register.SPESampleInFlight m = .ok false m := by
      change EStateM.Result.ok (Register.SPESampleInFlight.get m.regs) m = _
      rw [rm, spe]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bind_okS tme]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bind_okS (noTagControlL acc (rm ▸ mte))]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [bind_okS sp]
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨_, w, draw2, fw⟩ := FrameOk.bind (FrameOk.occ 1632) FrameOk.undefBool m
    erw [bind_okS draw2]
    simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind,
      ite_self]
    simp
    obtain ⟨l, y, occ, fy⟩ := FrameOk.occ 1633 w
    obtain ⟨_, z, draw3, fz⟩ := FrameOk.undefPMRS l y
    erw [bind_okS occ, bind_okS draw3]
    have phys := physicalLoad ad acc none z v kind off
      (by rw [fz.2.1, fy.2.1, fw.2.1]; exact backed)
    rw [bind_okS phys]
    refine Or.inl ⟨v, _, rfl, ?_, retainL _ (fz.1.trans (fy.1.trans (fw.1.trans rm)))
      (fz.2.1.trans (fy.2.1.trans fw.2.1))⟩
    intro h
    have pre : EventsPrefix s z := (mid h).trans (EventsPrefix.of_eq
      (fz.2.2.1.trans (fy.2.2.1.trans fw.2.2.1)))
    exact pre.trans (EventsPrefix.of_append (δ := [(byteAt ad acc v false).logged]) (by simp))
  · obtain ⟨shape, access⟩ := fault f
    obtain ⟨last, abort, events, _, trace, idle⟩ :=
      byteAbortEntry (va := va) exec kind rm shape access
    right
    have ep (h : log) : EventsPrefix s last :=
      (mid h).trans (EventsPrefix.of_append (δ := [.takeException (some ad.fault)])
        (by simp [events]))
    refine ⟨last, ?_, ep, trace, idle⟩
    simp only [↓reduceIte, bind, EStateM.bind, abort]

theorem loadSingleControl [IsaWitness.ModelIface.Step.StepFacts]
    (P : State → Prop) {x s : State} {va : BitVec 64} {acc : AccessDescriptor}
    (exec : ExecW x s) (kind : acc.acctype = .AccessType_SVE)
    (lse : featureAt s.regs .FEAT_LSE2 = true)
    (mte : featureAt s.regs .FEAT_MTE2 = false)
    (spe : Register.SPESampleInFlight.get s.regs = false)
    (walk : ∀ u : State, u.regs = s.regs → u.mem = s.mem →
      ∃ ad m, AArch64_TranslateAddress va acc true 1 u = .ok ad m ∧
        m.regs = s.regs ∧ (∀ t : State, t.regs = s.regs → t.mem = m.mem → P t) ∧
        (IsFault ad = true → Exception.TranslationFaultShape ad.fault ∧ ad.fault.access = acc) ∧
        (IsFault ad = false →
          Translate.isMMIO ad.paddress.address.toNat = false ∧
          ∃ v, m.mem.get? ad.paddress.address.toNat = some v)) :
    (∃ v t, AArch64_MemSingle_read__1 va 1 acc true false s = .ok v t ∧ P t) ∨
    (∃ t, AArch64_MemSingle_read__1 va 1 acc true false s =
      .error (.User (.Error_ExceptionTaken ())) t ∧ SveAbortTrace va acc s.regs t ∧
      Register.SPESampleInFlight.get t.regs = false) := by
  have walk' := fun u hr hm => walk u hr hm
  have result := loadSingleControlLog (va := va) P False exec kind lse mte spe (by
    intro u hr hm
    obtain ⟨ad, m, tr, post⟩ := walk' u hr hm
    exact ⟨ad, m, tr, False.elim, post⟩)
  rcases result with ⟨v, t, ok, _, pass⟩ | ⟨t, bad, _, rest⟩
  · exact .inl ⟨v, t, ok, pass⟩
  · exact .inr ⟨t, bad, rest⟩

end IsaWitness.Std.SveV1
