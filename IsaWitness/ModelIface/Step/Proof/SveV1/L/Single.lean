/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedMemDefs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadWalkVA
public import IsaWitness.ModelIface.Step.Proof.SveV1.L.Read

@[expose] public noncomputable section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.SveV1
open Leak Leak.TypedMem
set_option autoImplicit false


set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open IsaWitness.Std.Regime
private theorem tagOff [IsaWitness.ModelIface.Step.StepFacts] {s : State} (acc : AccessDescriptor)
    (h : featureAt s.regs .FEAT_MTE2 = false) :
    (do pure ((← HaveMTE2Ext ()) && acc.tagchecked) : SailM Bool) s = .ok false s := by
  rw [bind_okS (show HaveMTE2Ext () s = .ok false s by rw [HaveMTE2Ext, feature_run, h])]
  simp only [Bool.false_and]
  rfl

/-- Invert the byte path to the returned value in post-walk RAM and the sole V3 row. -/
theorem loadSingleResultFrame [IsaWitness.ModelIface.Step.StepFacts]
    (ctrl : ∀ (va : BitVec 64) (acc : AccessDescriptor) (al : Bool) (k : Int)
      {s t : State} {ad : AddressDescriptor},
      AArch64_TranslateAddress va acc al k s = .ok ad t →
      t.regs.FeatureImpl = s.regs.FeatureImpl ∧
      Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get s.regs)
    (va : BitVec 64) (acc : AccessDescriptor)
    (aligned ispair : Bool) (s t : State) (v : BitVec 8)
    (kind : acc.acctype = .AccessType_SVE)
    (mte2Off : featureAt s.regs .FEAT_MTE2 = false)
    (tmeOff : featureAt s.regs .FEAT_TME = false)
    (speOff : Register.SPESampleInFlight.get s.regs = false)
    (walk : ∀ (u m : State) (ad : AddressDescriptor), u.regs = s.regs → u.mem = s.mem →
      AArch64_TranslateAddress va acc aligned 1 u = .ok ad m → IsFault ad = false →
      EventsPrefix u m ∧ dataVATraceV3 (eventDelta u m) = [] ∧
      NormalWB ad.memattrs ∧ Translate.isMMIO ad.paddress.address.toNat = false)
    (h1 : AArch64_MemSingle_read__1 va 1 acc aligned ispair s = .ok v t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, 1, false)] ∧
    ∃ u m ad, AArch64_TranslateAddress va acc aligned 1 u = .ok ad m ∧
      IsFault ad = false ∧ t.mem = m.mem ∧ t.mem.get? ad.paddress.address.toNat = some v ∧
      Frame s u ∧ t.regs = m.regs := by
  unfold AArch64_MemSingle_read__1 at h1
  have sizeOk : ArmFull.assert
      ((1 == 1) || ((1 == 2) || ((1 == 4) || ((1 == 8) || (1 == 16)))))
      "sail-inputs/03-v8_base.sail:27987.69-27987.70" s = .ok () s := by
    rfl
  rw [bind_okS sizeOk] at h1
  obtain ⟨_, u, draw, h1⟩ := bind_ok_elim h1
  have frame := frameOfReadDraw (FrameOk.bind (FrameOk.occ 1631)
    (fun l => FrameOk.map (Sail.BitVec.castWidth (m := 8))
      (FrameOk.undefBvAt l (Sail.Int.toNatChecked ((1 : Int) * 8))))) draw
  have lse : HaveLSE2Ext () u = .ok (featureAt u.regs .FEAT_LSE2) u := by
    rw [HaveLSE2Ext, feature_run]
  rw [bind_okS lse] at h1
  dsimp only at h1
  have h := readGateEnd h1
  rw [bind_okS (tagOff acc (by rw [frame.1]; exact mte2Off))] at h
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at h
  obtain ⟨ad, m, trans, h⟩ := bind_ok_elim h
  have nf : IsFault ad = false := by
    cases hf : IsFault ad
    · rfl
    · rw [hf] at h
      simp only [↓reduceIte] at h
      obtain ⟨_, _, abort, _⟩ := bind_ok_elim h
      exact (abort_noOk _ _ _ _ _ abort).elim
  obtain ⟨pref, quiet, wb, off⟩ := walk u m ad frame.1 frame.2.1 trans nf
  have hv := translateAddress_vaddress va acc aligned 1 u m ad trans
  obtain ⟨fi, spe⟩ := ctrl va acc aligned 1 trans
  have mte : featureAt m.regs .FEAT_MTE2 = false := by
    unfold featureAt
    rw [fi, frame.1]
    exact mte2Off
  have tme : HaveTME () m = .ok false m := by
    rw [HaveTME, feature_run]
    unfold featureAt
    rw [fi, frame.1]
    exact congrArg (fun b => EStateM.Result.ok b m) tmeOff
  have sp : ArmFull.readReg Register.SPESampleInFlight m = .ok false m := by
    change EStateM.Result.ok (Register.SPESampleInFlight.get m.regs) m = _
    rw [spe, frame.1, speOff]
  simp only [nf, Bool.false_eq_true, ↓reduceIte] at h
  rw [bind_okS tme] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [bind_okS (tagOff acc mte)] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [bind_okS sp] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, w, initial, h⟩ := bind_ok_elim h
  have fw := frameOfReadDraw (FrameOk.bind (FrameOk.occ 1632) FrameOk.undefBool) initial
  obtain ⟨atomic, w', sel, h⟩ := bind_ok_elim h
  simp only [wb.1, wb.2.1, wb.2.2] at sel
  simp at sel
  obtain ⟨hat, hw⟩ := pure_ok_elim sel
  subst atomic
  subst w'
  obtain ⟨_, z, status, h⟩ := bind_ok_elim h
  have fz := frameOfReadDraw (FrameOk.bind (FrameOk.occ 1633)
    Mem.Store.FrameOk.undefPMRS) status
  simp only [↓reduceIte] at h
  have hz : z.events = m.events := fz.2.2.1.trans fw.2.2.1
  have ep : EventsPrefix s z := ((EventsPrefix.of_eq frame.2.2.1).trans pref).trans
    (EventsPrefix.of_eq hz)
  have eq : eventDelta s z = eventDelta u m := by simp [eventDelta, frame.2.2.1, hz]
  obtain ⟨_, _, phys, h⟩ := bind_ok_elim h
  simp only [Functor.map, EStateM.map] at phys
  cases run : PhysMemRead ad 1 acc none z with
  | error _ _ => rw [run] at phys; cases phys
  | ok rv last =>
    rw [run] at phys
    cases phys
    obtain ⟨ret, post, v3, mem, regs, byte⟩ := loadPhysicalTrace
      (ret := rv.1) (v := rv.2) kind off run
    dsimp +zeta only at h
    rw [ret, show IsFault__2 (CreatePhysMemRetStatus .Fault_None) = false from rfl] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨value, rfl⟩ := pure_ok_elim h
    refine ⟨ep.trans post, ?_, u, m, ad, trans, nf, mem.trans (fz.2.1.trans fw.2.1),
      ?_, frame, regs.trans (fz.1.trans fw.1)⟩
    · rw [ep.eventDelta_append post, dataVATraceV3_append, eq, quiet, List.nil_append, ← hv]
      exact v3
    · rw [value]
      exact byte

theorem loadSingleResult [IsaWitness.ModelIface.Step.StepFacts]
    (ctrl : ∀ (va : BitVec 64) (acc : AccessDescriptor) (al : Bool) (k : Int)
      {s t : State} {ad : AddressDescriptor},
      AArch64_TranslateAddress va acc al k s = .ok ad t →
      t.regs.FeatureImpl = s.regs.FeatureImpl ∧
      Register.SPESampleInFlight.get t.regs = Register.SPESampleInFlight.get s.regs)
    (va : BitVec 64) (acc : AccessDescriptor)
    (aligned ispair : Bool) (s t : State) (v : BitVec 8)
    (kind : acc.acctype = .AccessType_SVE)
    (mte2Off : featureAt s.regs .FEAT_MTE2 = false)
    (tmeOff : featureAt s.regs .FEAT_TME = false)
    (speOff : Register.SPESampleInFlight.get s.regs = false)
    (walk : ∀ (u m : State) (ad : AddressDescriptor), u.regs = s.regs → u.mem = s.mem →
      AArch64_TranslateAddress va acc aligned 1 u = .ok ad m → IsFault ad = false →
      EventsPrefix u m ∧ dataVATraceV3 (eventDelta u m) = [] ∧
      NormalWB ad.memattrs ∧ Translate.isMMIO ad.paddress.address.toNat = false)
    (h1 : AArch64_MemSingle_read__1 va 1 acc aligned ispair s = .ok v t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, 1, false)] ∧
    ∃ u m ad, AArch64_TranslateAddress va acc aligned 1 u = .ok ad m ∧
      IsFault ad = false ∧ t.mem = m.mem ∧ t.mem.get? ad.paddress.address.toNat = some v := by
  obtain ⟨p, e, u, m, ad, tr, nf, mem, byte, _⟩ :=
    loadSingleResultFrame ctrl va acc aligned ispair s t v kind mte2Off tmeOff speOff walk h1
  exact ⟨p, e, u, m, ad, tr, nf, mem, byte⟩

end IsaWitness.Std.SveV1
