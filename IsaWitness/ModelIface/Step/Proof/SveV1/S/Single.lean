/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.ModelIface.Step.TwoRun.Trace.Leak.DataVATraceV3
public import IsaWitness.ModelIface.Step.TwoRun.Trace.DataTrace.TypedMemDefs
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.CycleExplicitV3Compat
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.ReadWalkVA
public import IsaWitness.ModelIface.Step.Proof.SveV1.M.Physical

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
private theorem storeTagOff [IsaWitness.ModelIface.Step.StepFacts] {s : State}
    (acc : AccessDescriptor)
    (h : featureAt s.regs .FEAT_MTE2 = false) :
    (do pure ((← HaveMTE2Ext ()) && acc.tagchecked) : SailM Bool) s = .ok false s := by
  rw [bind_okS (show HaveMTE2Ext () s = .ok false s by rw [HaveMTE2Ext, feature_run, h])]
  simp only [Bool.false_and]
  rfl

/-- Invert the byte path to the post-walk RAM insertion and the sole V3 row. -/
theorem storeSingleResult [IsaWitness.ModelIface.Step.StepFacts]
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
    (h1 : AArch64_MemSingle_set__1 va 1 acc aligned ispair v s = .ok () t) :
    EventsPrefix s t ∧ dataVATraceV3 (eventDelta s t) = [(some va.toNat, 1, true)] ∧
    ∃ m ad, AArch64_TranslateAddress va acc aligned 1 s = .ok ad m ∧
      IsFault ad = false ∧ t.regs = m.regs ∧ t.tags = m.tags ∧
      t.mem = m.mem.insert ad.paddress.address.toNat v := by
  unfold AArch64_MemSingle_set__1 at h1
  have sizeOk : ArmFull.assert
      ((1 == 1) || ((1 == 2) || ((1 == 4) || ((1 == 8) || (1 == 16)))))
      "sail-inputs/03-v8_base.sail:28082.69-28082.70" s = .ok () s := by
    rfl
  rw [bind_okS sizeOk] at h1
  have lse : HaveLSE2Ext () s = .ok (featureAt s.regs .FEAT_LSE2) s := by
    rw [HaveLSE2Ext, feature_run]
  rw [bind_okS lse] at h1
  dsimp only at h1
  have h := readGateEnd h1
  rw [bind_okS (storeTagOff acc mte2Off)] at h
  simp only [Bool.false_eq_true, ↓reduceIte, pure_bind] at h
  obtain ⟨ad, m, trans, h⟩ := bind_ok_elim h
  have nf : IsFault ad = false := by
    cases hf : IsFault ad
    · rfl
    · rw [hf] at h
      simp only [↓reduceIte] at h
      obtain ⟨_, _, abort, _⟩ := bind_ok_elim h
      exact (abort_noOk _ _ _ _ _ abort).elim
  obtain ⟨pref, quiet, wb, off⟩ := walk s m ad rfl rfl trans nf
  have hv := translateAddress_vaddress va acc aligned 1 s m ad trans
  obtain ⟨fi, spe⟩ := ctrl va acc aligned 1 trans
  have mte : featureAt m.regs .FEAT_MTE2 = false := by
    unfold featureAt
    rw [fi]
    exact mte2Off
  have tme : HaveTME () m = .ok false m := by
    rw [HaveTME, feature_run]
    unfold featureAt
    rw [fi]
    exact congrArg (fun b => EStateM.Result.ok b m) tmeOff
  have sp : ArmFull.readReg Register.SPESampleInFlight m = .ok false m := by
    change EStateM.Result.ok (Register.SPESampleInFlight.get m.regs) m = _
    rw [spe, speOff]
  simp only [nf, Bool.false_eq_true, ↓reduceIte] at h
  rw [bind_okS tme] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [bind_okS (storeTagOff acc mte)] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  rw [bind_okS sp] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, w, initial, h⟩ := bind_ok_elim h
  have fw := frameOfReadDraw (FrameOk.bind (FrameOk.occ 1636)
    Mem.Store.FrameOk.undefPMRS) initial
  obtain ⟨_, z, status, h⟩ := bind_ok_elim h
  have fz := frameOfReadDraw (FrameOk.bind (FrameOk.occ 1637) FrameOk.undefBool) status
  obtain ⟨atomic, w', sel, h⟩ := bind_ok_elim h
  simp only [wb.1, wb.2.1, wb.2.2] at sel
  simp at sel
  obtain ⟨hat, hw⟩ := pure_ok_elim sel
  subst atomic
  subst w'
  have hz : z.events = m.events := fz.2.2.1.trans fw.2.2.1
  have ep : EventsPrefix s z := pref.trans (EventsPrefix.of_eq hz)
  have eq : eventDelta s z = eventDelta s m := by simp [eventDelta, hz]
  simp only [↓reduceIte] at h
  obtain ⟨_, _, phys, h⟩ := bind_ok_elim h
  change PhysMemWrite ad 1 acc none v z = _ at phys
  rw [physicalStore ad acc none z v kind off] at phys
  cases phys
  rw [show IsFault__2 (CreatePhysMemRetStatus .Fault_None) = false from rfl] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_, rfl⟩ := pure_ok_elim h
  let ev := (byteAt ad acc v true).logged
  let u := { z with events := z.events.push ev, mem := z.mem.insert ad.paddress.address.toNat v }
  have log : u.events.toList = z.events.toList ++ [ev] := by simp [u]
  have post := EventsPrefix.of_append (s := z) (t := u) log
  refine ⟨ep.trans post, ?_, m, ad, trans, nf, fz.1.trans fw.1,
    (fw.trans fz).2.2.2.2.2.2, ?_⟩
  · rw [ep.eventDelta_append post, dataVATraceV3_append, eq, quiet, List.nil_append, ← hv,
      eventDelta_of_append (s := z) (t := u) log]
    have row (b : ByteAccess) :
        dataVATraceV3 [b.logged] = [(some b.va.toNat, 1, b.store)] := by
      rcases b with ⟨_,_,_,w,_,_,nt⟩
      cases nt <;> cases w <;> rfl
    exact row (byteAt ad acc v true)
  · change z.mem.insert _ _ = _
    rw [fz.2.1, fw.2.1]

end IsaWitness.Std.SveV1
