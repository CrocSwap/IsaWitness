/- SPDX-License-Identifier: Apache-2.0 -/
module
import IsaWitness.ModelIface.Step.TwoRun.Internal.Trace.DataTrace.TypedQuantities
public import IsaWitness.ModelIface.Step.Proof.SveV1.S.Single
public import IsaWitness.ModelIface.Step.Proof.SveV1.S.Call

public section
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.Std IsaWitness.Std.UserView IsaWitness.Std.Regime
open IsaWitness.Std.Translate IsaWitness.Std.Translate.Proof IsaWitness.Std.Mem.Store
namespace IsaWitness.Std.SveV1
open Leak Leak.TypedMem
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem storeAlignedLog [IsaWitness.ModelIface.Step.StepFacts]
    {s m : State} {ad : AddressDescriptor} {va : BitVec 64} {acc : AccessDescriptor}
    (v : BitVec 8) (kind : acc.acctype = .AccessType_SVE)
    (lse : featureAt s.regs .FEAT_LSE2 = true) (mte : featureAt s.regs .FEAT_MTE2 = false)
    (tme : featureAt s.regs .FEAT_TME = false)
    (spe : Register.SPESampleInFlight.get s.regs = false)
    (tr : AArch64_TranslateAddress va acc true 1 s = .ok ad m) (regs : m.regs = s.regs)
    (good : IsFault ad = false →
      Translate.isMMIO ad.paddress.address.toNat = false) :
    let run := AArch64_MemSingle_set__1 va 1 acc true false v s
    (∃ t, run = .ok () t ∧ IsFault ad = false ∧ t.regs = m.regs ∧ t.tags = m.tags ∧
      t.mem = m.mem.insert ad.paddress.address.toNat v ∧
      t.events = m.events.push (byteAt ad acc v true).logged) ∨
      (IsFault ad = true ∧ ∀ e t,
      AArch64_Abort va ad.fault m = .error e t → run = .error e t) := by
  dsimp only
  unfold AArch64_MemSingle_set__1
  have sizeOk : ArmFull.assert
      ((1 == 1) || ((1 == 2) || ((1 == 4) || ((1 == 8) || (1 == 16)))))
      "sail-inputs/03-v8_base.sail:28082.69-28082.70" s = .ok () s := by rfl
  have on : HaveLSE2Ext () s = .ok true s := by rw [HaveLSE2Ext, feature_run, lse]
  have q : AllInAlignedQuantity va ((1 : Nat) : Int) 16 s = .ok true s := by
    unfold AllInAlignedQuantity
    rw [bind_okS (show ArmFull.assert (((1 : Nat) : Int) ≤b 16) _ s = .ok () s by rfl)]
    exact congrArg (fun b => EStateM.Result.ok b s) (quantity_of_byte va)
  have gate : (do let valid ← AllInAlignedQuantity va ((1 : Nat) : Int) 16
                  ArmFull.assert valid "sail-inputs/03-v8_base.sail:28085.54-28085.55")
      s = .ok () s := by rw [bind_okS q]; rfl
  have tag (u : State) (hr : u.regs = s.regs) :
      (do pure ((← HaveMTE2Ext ()) && acc.tagchecked) : SailM Bool) u = .ok false u := by
    rw [bind_okS (show HaveMTE2Ext () u = .ok false u by rw [HaveMTE2Ext, feature_run, hr, mte])]
    rfl
  rw [bind_okS sizeOk, bind_okS on]
  simp only [ite_true]
  rw [bind_okS gate, bind_okS (tag s rfl)]
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  erw [bind_okS tr]
  cases hf : IsFault ad
  · left
    have off := good hf
    have tm : HaveTME () m = .ok false m := by rw [HaveTME, feature_run, regs, tme]
    have sp : ArmFull.readReg Register.SPESampleInFlight m = .ok false m := by
      change EStateM.Result.ok (Register.SPESampleInFlight.get m.regs) m = _
      rw [regs, spe]
    obtain ⟨_, w, hw, fw⟩ := FrameOk.bind (FrameOk.occ 1636) Mem.Store.FrameOk.undefPMRS m
    obtain ⟨_, z, hz, fz⟩ := FrameOk.bind (FrameOk.occ 1637) FrameOk.undefBool w
    simp only [Bool.false_eq_true, ite_false]
    rw [bind_okS tm]
    simp only [Bool.false_eq_true, ite_false]
    rw [bind_okS (tag m regs)]
    simp only [Bool.false_eq_true, ite_false]
    rw [bind_okS sp]
    simp only [Bool.false_eq_true, ite_false]
    rw [bind_okS hw, bind_okS hz]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
    simp only [Bool.not_false, ite_self, pure_bind, ite_true]
    erw [bind_okS (physicalStore ad acc none z v kind off)]
    have fr := fw.trans fz
    exact ⟨_, rfl, trivial, fr.1, trivial, congrArg
      (fun mem => mem.insert ad.paddress.address.toNat v) fr.2.1,
      congrArg (fun ev => ev.push (byteAt ad acc v true).logged) fr.2.2.1⟩
  · right
    refine ⟨rfl, ?_⟩
    intro e t abort
    simp only [ite_true, bind, EStateM.bind, abort]

theorem storeAlignedOutcome [IsaWitness.ModelIface.Step.StepFacts]
    {s m : State} {ad : AddressDescriptor} {va : BitVec 64} {acc : AccessDescriptor}
    (v : BitVec 8) (kind : acc.acctype = .AccessType_SVE)
    (lse : featureAt s.regs .FEAT_LSE2 = true) (mte : featureAt s.regs .FEAT_MTE2 = false)
    (tme : featureAt s.regs .FEAT_TME = false)
    (spe : Register.SPESampleInFlight.get s.regs = false)
    (tr : AArch64_TranslateAddress va acc true 1 s = .ok ad m) (regs : m.regs = s.regs)
    (good : IsFault ad = false →
      Translate.isMMIO ad.paddress.address.toNat = false) :
    let run := AArch64_MemSingle_set__1 va 1 acc true false v s
    (∃ t, run = .ok () t ∧ IsFault ad = false ∧ t.regs = m.regs ∧ t.tags = m.tags ∧
      t.mem = m.mem.insert ad.paddress.address.toNat v) ∨
      (IsFault ad = true ∧ ∀ e t,
      AArch64_Abort va ad.fault m = .error e t → run = .error e t) := by
  rcases storeAlignedLog v kind lse mte tme spe tr regs good with
    ⟨t, run, ok, hr, ht, hm, _⟩ | fail
  · exact .inl ⟨t, run, ok, hr, ht, hm⟩
  · exact .inr fail

theorem storeSingleOutcome [IsaWitness.ModelIface.Step.StepFacts]
    {s m : State} {ad : AddressDescriptor} {va : BitVec 64} {acc : AccessDescriptor}
    (v : BitVec 8) (kind : acc.acctype = .AccessType_SVE)
    (lse : featureAt s.regs .FEAT_LSE2 = true) (mte : featureAt s.regs .FEAT_MTE2 = false)
    (tme : featureAt s.regs .FEAT_TME = false)
    (spe : Register.SPESampleInFlight.get s.regs = false)
    (tr : AArch64_TranslateAddress va acc true 1 s = .ok ad m) (regs : m.regs = s.regs)
    (good : IsFault ad = false →
      NormalWB ad.memattrs ∧ Translate.isMMIO ad.paddress.address.toNat = false) :
    let run := AArch64_MemSingle_set__1 va 1 acc true false v s
    (∃ t, run = .ok () t) ∨ (IsFault ad = true ∧ ∀ e t,
      AArch64_Abort va ad.fault m = .error e t → run = .error e t) := by
  rcases storeAlignedOutcome v kind lse mte tme spe tr regs (fun h => (good h).2) with
    ⟨t, ok, _⟩ | fault
  · exact .inl ⟨t, ok⟩
  · exact .inr fault

end IsaWitness.Std.SveV1
