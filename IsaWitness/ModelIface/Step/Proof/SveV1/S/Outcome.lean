/- SPDX-License-Identifier: Apache-2.0 -/
module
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
    obtain ⟨wb, off⟩ := good hf
    have tm : HaveTME () m = .ok false m := by rw [HaveTME, feature_run, regs, tme]
    have sp : ArmFull.readReg Register.SPESampleInFlight m = .ok false m := by
      change EStateM.Result.ok (Register.SPESampleInFlight.get m.regs) m = _
      rw [regs, spe]
    obtain ⟨_, w, hw, _⟩ := FrameOk.bind (FrameOk.occ 1636) Mem.Store.FrameOk.undefPMRS m
    obtain ⟨_, z, hz, _⟩ := FrameOk.bind (FrameOk.occ 1637) FrameOk.undefBool w
    simp only [Bool.false_eq_true, ite_false]
    rw [bind_okS tm]
    simp only [Bool.false_eq_true, ite_false]
    rw [bind_okS (tag m regs)]
    simp only [Bool.false_eq_true, ite_false]
    rw [bind_okS sp]
    simp only [Bool.false_eq_true, ite_false]
    rw [bind_okS hw, bind_okS hz]
    simp [wb.1, wb.2.1, wb.2.2]
    erw [bind_okS (physicalStore ad acc none z v kind off)]
    exact ⟨_, rfl⟩
  · right
    refine ⟨rfl, ?_⟩
    intro e t abort
    simp only [ite_true, bind, EStateM.bind, abort]

end IsaWitness.Std.SveV1
