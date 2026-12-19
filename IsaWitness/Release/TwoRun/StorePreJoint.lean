/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StorePreExample
import IsaWitness.Release.TwoRun.StorePreWrite
import IsaWitness.Release.Export.DrawsPure

public section
open IsaWitness.ModelIface IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl.Forms.LoadStore.StpPre
open IsaWitness.Release.Instruction.Atomic.Synthetic
namespace IsaWitness.Release.TwoRun.Store
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
noncomputable section
open Pre
open Single (source)

private theorem drawn : ∃ D, draw (pairStart (seen form (source 0))) D :=
  Export.DrawsPure.pure_AccessDescriptor _ _

theorem preInputs : ∃ (x : Fields) (s : State) (D : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (be : Bool), PreInput x s D va acc be := by
  obtain ⟨D,h⟩ := drawn
  exact ⟨ex,source 0,D,0,acc0 D,false,input D h⟩

theorem preJoint : ∃ (x : Fields) (s u : State) (D D' : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (be : Bool) (er : Event → Event) (E : State → State → Prop)
    (S : SLab), PreInput x s D va acc be ∧ PreInput x u D' va acc be ∧
      WbClosed x.Rn va S ∧
      SPairAtE er E S (fun _ _ => True)
        (preCall x va acc be s) (preCall x va acc be u) (preState x s) (preState x u) := by
  obtain ⟨D,h⟩ := drawn
  obtain ⟨t,hw,hr⟩ := Pre.write D
  let S : SLab := ⟨⟨[], fun _ => True, fun _ => True⟩,
    fun v => Register.SPESampleInFlight.get v.regs = false⟩
  have hc : WbClosed ex.Rn 0 S :=
    ⟨fun _ _ => trivial, fun _ hi => hi, fun _ hi => hi⟩
  refine ⟨ex,source 0,source 0,D,D,0,acc0 D,false,id,Eq,S,input D h,input D h,hc,?_⟩
  change SPairAtE _ _ _ _ _ _ initial initial
  unfold SPairAtE
  rw [hw]
  have hi : S.sinv t := by
    change Register.SPESampleInFlight.get t.regs = false
    rw [hr]
    exact (scope0 D).noSPE
  refine ⟨trivial, ⟨t.events.toList,t.events.toList,?_,?_,rfl⟩,
    ⟨⟨(fun l h => nomatch h), rfl,rfl,fun _ _ => rfl,trivial,trivial⟩,hi,hi⟩⟩ <;> rfl


theorem overlapsRejected (x : Fields) (s : State) (D : AccessDescriptor)
    (va : BitVec 64) (acc : AccessDescriptor) (be : Bool)
    (h : x.Rn.toNat ≠ 31) (hit : x.Rt = x.Rn ∨ x.Rt2 = x.Rn) :
    ¬ PreInput x s D va acc be := by
  intro k
  have e := k.disjoint
  rcases hit with hit | hit <;> simp [ovST,hit,h] at e

theorem preSP : ∃ D acc, PreInput ⟨1,0,31,31,31⟩ (source 0) D 0 acc false := by
  obtain ⟨D,h⟩ := drawn
  have h0 := input D h
  exact ⟨D,acc0 D,⟨h0.ready,h0.bti,fun _ => by decide +kernel,h0.lse,h,
    by decide +kernel,rfl,h0.endian⟩,by decide +kernel⟩
end
end IsaWitness.Release.TwoRun.Store
