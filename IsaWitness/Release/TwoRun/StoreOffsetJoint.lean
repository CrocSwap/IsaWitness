/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StoreOffsetExample
import IsaWitness.Release.TwoRun.StoreOffsetWrite
import IsaWitness.Release.Export.DrawsPure

public section
open IsaWitness.ModelIface IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset
open IsaWitness.Release.Instruction.Atomic.Synthetic
namespace IsaWitness.Release.TwoRun.Store
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
noncomputable section
open Example

private theorem drawn : ∃ D, draw (pairStart (seen form st)) D :=
  Export.DrawsPure.pure_AccessDescriptor _ _

theorem offsetInputs : ∃ (x : Fields) (s : State) (D : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (be : Bool), OffsetInput x s D va acc be := by
  obtain ⟨D,h⟩ := drawn
  exact ⟨ex,st,D,0,acc0 D,false,input D h⟩

theorem offsetJoint : ∃ (x : Fields) (s u : State) (D D' : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (be : Bool) (er : Event → Event) (E : State → State → Prop)
    (S : SLab), OffsetInput x s D va acc be ∧ OffsetInput x u D' va acc be ∧
      (∀ t, S.sinv t → Register.SPESampleInFlight.get t.regs = false) ∧
      SPairAtE er E S (fun _ _ => True)
        (offsetCall x va acc be s) (offsetCall x va acc be u)
        (offsetState x s) (offsetState x u) := by
  obtain ⟨D,h⟩ := drawn
  obtain ⟨t,hw,hr⟩ := Example.write D
  let S : SLab := ⟨⟨[], fun _ => True, fun _ => True⟩,
    fun v => Register.SPESampleInFlight.get v.regs = false⟩
  refine ⟨ex,st,st,D,D,0,acc0 D,false,id,Eq,S,input D h,input D h,fun _ h => h,?_⟩
  change SPairAtE _ _ _ _ _ _ initial initial
  unfold SPairAtE
  rw [hw]
  have hi : S.sinv t := by
    change Register.SPESampleInFlight.get t.regs = false
    rw [hr]
    exact (scope0 D).noSPE
  refine ⟨trivial, ⟨t.events.toList,t.events.toList,?_,?_,rfl⟩,
    ⟨⟨(fun l h => nomatch h), rfl,rfl,fun _ _ => rfl,trivial,trivial⟩,hi,hi⟩⟩ <;> rfl

/-- Shifting the effective address by a lane invalidates the same inputs. -/
theorem offsetContrast : ¬ ∃ D acc, OffsetInput ex st D 4 acc false := by
  rintro ⟨D,acc,h⟩
  have e := h.address
  exact (by decide +kernel : base ex.Rn (seen form st) + offset ex ≠ 4) e

theorem offsetSP : ∃ D acc, OffsetInput ⟨1,0,2,31,1⟩ st D 0 acc false := by
  obtain ⟨D,h⟩ := drawn
  have h0 := input D h
  exact ⟨D,descriptor false D (seen form st),h0.ready,h0.bti,fun _ => by decide +kernel,
    h0.lse,h,by decide +kernel,rfl,h0.endian⟩
end
end IsaWitness.Release.TwoRun.Store
