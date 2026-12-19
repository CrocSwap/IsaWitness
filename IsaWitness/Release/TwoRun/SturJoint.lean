/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.SturExample
import IsaWitness.Release.TwoRun.SturWrite
public import IsaWitness.Release.TwoRun.SturAbort
import IsaWitness.Release.Export.DrawsPure

public section
open IsaWitness.ModelIface IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
open IsaWitness.Forms.TwoRun IsaWitness.Forms.Impl.Forms.LoadStore.Stur
open IsaWitness.Release.Instruction.Atomic.Synthetic
namespace IsaWitness.Release.TwoRun.Store
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1500000
noncomputable section
open Single

private theorem drawn (va : BitVec 64) : ∃ D, draw (sturStart (source va)) D :=
  Export.DrawsPure.pure_AccessDescriptor _ _

theorem sturInputs : ∃ (x : Fields) (s : State) (D : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor), SturInput x s D va acc := by
  obtain ⟨D,h⟩ := drawn 0
  exact ⟨ex,source 0,D,0,acc0 0 D,input 0 D h⟩

theorem sturJoint : ∃ (x : Fields) (s u : State) (D D' : AccessDescriptor) (va : BitVec 64)
    (acc : AccessDescriptor) (er : Event → Event) (E : State → State → Prop)
    (S : SLab), SturInput x s D va acc ∧ SturInput x u D' va acc ∧
      (∀ t, S.sinv t → Register.SPESampleInFlight.get t.regs = false) ∧
      SPairAtE er E S (fun _ _ => True)
        (sturCall x va acc s) (sturCall x va acc u) (sturState x s) (sturState x u) := by
  obtain ⟨D,h⟩ := drawn 0
  obtain ⟨t,hw,hr⟩ := Single.write D
  let S : SLab := ⟨⟨[], fun _ => True, fun _ => True⟩,
    fun v => Register.SPESampleInFlight.get v.regs = false⟩
  refine ⟨ex,source 0,source 0,D,D,0,acc0 0 D,id,Eq,S,input 0 D h,input 0 D h,fun _ h => h,?_⟩
  change SPairAtE _ _ _ _ _ _ (initial 0) (initial 0)
  unfold SPairAtE
  rw [hw]
  have hi : S.sinv t := by
    change Register.SPESampleInFlight.get t.regs = false
    rw [hr]
    exact (scope0 0 D rfl rfl (.inl rfl)).noSPE
  refine ⟨trivial, ⟨t.events.toList,t.events.toList,?_,?_,rfl⟩,
    ⟨⟨(fun l h => nomatch h), rfl,rfl,fun _ _ => rfl,trivial,trivial⟩,hi,hi⟩⟩ <;> rfl


/-- A fault is reachable under the same instruction guards as the mapped store. -/
theorem sturAbortInputs :
    ∃ D acc, SturInput ex (source 4096) D 4096 acc ∧
      ∃ t, sturCall ex 4096 acc (source 4096) (initial 4096) =
        .error (.User (.Error_ExceptionTaken ())) t := by
  obtain ⟨D,h⟩ := drawn 4096
  obtain ⟨t,he,_⟩ := Single.abort D
  exact ⟨D,acc0 4096 D,input 4096 D h,t,he⟩

theorem sturUnsignedRejected : ¬ ∃ D acc, SturInput ex (source 0) D 512 acc := by
  rintro ⟨D,acc,h⟩
  exact (by decide +kernel : base ex.Rn (seen form (source 0)) + offset ex ≠ 512) h.address

end
end IsaWitness.Release.TwoRun.Store
