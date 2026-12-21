/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Arch.Interface.Translate.Spec
public import IsaWitness.Arch.Interface.Translate.Equiv
public import IsaWitness.ModelIface.Core.Interface.ModelFacts.ForArch
import IsaWitness.ModelIface.Arch.Translate.Internal.Facts

public section
namespace IsaWitness.ModelIface.Arch.Export.OutputWidth
open ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
set_option autoImplicit false

private theorem tailOk {α β : Type} {m : SailM α} {k : α → SailM β}
    {s t : State} {v : β} (h : (m >>= k) s = .ok v t) :
    ∃ a u, m s = .ok a u ∧ k a u = .ok v t := by
  change EStateM.bind m k s = _ at h
  unfold EStateM.bind at h
  cases he : m s <;> rw [he] at h
  · exact ⟨_,_,rfl,h⟩
  · contradiction

private theorem pureOk {α : Type} {x v : α} {s t : State}
    (h : (pure x : SailM α) s = .ok v t) : x = v :=
  (EStateM.Result.ok.inj h).1

private theorem cap {ps : BitVec 3} {tg : TGx} {s t : State} {v : Int}
    (h : AArch64_PhysicalAddressSize 0#1 ps tg s = .ok v t) : v ≤ 52 := by
  unfold AArch64_PhysicalAddressSize at h
  obtain ⟨_,_,_,h⟩ := tailOk h
  obtain ⟨guard,_,hg,h⟩ := tailOk h
  obtain ⟨_,_,_,hg⟩ := tailOk hg
  have eg := pureOk hg
  simp only [beq_self_eq_true, Bool.or_true] at eg
  subst guard
  obtain ⟨mx,_,hm,h⟩ := tailOk h
  rw [← pureOk h]
  suffices mx ≤ 52 by omega
  simp only [↓reduceIte] at hm
  obtain ⟨b,_,_,hm⟩ := tailOk hm
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm
  · obtain ⟨p,_,_,hm⟩ := tailOk hm
    cases p <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hm
    all_goals
      obtain ⟨_,_,_,hm⟩ := tailOk hm
      rw [← pureOk hm]
      omega
  · obtain ⟨_,_,_,hm⟩ := tailOk hm
    rw [← pureOk hm]
    omega

/-- A successful v1 configuration excludes D128. Even the largest PS
encoding is bounded by the resulting 48- or 52-bit model cap. -/
theorem cfgAt_le_52 [IsaWitness.ModelIface.ModelFacts.ForArch]
    {s : State} {va : BitVec 64} {c : Cfg} (hc : cfgAt s va = some c) :
    c.oaBits ≤ 52 := by
  obtain ⟨wp,f⟩ := Proof.cfgAt_facts hc
  have hz := f.zero
  simp only [Bool.and_eq_true, beq_iff_eq] at hz
  have hd : wp.d128 = 0#1 := hz.1.1.1.1.1.1
  obtain ⟨o,ho,e⟩ := f.oa
  rw [hd] at ho
  unfold runVal at ho
  split at ho
  · rename_i v t hv
    have bound := cap hv
    have eq := Option.some.inj ho
    omega
  · contradiction

end IsaWitness.ModelIface.Arch.Export.OutputWidth
end
