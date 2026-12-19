/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SimdEnable

public section
namespace IsaWitness.Forms.TwoRun.Simd
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl SimdAccess SimdReg
open IsaWitness.Std (Loc State Prog Undef Footprint)
open IsaWitness.ModelIface.ModelFacts.Model.LocFrame.Alg (Facts)
set_option autoImplicit false
variable [A : Facts] {er : Event → Event} {pub : List Loc} {pubMem : Nat → Prop}
  {I : State → Prop} {i : Fin 32}
  (hocc : SInvOccIndep I)
  (hz : ∀ z s, I s → I { s with regs := updateZ i z s.regs })

omit A in
private theorem boolDraw (l : ChoiceLabel) {S : SLab} (s t : State) (h : SLow S s t) :
    SPairAt er S S Eq (Undef.bool.run l : SailM Bool) (Undef.bool.run l) s t := by
  have hc := h.1.choice
  refine ⟨?_, SameObs.nil rfl rfl, h⟩
  clear h
  cases s
  cases t
  cases hc
  rfl

omit A in
private theorem misses (i : Fin 32) :
    ∀ w ∈ [Loc.z i], ∀ l ∈ BtiStep.btiReads, w.overlaps l = false := by
  intro w hw l hl
  obtain rfl := List.mem_singleton.mp hw
  simp only [BtiStep.btiReads, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

include hz in
private theorem updatePair (z : State → Regs → BitVec 2048) :
    SProgPair er ⟨aluLab pub pubMem,I⟩ ⟨aluLab pub pubMem,I⟩
      ((⟨aluLab pub pubMem,I⟩ : SLab).drop [.z i])
      (.setRegs (fun s r => updateZ i (z s r) r) [.z i] .done)
      (.setRegs (fun s r => updateZ i (z s r) r) [.z i] .done) := by
  have fr (s : State) : Footprint.Frames [Loc.z i] (fun r => updateZ i (z s r) r) :=
    fun r => updateZ_frames i (z s r) r
  refine spair_setRegs (M := (⟨aluLab pub pubMem,I⟩ : SLab).drop [.z i]) ?_
    (spair_done (SLab.Le.refl _))
  exact slow_setRegs (g := fun s r => updateZ i (z s r) r)
    (g' := fun s r => updateZ i (z s r) r) fr fr (fun _ h => mem_drop h) (fun _ h => h)
    (fun s h => noBti_frames (fr s) (misses i) h) (fun s h => noBti_frames (fr s) (misses i) h)
    (fun s h => hz _ s h) (fun s h => hz _ s h)

include hocc hz
private theorem storePair {n : Nat} (value : State → BitVec n) (len : Regs → Int) :
    SProgPair er ⟨aluLab pub pubMem,I⟩ ⟨aluLab pub pubMem,I⟩
      ((⟨aluLab pub pubMem,I⟩ : SLab).drop [.z i])
      (storeWith i value len) (storeWith i value len) := by
  unfold storeWith
  exact spair_choose hocc (fun l s t h => boolDraw l s t h) (fun b =>
    updatePair hz (fun s r => updatedZValue r._Z[i] (value s) (len r) b))

theorem writePair {v : View} (hv : ∀ s, I s → view s.regs = v)
    {n : Nat} (value : Regs → BitVec n) :
    SProgPair er ⟨aluLab pub pubMem,I⟩ ⟨aluLab pub pubMem,I⟩
      ((⟨aluLab pub pubMem,I⟩ : SLab).drop [.z i])
      (writeV i value) (writeV i value) := by
  let finish := VectorEnable.askEnabled fun enabled => storeWith i (fun s => value s.regs)
    (fun r => if enabled then SimdLength.lengthAt r else 128)
  have h : SProgPair er ⟨aluLab pub pubMem,I⟩ ⟨aluLab pub pubMem,I⟩
      ((⟨aluLab pub pubMem,I⟩ : SLab).drop [.z i]) finish finish := by
    unfold finish
    apply enableQuery hocc hv
    exact fun b => storePair hocc hz _ _
  exact selectCase hv View.streamingMode (fun _ => lengthPair hocc hv true h)
    (fun _ => lengthPair hocc hv false h)

end IsaWitness.Forms.TwoRun.Simd
