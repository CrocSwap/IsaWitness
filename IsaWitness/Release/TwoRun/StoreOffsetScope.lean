/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.TwoRun.StoreOffsetExample
public import IsaWitness.Release.Instruction.Atomic.Synthetic.Ready
import IsaWitness.Release.Instruction.Atomic.Synthetic.Run
import IsaWitness.ModelIface.Arch.Export.WritePCallPlan
import IsaWitness.ModelIface.Arch.Export.ArchFacts
import IsaWitness.ModelIface.Core.Export.ModelFacts
import IsaWitness.ModelIface.Core.Export.ModelFactsAdd

public section
open Sail ArmFull ArmFull.Functions IsaWitness.Std IsaWitness.Std.Translate
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (config)
open IsaWitness.Release.Instruction.Atomic.Synthetic
open IsaWitness.Forms.Impl.Forms.LoadStore.StpOffset
namespace IsaWitness.Release.TwoRun.Store
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 1700000
noncomputable section
namespace Example

theorem input (D : AccessDescriptor) (h : draw (pairStart (seen form st)) D) :
    OffsetInput ex st D 0 (acc0 D) false := by
  refine ⟨?_, by decide +kernel, fun h => False.elim (by revert h; decide +kernel),
    premises.lse2, h, by decide +kernel, rfl, by decide +kernel⟩
  exact ⟨ready.el0, ready.aarch64, ready.aa64el0, by decide +kernel,
    (fun _ h => nomatch h), ready.noAArch32Above, ready.implementationParameters,
    ready.securityEncoding, ready.census⟩

theorem advMem (ks : List Nat) (s : State) : (advance ks s).mem = s.mem := by
  induction ks generalizing s with
  | nil => rfl
  | cons k ks ih => exact ih _

theorem im : initial.mem = st.mem := by
  unfold initial offsetState pairState front pairStart
  split <;> simp only [advMem, seen]

theorem em : memOf initial = memOf st := by
  unfold memOf
  rw [im]

theorem scope0 (D : AccessDescriptor) : InScope initial 0 (acc0 D) config where
  cfg := rfl
  el0 := rfl
  nonsecure := rfl
  kind := .inl rfl
  plain := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  s1on := by change runVal (AArch64_S1Enabled config.regime .AccessType_GPR) initial = _
             decide +kernel
  execEL0 := rfl
  aarch64 := rfl
  aa64el0 := user.aa64el0
  noA32 := user.noAArch32Above
  curSS := rfl
  noSPE := rfl
  debugQuiet := by
    have h : runVal (AArch64_GenerateDebugExceptions ()) initial = some true ∨
        runVal (AArch64_GenerateDebugExceptions ()) initial = some false := by decide +kernel
    refine ⟨?_, by decide +kernel⟩
    rcases h with h | h
    · exact ⟨true, h, .inr (by decide +kernel)⟩
    · exact ⟨false, h, .inl rfl⟩
  descMem := by
    intro a ha i hi
    rw [em] at ha
    rw [im]
    have b := dataBacked.walkBacked 0#64 config (by rfl) (accessOf (acc0 D) true) rfl a ha i hi
    simpa [Cycle.BackedRam, isMMIO, Bool.or_eq_true] using b

end Example
end
end IsaWitness.Release.TwoRun.Store
