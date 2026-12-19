/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.TwoRun.SimdView
public import IsaWitness.Base.Interface.TwoRun

@[expose] public section
namespace IsaWitness.Forms.TwoRun.Simd
open IsaWitness.ModelIface.Model IsaWitness.Std.TwoRun IsaWitness.Forms.Impl.SimdAccess
set_option autoImplicit false

/-- Only the trap handlers selected by the control bits need a two-run rule.
All four implications have false antecedents when access is granted. -/
def Traps (er : Event → Event) (S T : SLab) (v : View) : Prop :=
  (v.isHost = false → v.deny1 = true → SProgPair er S S T (fpTrap EL1) (fpTrap EL1)) ∧
  (v.active = true → (if v.fpen then v.deny2 else v.tfp) = true →
    SProgPair er S S T (fpTrap EL2) (fpTrap EL2)) ∧
  ((v.el3 && v.deny3) = true → v.undef3 = false →
    SProgPair er S S T (fpTrap EL3) (fpTrap EL3)) ∧
  (v.streamingMode = true → v.full = false → SProgPair er S S T streamingTrap streamingTrap)

theorem traps_of_granted {v : View} (hg : Granted v) (er : Event → Event) (S T : SLab) :
    Traps er S T v := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b; rw [hg.1 a] at b; contradiction
  · intro a b; rw [hg.2.1 a] at b; contradiction
  · intro a; rw [hg.2.2.1] at a; contradiction
  · intro a b; rw [hg.2.2.2 a] at b; contradiction

end IsaWitness.Forms.TwoRun.Simd
