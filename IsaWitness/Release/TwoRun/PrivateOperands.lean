/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Export.InstructionFacts.TwoRun.MappedAlu
public section
namespace IsaWitness.Release.TwoRun
open ArmFull IsaWitness.Std IsaWitness.Std.TwoRun IsaWitness.Forms.TwoRun
open IsaWitness.Release.TwoRun.AluWord IsaWitness.Release.Export.InstructionFacts.TwoRun
open IsaWitness.ModelIface.Step.Leak.L3A.Mapped (start)
set_option autoImplicit false
set_option maxRecDepth 20000

/-- Synthetic input states differing in X1, with equality of all memory bytes. -/
theorem privateOperands (f : Form) (hlt : (-1 : Int) < f.seeIndex) (hfl : f.seeFloor = none) :
    ∃ s t : State, UserReady f s ∧ UserReady f t ∧
      SLow ⟨aluLab [.field .FeatureImpl] (fun _ => True), fun _ => True⟩ s t ∧
      s.regs.gpr ≠ t.regs.gpr := by
  let st (v : BitVec 64) : State :=
    { start with regs := IsaWitness.Forms.Impl.Forms.AddSubShift.writeX64 1 v start.regs }
  have ha (v : BitVec 64) : AluBase (st v) := (aluBase_stepInv 1).wx v start mappedAlu.1
  have ready (v : BitVec 64) : UserReady f (st v) :=
    (aluBase_stepInv 0).ready hlt hfl (ha v) mappedAlu.2
  have nb (v : BitVec 64) : NoBti (st v).regs := by
    intro s hs
    simp [btiFault, hs, (ha v).2.2.1]
  refine ⟨st 0, st 2, ready 0, ready 2,
    ⟨⟨?_, rfl, rfl, fun _ _ => rfl, nb 0, nb 2⟩, trivial, trivial⟩, ?_⟩
  · intro l hl
    obtain rfl := List.mem_singleton.mp hl
    rfl
  · intro h
    have k := congrArg (fun a => a[1]?) h
    change some (0#64) = some (2#64) at k
    contradiction
end IsaWitness.Release.TwoRun
