/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Release.Instruction.Lanes.Ld2LanePort

@[expose] public noncomputable section
open IsaWitness.ModelIface.Model
open IsaWitness.Std IsaWitness.Std.UserView
open IsaWitness.Forms.Impl.Forms.SimdStructure
open IsaWitness.Cycle.Proof.User.Lanes (structureTargets)
open IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof IsaWitness.Std.Release

namespace IsaWitness.Release.Instruction.Lanes.Ld2
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

def lane0 : Ld2Lane.Fields :=
  { q := 0#1, scale := 2#2, s := 0#1, size := 1#2, rn := 1#5, rt := 0#5 }

theorem lane0_decode :
    classifyForm (Ld2Lane.encode lane0) = some Ld2Lane.form ∧
    Ld2Lane.operands lane0 = some (.lane .double ⟨0, by decide⟩) ∧
    structureTargets (Ld2Lane.encode lane0) = [0, 1] := by
  refine ⟨?_, rfl, ?_⟩
  · decide +kernel
  · decide +kernel

def afterPrefix (s : State) : State :=
  bumpState 4342 (bumpState 7 { s with regs := Register.SEE.set Ld2Lane.form.seeIndex s.regs })

theorem prefix_run (real : Type) [SailReal real] (s : State) (hb : s.regs.PSTATE.BTYPE = 0#2)
    (cs : Case Ld2Lane.Fields) (hc : cs ∈ Ld2Lane.data.cases) (x : Ld2Lane.Fields) :
    (cs.prog real x).run s = (Ld2Lane.program x).run (afterPrefix s) ∧
    (projRegs (afterPrefix s)).gpr 1 = (projRegs s).gpr 1 ∧
    (projRegs (afterPrefix s)).vlow 0 = (projRegs s).vlow 0 := by
  refine ⟨?_, rfl, rfl⟩
  change cs ∈ IsaWitness.Forms.Impl.BtiStep.cases Ld2Lane.exec Ld2Lane.form.seeIndex [7, 4342] at hc
  simp only [IsaWitness.Forms.Impl.BtiStep.cases, List.mem_cons,
    List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · rfl
  · have bf : btiFault (afterPrefix s) = false := by
      have h : (afterPrefix s).regs.PSTATE.BTYPE = 0#2 := hb
      simp [btiFault, h]
    change (if btiFault (afterPrefix s) then
      (Prog.call (fun t => .exc (.branchTargetException (pcBits t)))
        (fun _ => Ld2Lane.program x)).run else (Ld2Lane.program x).run)
      (afterPrefix s) = _
    rw [bf]
    rfl

end IsaWitness.Release.Instruction.Lanes.Ld2
