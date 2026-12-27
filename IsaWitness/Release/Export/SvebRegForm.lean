/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Forms.Export.Inventory
public import IsaWitness.ModelIface.Core.Interface.Model
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Model.BtiStep
public import IsaWitness.ModelIface.Core.Interface.ModelDefs.Kit.EodCases.Defs
public import IsaWitness.Forms.Export

/-!
# `Release.Export.SvebRegForm`: the run of a register form's case program (Doug D1746; M1b B1a)

A register form's case program (`BtiStep.caseOff`/`caseOn`, or `EodCases.caseB`) is the decode
prefix (set `SEE`, draw counters), the branch-target check, draw counters, and one `setRegs` of a
register function `W`. When the form does not raise for the given fields and the branch-target
check does not fire, the run ends normally with registers `W (SEE.set see r)`.
-/

@[expose] public section
namespace IsaWitness.Release.Export.SvebM1b
open IsaWitness.Std IsaWitness.Std.BtiStep IsaWitness.ModelIface.Model IsaWitness.Std.Cycle
set_option autoImplicit false

variable {Q : ∀ {α : Type}, State → Call α → Prop} {V : Prog → Prop}
  (I : IsaWitness.Forms.Api.Instance Q V) (hI : I.data = IsaWitness.Forms.Export.data)
  [IsaWitness.Forms.Export.Inventory.MissingSysValid Q V]

theorem bumps_run (ks : List Nat) (p : Prog) (s : State) :
    ∃ s', (bumps ks p).run s = p.run s' ∧ s'.regs = s.regs ∧ s'.mem = s.mem := by
  induction ks generalizing s with
  | nil => exact ⟨s, rfl, rfl, rfl⟩
  | cons k ks ih =>
    obtain ⟨s', h, e, m⟩ :=
      ih { s with choiceOcc := s.choiceOcc.insert k (s.choiceOcc.getD k 0 + 1) }
    exact ⟨s', h, e, m⟩

end IsaWitness.Release.Export.SvebM1b
