/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Cycle.RegistryV2.Tools.TwoEntry
public import IsaWitness.Std.Cycle.RegistryV2.Pilot.Paths
public import IsaWitness.Std.Cycle.OutcomeDefs
public import IsaWitness.Std.Forms.System.Hint.Defs

namespace IsaWitness.Std.RegistryV2
set_option autoImplicit false
public section
universe u

open Sail ArmFull IsaWitness.Std.Cycle IsaWitness.Std.Cycle.Proof
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

open scoped Classical

/-- A complete *two-entry* classifier card for PACIASP. False is the initial
lookup and true is re-entry at SEE 104. The source is V1 classification, not
the full Sail decoder. The payload at each selected key is fixed. -/
theorem paciaspCard :
    let w := Forms.System.Hint.raw 3#4 1#3
    let d : Decoder Bool Form Empty := {
      select := fun b => if b then some Forms.System.PaciaHint.form
        else some Forms.System.Hint.form
      source := fun b out => (if b then classifyFormAbove 104 w else classifyForm w) = out
      terminal := fun _ => False
      approved := fun _ _ r => nomatch r
    }
    let a : Retry (X := Bool) FormWitness := {
      edge := fun x _ y _ => x = false ∧ y = true
      ready := fun _ k _ _ j _ => k.seeIndex = 104 ∧ 104 < j.seeIndex
    }
    let s := put (put (fun _ => none : Snapshot FormWitness Empty)
      Forms.System.Hint.form (.enabled Forms.System.Hint.witness))
      Forms.System.PaciaHint.form (.enabled Forms.System.PaciaHint.witness)
    let policy := (⟨fun _ w => Function.Injective w.spec.encode, fun _ w => CensusFpOK w,
      fun _ w => w.spec.Step, fun _ w => PartTakenCensusOK2 PartTakenQ w,
      fun _ w => ∀ c ∈ w.spec.cases, ∀ (real : Type) [SailReal real] x, (c.prog real x).DrawsSafe,
      fun _ w => EncProgs w⟩ : Policy FormWitness)
    Release d a s policy := by
  intro w d a s policy
  have initial : classifyForm w = some Forms.System.Hint.form := pilotPaciasp.1
  have again : classifyFormAbove 104 w = some Forms.System.PaciaHint.form := pilotPaciasp.2.2.1
  have progress : 104 < Forms.System.PaciaHint.form.seeIndex := pilotPaciasp.2.2.2.1
  exact twoEntry d a policy Forms.System.Hint.witness Forms.System.PaciaHint.witness
    (fun h => by cases h) pilot_System_Hint pilot_System_PaciaHint rfl rfl
    (fun out => iff_of_eq (congrArg (fun r => r = out) initial))
    (fun out => iff_of_eq (congrArg (fun r => r = out) again))
    (fun _ _ _ _ h => h) ⟨pilotPaciasp.2.1, progress⟩

end
end IsaWitness.Std.RegistryV2
