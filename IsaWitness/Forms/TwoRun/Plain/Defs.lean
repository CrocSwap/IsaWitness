/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.Std
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- Straight-line programs. -/
inductive Plain : Prog → Prop where
  | done : Plain .done
  | setRegs {g fp k} : Plain k → Plain (.setRegs g fp k)
  | bump {site k} : Plain k → Plain (.bump site k)
  | raise {e : State → exception} : (∀ s s' : State, e s = e s') → Plain (.raise e)

/-- The write set of a program along its unique path (the `setRegs` footprints). -/
@[expose] def plainWrites : Prog → List Loc
  | .setRegs _ fp k => fp ++ plainWrites k
  | .bump _ k => plainWrites k
  | _ => []

end IsaWitness.Forms.TwoRun
