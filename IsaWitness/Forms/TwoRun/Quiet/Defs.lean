/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.Std
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- The reachable part of the program, under the invariant `I`, makes no call and no draw. -/
inductive Quiet (I : Regs → Prop) : Prog → Prop where
  | done : Quiet I .done
  | setRegs {g fp k} : Quiet I k → Quiet I (.setRegs g fp k)
  | bump {site k} : Quiet I k → Quiet I (.bump site k)
  | skip {ks k} : Quiet I k → Quiet I (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, Quiet I (k v)) → Quiet I (.peek f k)
  | test {c t e} : Quiet I t → Quiet I e → Quiet I (.test c t e)
  /-- The invariant decides the test false: only the else branch is reached. -/
  | testF {c t e} : (∀ s : State, I s.regs → c s = false) → Quiet I e → Quiet I (.test c t e)
  /-- The invariant decides the test true: only the then branch is reached. -/
  | testT {c t e} : (∀ s : State, I s.regs → c s = true) → Quiet I t → Quiet I (.test c t e)
  | raise {e} : Quiet I (.raise e)

end IsaWitness.Forms.TwoRun
