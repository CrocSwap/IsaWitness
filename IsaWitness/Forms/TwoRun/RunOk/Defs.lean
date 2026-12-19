/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema

public section
namespace IsaWitness.Forms.TwoRun
open IsaWitness.Std
open IsaWitness.ModelIface.Model
set_option autoImplicit false

/-- `Quiet` with no reachable `raise`. -/
inductive QuietOk (I : Regs → Prop) : Prog → Prop where
  | done : QuietOk I .done
  | setRegs {g fp k} : QuietOk I k → QuietOk I (.setRegs g fp k)
  | bump {site k} : QuietOk I k → QuietOk I (.bump site k)
  | skip {ks k} : QuietOk I k → QuietOk I (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, QuietOk I (k v)) → QuietOk I (.peek f k)
  | test {c t e} : QuietOk I t → QuietOk I e → QuietOk I (.test c t e)
  | testF {c t e} : (∀ s : State, I s.regs → c s = false) → QuietOk I e →
      QuietOk I (.test c t e)
  | testT {c t e} : (∀ s : State, I s.regs → c s = true) → QuietOk I t →
      QuietOk I (.test c t e)

end IsaWitness.Forms.TwoRun
