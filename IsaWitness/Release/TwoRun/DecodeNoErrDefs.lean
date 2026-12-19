/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.FormSchema

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std
set_option autoImplicit false

/-- An effect program that cannot fail: no `raise`, pure draws, calls that succeed. -/
inductive NoFailProg : Prog → Prop where
  | done : NoFailProg .done
  | setRegs {g fp k} : NoFailProg k → NoFailProg (.setRegs g fp k)
  | bump {site k} : NoFailProg k → NoFailProg (.bump site k)
  | skip {ks k} : NoFailProg k → NoFailProg (.skip ks k)
  | peek {α} {f : Regs → α} {k} : (∀ v, NoFailProg (k v)) → NoFailProg (.peek f k)
  | choose {α site} {u : Undef α} {k} : u.Pure → (∀ v, NoFailProg (k v)) →
      NoFailProg (.choose site u k)
  | test {c t e} : NoFailProg t → NoFailProg e → NoFailProg (.test c t e)
  | call {α} {c : State → Call α} {k} : (∀ s, ∃ v t, (c s).run s = .ok v t) →
      (∀ v, NoFailProg (k v)) → NoFailProg (.call c k)

end IsaWitness.Release.TwoRun
