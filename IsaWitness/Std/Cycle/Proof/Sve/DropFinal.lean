/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Std.Base.Schema.Defs

namespace IsaWitness.Std.Prog
set_option autoImplicit false
@[expose] public section

def endsHere : Prog → Bool
  | .done => true
  | _ => false

/-- A proof device for exceptional runs. A register update immediately before
done cannot be observed on such a run. This is never used to predict retirement. -/
def dropFinal : Prog → Prog
  | .done => .done
  | .setRegs g fp fr k => if endsHere k then .done else .setRegs g fp fr (dropFinal k)
  | .bump site k => .bump site (dropFinal k)
  | .skip sites k => .skip sites (dropFinal k)
  | .peek f k => .peek f (fun v => dropFinal (k v))
  | .choose site u k => .choose site u (fun v => dropFinal (k v))
  | .test c t e => .test c (dropFinal t) (dropFinal e)
  | .call c k => .call c (fun v => dropFinal (k v))
  | .raise e => .raise e

end
end IsaWitness.Std.Prog
