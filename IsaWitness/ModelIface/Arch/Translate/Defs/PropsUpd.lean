module
public import IsaWitness.ModelIface.Arch.ModelFactsShims
public import IsaWitness.ModelIface.Arch.Interface.Defs.Translate.Defs.PropsUpd
public import IsaWitness.ModelIface.Core.Interface.Roots
public import IsaWitness.Arch.Interface.Translate.PropsUpd
public import IsaWitness.ModelIface.Arch.Translate.Defs.PropsAddr

/-! Definitions of `IsaWitness.Std.Arch.Translate.Internal.PropsUpd` (charter H6: definition-only
  module; the proofs stay in `IsaWitness.Std.Arch.Translate.Internal.PropsUpd`). -/

@[expose] public noncomputable section

namespace IsaWitness.Std.Translate
open ArmFull
set_option autoImplicit false
set_option maxHeartbeats 200000


/-- The descriptor value `leafUpdate` writes. -/
def updVal (d : BitVec 64) (af db : Bool) : BitVec 64 :=
  let n1 := if af then d ||| (1#64 <<< 10) else d
  if db then n1 &&& ~~~(1#64 <<< 7) else n1

end IsaWitness.Std.Translate
