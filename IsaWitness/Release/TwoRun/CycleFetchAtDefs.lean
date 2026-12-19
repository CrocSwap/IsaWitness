/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- OPEN (named, D1678 b1, narrowed): the fetch at each state's own `_PC` pairs. -/
@[expose] def SFetchPairAt (er : Event → Event) (S Se S' : SLab)
    (P : __InstrEnc × BitVec 32 → Prop) : Prop :=
  ∀ s s', SLow S s s' → SPairAt er Se S' (fun a b => a = b ∧ P a)
    (__FetchInstr s.regs._PC : SailM (__InstrEnc × BitVec 32)) (__FetchInstr s'.regs._PC) s s'

end IsaWitness.Release.TwoRun
