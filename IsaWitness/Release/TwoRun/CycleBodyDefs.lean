/- SPDX-License-Identifier: Apache-2.0 -/
module
public import IsaWitness.Base.Interface.TwoRun

public section
namespace IsaWitness.Release.TwoRun
open Sail Sail.ConcurrencyInterfaceV1 ArmFull ArmFull.Functions
open IsaWitness.ModelIface.Model IsaWitness.Std IsaWitness.Std.TwoRun
set_option autoImplicit false

/-- OPEN (named, D1678 b1): the fetch at a public `_PC` pairs, with results satisfying `P`. -/
@[expose] def SFetchPair (er : Event → Event) (S Se S' : SLab)
    (P : __InstrEnc × BitVec 32 → Prop) : Prop :=
  ∀ pc : BitVec 64, SPairM er S Se S' (fun a b => a = b ∧ P a)
    (__FetchInstr pc : SailM (__InstrEnc × BitVec 32)) (__FetchInstr pc)

end IsaWitness.Release.TwoRun
